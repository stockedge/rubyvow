# frozen_string_literal: true

require "digest"
require "json"
require_relative "tasks"

module RubyVow
  module Runtime
    # Captures and re-executes a real Ruby thread schedule. This is runtime
    # evidence for one execution; it is separate from VirtualScheduler and
    # does not claim deterministic scheduling or a wall-clock cancellation SLA.
    module SchedulerReplay
      module_function

      def capture(program_bytes:, limit:, on_await: nil, &body)
        unless program_bytes.is_a?(String) && body && limit.is_a?(Integer) && limit.positive?
          return failure("SCHEDULER_INPUT", "program bytes, a positive task limit, and a block are required")
        end
        digest = Digest::SHA256.hexdigest(program_bytes)
        log = EventLog.new
        scope = TaskScope.new(limit: limit, on_cancel: ->(index) { log.record("cancel_requested", "task" => index) })
        adapter = ScopeAdapter.new(scope, log, on_await)
        value = nil
        raised = nil
        begin
          value = scope.run { body.call(adapter) }
        rescue Exception => error
          raised = { "class" => error.class.name, "message" => error.message }
        end
        joined = scope.all_tasks_joined?
        log.record("scope_joined", "all_tasks" => joined)
        {
          "schema" => 1, "kind" => "rubyvow_real_scheduler_run", "status" => joined ? "TESTED" : "UNKNOWN",
          "scheduler" => "CRuby_threads", "program_digest" => digest, "task_limit" => limit,
          "events" => log.events, "all_tasks_joined" => joined,
          "outcome" => raised ? { "exception" => raised } : { "value" => serializable(value) },
          "cancellation_bound" => {
            "kind" => "cooperative_checkpoint", "max_checks_after_request" => 1,
            "wall_clock_bound" => false,
            "assumption" => "each cancelled child reaches token.check!; arbitrary Ruby code is not interrupted"
          },
          "assumptions" => ["caller binds program_bytes to the executed block", "OS thread schedule is not deterministic"]
        }
      rescue StandardError
        failure("SCHEDULER_CAPTURE_FAILED", "real scheduler run could not be recorded")
      end

      def replay(program_bytes:, saved:, limit:, on_await: nil, &body)
        unless program_bytes.is_a?(String) && saved.is_a?(Hash) && body
          return failure("SCHEDULER_REPLAY_INPUT", "saved schedule, program bytes, limit, and block are required")
        end
        digest = Digest::SHA256.hexdigest(program_bytes)
        unless saved["schema"] == 1 && saved["kind"] == "rubyvow_real_scheduler_run" &&
               saved["status"] == "TESTED" && saved["scheduler"] == "CRuby_threads" &&
               saved["task_limit"] == limit
          return failure("SCHEDULER_RECEIPT_INVALID", "saved real scheduler receipt has invalid identity or task limit")
        end
        return failure("SCHEDULER_PROGRAM_CHANGED", "saved run belongs to different program bytes") unless saved["program_digest"] == digest
        return failure("SCHEDULER_TRACE_INCOMPLETE", "saved real schedule did not join every task") unless saved["all_tasks_joined"] == true
        return failure("SCHEDULER_TRACE_INVALID", "saved schedule has no complete event list") unless saved["events"].is_a?(Array) && saved["events"].any?

        current = capture(program_bytes: program_bytes, limit: limit, on_await: on_await, &body)
        return current unless current["status"] == "TESTED"
        unless current["events"] == saved["events"] && current["outcome"] == saved["outcome"] &&
               current["task_limit"] == saved["task_limit"] &&
               current["cancellation_bound"] == saved["cancellation_bound"]
          return {
            "schema" => 1, "kind" => "rubyvow_real_scheduler_replay", "status" => "UNKNOWN",
            "reason_codes" => ["REAL_SCHEDULE_DIVERGED"], "program_digest" => digest,
            "expected_events" => saved["events"].length, "actual_events" => current["events"].length,
            "all_events_consumed" => false,
            "message" => "OS thread scheduling differed; exact real-schedule replay is unavailable"
          }
        end
        {
          "schema" => 1, "kind" => "rubyvow_real_scheduler_replay", "status" => "REPLAYED",
          "program_digest" => digest, "event_count" => current["events"].length,
          "all_events_consumed" => true, "all_tasks_joined" => true,
          "scheduler" => "CRuby_threads", "cancellation_bound" => current["cancellation_bound"]
        }
      end

      class EventLog
        def initialize
          @mutex = Mutex.new
          @events = []
        end

        def record(kind, fields = {})
          @mutex.synchronize do
            @events << { "sequence" => @events.length, "kind" => kind }.merge(fields)
          end
        end

        def events = @mutex.synchronize { @events.map(&:dup) }
      end
      private_constant :EventLog

      class ScopeAdapter
        def initialize(scope, log, on_await)
          @scope = scope
          @log = log
          @on_await = on_await
          @handles = {}
          @next_index = 0
        end

        def fork(&block)
          index = @next_index
          @next_index += 1
          @log.record("fork", "task" => index)
          task = @scope.fork do |token|
            @log.record("start", "task" => index)
            observed = CancellationProbe.new(token, @log, index)
            begin
              value = block.call(observed)
              @log.record("finish", "task" => index, "outcome" => "return")
              value
            rescue Exception => error
              @log.record("finish", "task" => index, "outcome" => "raise", "exception" => error.class.name)
              raise
            end
          end
          @handles[task.object_id] = index
          task
        end

        def await(task)
          index = @handles.fetch(task.object_id) { raise TaskScopeError, "unknown scheduler task" }
          @log.record("await", "task" => index)
          @on_await.call(index) if @on_await
          begin
            value = @scope.await(task)
            @log.record("await_result", "task" => index, "outcome" => "return")
            value
          rescue StandardError => error
            @log.record("await_result", "task" => index, "outcome" => "raise", "exception" => error.class.name)
            raise
          end
        end
      end
      private_constant :ScopeAdapter

      class CancellationProbe
        def initialize(token, log, index)
          @token = token
          @log = log
          @index = index
        end

        def cancelled? = @token.cancelled?

        def check!
          if @token.cancelled?
            @log.record("cancel_observed", "task" => @index, "checkpoint" => true)
          end
          @token.check!
        end
      end
      private_constant :CancellationProbe

      def serializable(value)
        JSON.parse(JSON.generate(value))
      rescue StandardError
        { "unserializable_return_class" => value.class.name }
      end
      private_class_method :serializable

      def failure(code, message)
        { "schema" => 1, "kind" => "rubyvow_real_scheduler_replay", "status" => "REJECTED",
          "reason_codes" => [code], "message" => message }
      end
      private_class_method :failure
    end
  end
end
