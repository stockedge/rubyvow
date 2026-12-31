# frozen_string_literal: true

module RubyVow
  module Runtime
    class TaskAlreadyAwaited < StandardError; end
    class TaskScopeError < StandardError; end

    # A small event scheduler for repeatable task/service fixtures. It records
    # only declared logical events; wall-clock and external events return
    # UNKNOWN instead of claiming deterministic replay.
    class VirtualScheduler
      Event = Struct.new(:time, :kind, :payload, :order, :external, keyword_init: true)

      def initialize(program_digest:, seed:, max_events: 100, choices: [])
        raise ArgumentError, "program_digest must be a nonempty String" unless program_digest.is_a?(String) && !program_digest.empty?
        raise ArgumentError, "seed must be an Integer" unless seed.is_a?(Integer)
        raise ArgumentError, "max_events must be a positive Integer" unless max_events.is_a?(Integer) && max_events.positive?
        @program_digest = program_digest
        @seed = seed
        @max_events = max_events
        @choices = choices.map { |choice| Integer(choice) }
        @events = []
        @trace = []
        @current_time = 0
      end

      attr_reader :trace, :current_time

      def schedule(time:, kind:, payload: nil, external: false)
        raise ArgumentError, "time must be a nonnegative Integer" unless time.is_a?(Integer) && time >= @current_time
        raise ArgumentError, "kind must be a nonempty String" unless kind.is_a?(String) && !kind.empty?
        @events << Event.new(time: time, kind: kind, payload: payload, order: @events.length, external: !!external)
        self
      end

      def run
        if @events.any?(&:external)
          return report("UNKNOWN", "external event prevents deterministic replay", "external_event" => true)
        end
        choices_used = 0
        until @events.empty?
          time = @events.map(&:time).min
          same_time = @events.select { |event| event.time == time }.sort_by(&:order)
          selected = @choices.fetch(choices_used, 0)
          if selected.negative? || selected >= same_time.length
            return report("UNKNOWN", "choice index is outside the simultaneous event set", "choices_used" => choices_used)
          end
          event = same_time.fetch(selected)
          @events.delete(event)
          @current_time = event.time
          @trace << { "time" => event.time, "kind" => event.kind, "payload" => event.payload,
                      "choice" => selected, "order" => event.order }
          choices_used += 1 if same_time.length > 1
          return report("UNKNOWN", "event bound reached before the queue drained", "truncated" => true) if @trace.length >= @max_events && !@events.empty?
        end
        report("TESTED", "finite virtual event queue drained", "truncated" => false)
      end

      def replay(saved)
        return report("UNKNOWN", "program digest changed", "reason" => "program_changed") unless saved.is_a?(Hash) && saved["program_digest"] == @program_digest
        return report("UNKNOWN", "replay seed changed", "reason" => "seed_changed") unless saved["seed"] == @seed
        result = run
        return result unless result.fetch("status") == "TESTED"
        if saved["trace"] != @trace
          return report("REFUTED", "replay event history differs", "expected_trace" => saved["trace"], "actual_trace" => @trace)
        end
        result
      end

      def snapshot
        { "program_digest" => @program_digest, "seed" => @seed, "trace" => @trace.dup }
      end

      private

      def report(status, message, extra = {})
        { "schema" => 1, "kind" => "rubyvow_virtual_schedule", "status" => status,
          "complete" => false, "seed" => @seed, "program_digest" => @program_digest,
          "current_time" => @current_time, "message" => message, "trace" => @trace.dup }.merge(extra)
      end
    end

    class CancellationToken
      def initialize
        @mutex = Mutex.new
        @cancelled = false
      end

      def cancel! = @mutex.synchronize { @cancelled = true }
      def cancelled? = @mutex.synchronize { @cancelled }
      def check! = (raise TaskScopeError, "task cancellation requested" if cancelled?)
    end

    class Task
      attr_reader :index

      def initialize(index, token, on_failure:, on_join:, &block)
        @index = index
        @token = token
        @on_join = on_join
        @mutex = Mutex.new
        @awaited = false
        @thread = Thread.new do
          begin
            @value = block.call(@token)
          rescue StandardError => error
            @error = error
            on_failure.call
          end
        end
      end

      def await
        @mutex.synchronize do
          raise TaskAlreadyAwaited, "task #{@index} has already been awaited" if @awaited
          @awaited = true
        end
        @thread.join
        joined!
        raise @error if @error
        @value
      end

      def cancel! = @token.cancel!
      def join
        @thread.join
        joined!
        self
      end
      def error = @error
      def awaited? = @mutex.synchronize { @awaited }
      def joined? = @mutex.synchronize { @joined }

      private

      def joined!
        call = @mutex.synchronize do
          next false if @joined
          @joined = true
          true
        end
        @on_join.call if call
      end
    end

    # Structured, cooperative tasks. The scope joins every child before
    # returning; cancellation is visible only at explicit token checks.
    class TaskScope
      def initialize(limit:)
        raise ArgumentError, "limit must be a positive Integer" unless limit.is_a?(Integer) && limit.positive?
        @limit = limit
        @tasks = []
        @tokens = []
        @mutex = Mutex.new
        @closed = false
      end

      def fork(&block)
        raise ArgumentError, "fork requires a block" unless block
        raise TaskScopeError, "scope is closed" if @closed
        active = @tasks.count { |task| !task.joined? }
        raise TaskScopeError, "task limit #{@limit} exceeded" if active >= @limit
        token = CancellationToken.new
        @tokens << token
        task = Task.new(@tasks.length, token,
                        on_failure: -> { cancel_all },
                        on_join: -> { @mutex.synchronize { @tokens.delete(token) } }, &block)
        @tasks << task
        @tasks.last
      end

      def await(task)
        raise TaskScopeError, "scope is closed" if @closed
        ensure_owned!(task)
        task.await
      end

      def errors
        @tasks.filter_map do |task|
          error = task.error
          { "task" => task.index, "class" => error.class.name, "message" => error.message } if error
        end.freeze
      end

      def all_tasks_joined?
        @closed && @tasks.all?(&:joined?)
      end

      def run
        parent_error = nil
        result = nil
        begin
          result = yield self
        rescue StandardError => error
          parent_error = error
          @tasks.each(&:cancel!)
        ensure
          @tasks.each(&:join)
          @closed = true
        end
        raise parent_error if parent_error
        failed = @tasks.find { |task| task.error && !task.awaited? }
        raise failed.error if failed
        result
      end

      private

      def ensure_owned!(task)
        raise TaskScopeError, "task does not belong to this scope" unless @tasks.include?(task)
      end

      def cancel_all
        tokens = @mutex.synchronize { @tokens.dup }
        tokens.each(&:cancel!)
      end
    end

    def self.scope(limit:, &block)
      raise ArgumentError, "scope requires a block" unless block
      TaskScope.new(limit: limit).run(&block)
    end
  end
end
