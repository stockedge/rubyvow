# frozen_string_literal: true

require "json"

module RubyVow
  module Runtime
    class TaskAlreadyAwaited < StandardError; end
    class TaskScopeError < StandardError; end
    class TaskCancelled < TaskScopeError
      attr_reader :cause_error

      def initialize(message = "task cancellation requested", cause_error: nil)
        @cause_error = cause_error
        super(message)
      end
    end

    # A small event scheduler for repeatable task/service fixtures. It records
    # only declared logical events; wall-clock and external events return
    # UNKNOWN instead of claiming deterministic replay.
    class VirtualScheduler
      Event = Struct.new(:time, :kind, :payload, :order, :external, keyword_init: true)

      def initialize(program_digest:, seed:, max_events: 100, choices: [])
        raise ArgumentError, "program_digest must be a nonempty String" unless program_digest.is_a?(String) && !program_digest.empty?
        raise ArgumentError, "seed must be an Integer" unless seed.is_a?(Integer)
        raise ArgumentError, "max_events must be a positive Integer" unless max_events.is_a?(Integer) && max_events.positive?
        raise ArgumentError, "choices must be an Array of Integers" unless choices.is_a?(Array) && choices.all? { |choice| choice.is_a?(Integer) }
        @program_digest = program_digest
        @seed = seed
        @max_events = max_events
        @choices = choices.dup.freeze
        @events = []
        @trace = []
        @current_time = 0
        @run_started = false
      end

      attr_reader :current_time

      def trace = deep_copy(@trace)

      def schedule(time:, kind:, payload: nil, external: false)
        raise TaskScopeError, "virtual schedule is already running or complete" if @run_started
        raise ArgumentError, "time must be a nonnegative Integer" unless time.is_a?(Integer) && time >= @current_time
        raise ArgumentError, "kind must be a nonempty String" unless kind.is_a?(String) && !kind.empty?
        @events << Event.new(time: time, kind: kind, payload: deep_copy(payload), order: @events.length, external: !!external)
        self
      end

      def run
        raise TaskScopeError, "virtual schedule can run only once" if @run_started
        @run_started = true
        if @events.any?(&:external)
          return report("UNKNOWN", "external event prevents deterministic replay", "external_event" => true)
        end
        choices_used = 0
        until @events.empty?
          time = @events.map(&:time).min
          same_time = @events.select { |event| event.time == time }.sort_by(&:order)
          selected = same_time.length > 1 ? @choices.fetch(choices_used, 0) : 0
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
        if choices_used != @choices.length
          return report("UNKNOWN", "schedule contains unused simultaneous-event choices", "choices_used" => choices_used)
        end
        report("TESTED", "finite virtual event queue drained", "truncated" => false)
      end

      def replay(saved)
        return report("UNKNOWN", "saved virtual schedule receipt is invalid", "reason" => "schedule_receipt_invalid") unless
          saved.is_a?(Hash) && saved["schema"] == 1 && saved["kind"] == "rubyvow_virtual_schedule" &&
          saved["status"] == "TESTED" && saved["schedule_complete"] == true &&
          saved["complete"] == false && valid_trace?(saved["trace"])
        return report("UNKNOWN", "program digest changed", "reason" => "program_changed") unless saved["program_digest"] == @program_digest
        return report("UNKNOWN", "replay seed changed", "reason" => "seed_changed") unless saved["seed"] == @seed
        return report("UNKNOWN", "replay event policy changed", "reason" => "schedule_policy_changed") unless
          saved["max_events"] == @max_events && saved["choices"] == @choices
        result = run
        return result unless result.fetch("status") == "TESTED"
        if saved["trace"] != @trace
          return report("REFUTED", "replay event history differs", "expected_trace" => saved["trace"], "actual_trace" => @trace)
        end
        result
      end

      def snapshot
        { "schema" => 1, "kind" => "rubyvow_virtual_schedule", "status" => @last_status || "UNKNOWN",
          "complete" => false, "schedule_complete" => @last_status == "TESTED",
          "program_digest" => @program_digest, "seed" => @seed, "max_events" => @max_events,
          "choices" => @choices.dup, "trace" => deep_copy(@trace) }
      end

      private

      def valid_trace?(trace)
        return false unless trace.is_a?(Array) && trace.length <= @max_events
        return true if trace.empty?
        trace.all? do |event|
          event.is_a?(Hash) && event["time"].is_a?(Integer) && event["time"] >= 0 &&
            event["kind"].is_a?(String) && !event["kind"].empty? && event.key?("payload") &&
            event["choice"].is_a?(Integer) && event["choice"] >= 0 &&
            event["order"].is_a?(Integer) && event["order"] >= 0
        end && trace.each_cons(2).all? { |left, right| left["time"] <= right["time"] } &&
          trace.map { |event| event["order"] }.uniq.length == trace.length
      end
      private :valid_trace?

      def report(status, message, extra = {})
        @last_status = status
        { "schema" => 1, "kind" => "rubyvow_virtual_schedule", "status" => status,
          "complete" => false, "schedule_complete" => status == "TESTED", "seed" => @seed, "program_digest" => @program_digest,
          "current_time" => @current_time, "message" => message, "trace" => deep_copy(@trace),
          "randomized" => false, "selection_policy" => "explicit_choices_then_insertion_order" }.merge(extra)
      end

      def deep_copy(value)
        JSON.parse(JSON.generate(value))
      rescue StandardError => error
        raise ArgumentError, "virtual event payload is not JSON serializable: #{error.class}"
      end
    end

    class CancellationToken
      def initialize(on_cancel: nil)
        @on_cancel = on_cancel
        @mutex = Mutex.new
        @cancelled = false
        @cause_error = nil
      end

      def cancel!(cause: nil)
        changed, callback = mark_cancelled!(cause: cause)
        callback&.call
        changed
      end

      # Publish the cancellation state under the token lock and return its
      # observer callback separately. Scopes can set the state before starting
      # a child, then invoke user-supplied observers without holding a scope
      # lock.
      def mark_cancelled!(cause: nil)
        changed = @mutex.synchronize do
          next false if @cancelled
          @cancelled = true
          @cause_error = cause
          true
        end
        [changed, changed && @on_cancel ? -> { @on_cancel.call } : nil]
      end
      def cancelled? = @mutex.synchronize { @cancelled }
      def check!
        cancelled, cause = @mutex.synchronize { [@cancelled, @cause_error] }
        raise TaskCancelled.new(cause_error: cause) if cancelled
      end
    end

    class Task
      attr_reader :index

      def initialize(index, token, on_failure:, on_finish:, on_join:, &block)
        @index = index
        @token = token
        @on_failure = on_failure
        @on_finish = on_finish
        @on_join = on_join
        @mutex = Mutex.new
        @awaited = false
        @block = block
      end

      def start
        block = @block
        @block = nil
        @thread = Thread.new do
          begin
            @value = block.call(@token)
          rescue Exception => error
            @error = error
            @on_failure.call(@index, error)
          ensure
            @mutex.synchronize { @finished = true }
            @on_finish.call
          end
        end
      end

      def await
        @mutex.synchronize do
          raise TaskAlreadyAwaited, "task #{@index} has already been awaited" if @awaited
          raise TaskScopeError, "task #{@index} escaped its closed scope" if @scope_closed
          @awaited = true
        end
        # A parent exception must be able to escape an in-flight await so the
        # owning scope can request cooperative cancellation before joining all
        # remaining children. A single indefinite join can defer that raise
        # until the child finishes on its own.
        loop do
          break if @thread.join(0.01)
        end
        joined!
        raise @error if @error
        @value
      end

      def cancel!(cause: nil) = @token.cancel!(cause: cause)
      def join
        @thread.join
        joined!
        self
      end
      def error = @error
      def awaited? = @mutex.synchronize { @awaited }
      def finished? = @mutex.synchronize { @finished == true }
      def joined? = @mutex.synchronize { @joined }
      def close_scope! = @mutex.synchronize { @scope_closed = true }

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
      def initialize(limit:, on_cancel: nil)
        raise ArgumentError, "limit must be a positive Integer" unless limit.is_a?(Integer) && limit.positive?
        @limit = limit
        @tasks = []
        @tokens = []
        @failed_indices = []
        @on_cancel = on_cancel
        @cancel_requested = false
        @mutex = Mutex.new
        @await_condition = ConditionVariable.new
        @awaiting_count = 0
        @closed = false
      end

      def fork(&block)
        raise ArgumentError, "fork requires a block" unless block
        task = nil
        token = nil
        cancel_on_creation = false
        cancel_callback = nil
        @mutex.synchronize do
          raise TaskScopeError, "scope is closed" if @closed
          active = @tasks.count { |child| !child.finished? }
          raise TaskScopeError, "task limit #{@limit} exceeded" if active >= @limit
          index = @tasks.length
          token = CancellationToken.new(on_cancel: -> { @on_cancel.call(index) if @on_cancel })
          failure_unhandled = @failed_indices.any? do |failed_index|
            failed_task = @tasks[failed_index]
            failed_task.nil? || !failed_task.awaited?
          end
          @cancel_requested = false if @cancel_requested && !failure_unhandled
          cancel_on_creation = @cancel_requested && failure_unhandled
          if cancel_on_creation
            failed_task = @tasks[@failed_indices.find do |failed_index|
              candidate = @tasks[failed_index]
              candidate.nil? || !candidate.awaited?
            end]
            _changed, cancel_callback = token.mark_cancelled!(cause: failed_task&.error)
          end
          task = Task.new(index, token,
                          on_failure: lambda do |failed_index, error|
                            # An in-flight await has already taken responsibility for receiving this failure.
                            unless error.is_a?(TaskCancelled) || task.awaited?
                              cancel_after_child_failure(failed_index, error)
                            end
                          end,
                          on_finish: -> { @mutex.synchronize { @tokens.delete_if { |_task_index, candidate| candidate.equal?(token) } } },
                          on_join: -> { @mutex.synchronize { @tokens.delete_if { |_task_index, candidate| candidate.equal?(token) } } }, &block)
          @tasks << task
          @tokens << [index, token]
          begin
            # Registration and thread start are atomic with respect to scope
            # closure and concurrent forks.
            task.start
          rescue Exception
            @tasks.pop if @tasks.last.equal?(task)
            @tokens.delete_if { |_task_index, candidate| candidate.equal?(token) }
            raise
          end
        end
        cancel_callback&.call
        task
      end

      def await(task)
        registered = false
        Thread.handle_interrupt(Exception => :never) do
          @mutex.synchronize do
            raise TaskScopeError, "scope is closed" if @closed
            ensure_owned!(task)
            @awaiting_count += 1
            registered = true
          end
        end
        task.await
      ensure
        if registered
          Thread.handle_interrupt(Exception => :never) do
            @mutex.synchronize do
              @awaiting_count -= 1
              @await_condition.broadcast
            end
          end
        end
      end

      def errors
        tasks = @mutex.synchronize { @tasks.dup }
        tasks.filter_map do |task|
          error = task.error
          { "task" => task.index, "class" => error.class.name, "message" => error.message } if error
        end.freeze
      end

      def all_tasks_joined?
        tasks, closed = @mutex.synchronize { [@tasks.dup, @closed] }
        closed && tasks.all?(&:joined?)
      end

      def run
        parent_error = nil
        result = nil
        begin
          result = yield self
        rescue Exception => error
          parent_error = error
          @mutex.synchronize { @closed = true }
          cancel_all(cause: error)
        ensure
          tasks = @mutex.synchronize do
            @closed = true
            @tasks.dup
          end
          tasks.each(&:join)
          @mutex.synchronize do
            @await_condition.wait(@mutex) while @awaiting_count.positive?
          end
          tasks.each(&:close_scope!)
        end
        failed_indices = @mutex.synchronize { @failed_indices.dup }
        unhandled = tasks.select { |task| task.error && !task.awaited? }
        failed = unhandled.find { |task| !task.error.is_a?(TaskCancelled) }
        failed ||= unhandled.first if failed_indices.empty?
        awaited_cancellation = parent_error.is_a?(TaskCancelled) && tasks.any? do |task|
          task.awaited? && task.error.equal?(parent_error)
        end
        raise failed.error if awaited_cancellation && parent_error.cause_error &&
          failed && failed.error.equal?(parent_error.cause_error)
        raise parent_error if parent_error
        raise failed.error if failed
        result
      end

      private

      def ensure_owned!(task)
        raise TaskScopeError, "task does not belong to this scope" unless @tasks.include?(task)
      end

      def cancel_all(except: nil, cause: nil)
        tokens = @mutex.synchronize do
          @cancel_requested = true
          @tokens.filter_map { |index, token| token unless index == except }
        end
        tokens.each { |token| token.cancel!(cause: cause) }
      end

      def cancel_after_child_failure(failed_index, failure_error)
        tokens = @mutex.synchronize do
          @failed_indices << failed_index unless @failed_indices.include?(failed_index)
          @cancel_requested = true
          @tokens.filter_map { |index, token| token unless index == failed_index }
        end
        tokens.each { |token| token.cancel!(cause: failure_error) }
      end
    end

    def self.scope(limit:, &block)
      raise ArgumentError, "scope requires a block" unless block
      TaskScope.new(limit: limit).run(&block)
    end
  end
end
