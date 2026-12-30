# frozen_string_literal: true

module RubyVow
  module Runtime
    class TaskAlreadyAwaited < StandardError; end
    class TaskScopeError < StandardError; end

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
