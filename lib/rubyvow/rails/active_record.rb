# frozen_string_literal: true

module RubyVow
  module Rails
    # Optional ActiveRecord runtime observation. This collects SQL events from
    # ActiveSupport notifications; it does not prove the effects of paths that
    # did not execute.
    class Observation
        attr_reader :reads, :writes, :unknown_sql, :exceptions, :transactions

        def initialize
          @reads = []
          @writes = []
          @unknown_sql = []
          @exceptions = []
          @transactions = []
        end

        def complete? = unknown_sql.empty?

        def to_h
          { "schema" => 1, "status" => complete? ? "observed" : "unknown",
            "reads" => reads.dup, "writes" => writes.dup,
            "unknown_sql" => unknown_sql.dup, "exceptions" => exceptions.dup,
            "transactions" => transactions.dup,
            "scope" => "instrumented ActiveRecord notifications during this block" }
        end
    end

    module ActiveRecordTrace
        module_function

        def capture(base: ::ActiveRecord::Base)
          unless defined?(::ActiveSupport::Notifications)
            raise LoadError, "ActiveSupport::Notifications is required for ActiveRecord tracing"
          end
          observation = Observation.new
          callback = lambda do |_event, _start, _finish, _id, payload|
            sql = payload[:sql].to_s
            case classify(sql)
            when :read then observation.reads << sql
            when :write then observation.writes << sql
            when :transaction then observation.transactions << sql.strip.upcase
            else observation.unknown_sql << sql
            end
          end
          subscription = ::ActiveSupport::Notifications.subscribe("sql.active_record", &callback)
          begin
            value = base.transaction { yield }
            [value, observation]
          rescue StandardError => error
            observation.exceptions << { "class" => error.class.name, "message" => error.message }
            error.instance_variable_set(:@rubyvow_transaction_observation, observation)
            raise
          ensure
            ::ActiveSupport::Notifications.unsubscribe(subscription)
          end
        end

        def classify(sql)
          statement = sql.sub(/\A\s*(?:--[^\n]*\n\s*)*/, "")
          verb = statement[/\A([A-Za-z]+)/, 1]&.upcase
          return :read if %w[SELECT SHOW EXPLAIN].include?(verb)
          return :write if %w[INSERT UPDATE DELETE REPLACE MERGE CREATE ALTER DROP TRUNCATE].include?(verb)
          return :transaction if %w[BEGIN COMMIT ROLLBACK SAVEPOINT RELEASE].include?(verb)
          :unknown
        end
        private_class_method :classify
    end
  end
end
