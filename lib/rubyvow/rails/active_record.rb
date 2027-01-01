# frozen_string_literal: true

require "digest"
require "date"
require "json"

module RubyVow
  module Rails
    # Optional ActiveRecord runtime observation. This collects SQL events from
    # ActiveSupport notifications; it does not prove the effects of paths that
    # did not execute.
    class Observation
        attr_reader :reads, :writes, :unknown_sql, :unknown_binds, :exceptions, :transactions, :queries

        def initialize(database_adapter: "unknown")
          @reads = []
          @writes = []
          @unknown_sql = []
          @unknown_binds = []
          @exceptions = []
          @transactions = []
          @queries = []
          @database_adapter = database_adapter.to_s
        end

        def complete? = unknown_sql.empty? && unknown_binds.empty?

        def to_h
          { "schema" => 1, "status" => complete? ? "observed" : "unknown",
            "reads" => reads.dup, "writes" => writes.dup,
            "unknown_sql" => unknown_sql.dup, "unknown_binds" => unknown_binds.dup,
            "queries" => queries.map { |query| query.merge("binds" => query.fetch("binds").map(&:dup)) },
            "database_adapter" => @database_adapter, "exceptions" => exceptions.dup,
            "transactions" => transactions.dup,
            "scope" => "instrumented ActiveRecord notifications during this block" }
        end
    end

    module ActiveRecordTrace
        module_function

        def capture(base: ::ActiveRecord::Base, include_bind_values: false)
          unless defined?(::ActiveSupport::Notifications)
            raise LoadError, "ActiveSupport::Notifications is required for ActiveRecord tracing"
          end
          adapter = begin
            base.connection.adapter_name
          rescue StandardError
            "unknown"
          end
          observation = Observation.new(database_adapter: adapter)
          callback = lambda do |_event, _start, _finish, _id, payload|
            sql = payload[:sql].to_s
            kind = classify(sql)
            binds = normalize_binds(payload[:binds], include_values: include_bind_values)
            observation.unknown_binds.concat(binds[:unknown])
            observation.queries << { "sequence" => observation.queries.length,
              "kind" => kind.to_s, "sql" => sql,
              "binds" => binds[:values], "binds_complete" => binds[:unknown].empty?,
              "cached" => payload[:cached] == true }
            case kind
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

        def normalize_binds(raw_binds, include_values:)
          values = []
          unknown = []
          Array(raw_binds).each_with_index do |bind, index|
            unless bind.respond_to?(:name) && bind.respond_to?(:type) && bind.respond_to?(:value_for_database)
              unknown << { "index" => index, "class" => bind.class.name, "reason" => "unsupported bind object" }
              next
            end
            raw_type = bind.type
            type = raw_type.respond_to?(:type) ? raw_type.type : raw_type
            value = bind.value_for_database
            normalized = normalized_bind_value(value)
            unless normalized
              unknown << { "index" => index, "class" => bind.class.name, "reason" => "unsupported database bind value" }
              next
            end
            digest = Digest::SHA256.hexdigest(JSON.generate([type.to_s, normalized]))
            entry = { "name" => bind.name.to_s, "type" => type.to_s, "value_sha256" => digest }
            entry["value"] = normalized if include_values
            values << entry
          rescue StandardError => error
            unknown << { "index" => index, "class" => bind.class.name,
              "reason" => "bind normalization failed: #{error.class}" }
          end
          { values: values, unknown: unknown }
        end
        private_class_method :normalize_binds

        def normalized_bind_value(value)
          return value if value.nil? || value == true || value == false || value.is_a?(Integer) || value.is_a?(String)
          return value if value.is_a?(Float) && value.finite?
          return value.iso8601(6) if value.respond_to?(:iso8601) && value.is_a?(Time)
          return value.iso8601 if value.respond_to?(:iso8601) && value.is_a?(Date)
          nil
        end
        private_class_method :normalized_bind_value
    end
  end
end
