# frozen_string_literal: true

require 'digest'
require_relative '../ir/relational'

module RubyVow
  module Verification
    # A finite, single-connection model for one declared table. It is an
    # explicit analysis input and never claims that an installed adapter has
    # this behavior without a separate runtime replay.
    class TransactionDatabaseModel
      ADAPTERS = %w[sqlite3 postgresql].freeze
      attr_reader :adapter, :isolation, :connection_count, :model_class, :schema, :initial_rows, :schema_digest

      def initialize(adapter:, isolation:, model_class:, schema:, initial_rows: [], connection_count: 1)
        normalized_adapter = adapter.to_s.downcase
        normalized_isolation = isolation.to_s.downcase.gsub(/[_\s]+/, ' ').strip
        raise ArgumentError, 'unsupported transaction adapter' unless ADAPTERS.include?(normalized_adapter)
        allowed_isolations = normalized_adapter == 'sqlite3' ? ['serializable'] : ['read committed', 'repeatable read', 'serializable']
        raise ArgumentError, 'unsupported or unspecified transaction isolation' unless allowed_isolations.include?(normalized_isolation)
        raise ArgumentError, 'transaction model requires exactly one connection' unless connection_count == 1
        raise TypeError, 'transaction model requires an IR::Relational::Schema' unless schema.is_a?(IR::Relational::Schema)
        raise ArgumentError, 'model class must be a nonempty constant name' unless model_class.to_s.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
        raise ArgumentError, 'foreign-key relations require a multi-table model' unless schema.foreign_keys.empty?

        @adapter = normalized_adapter.freeze
        @isolation = normalized_isolation.freeze
        @connection_count = connection_count
        @model_class = model_class.to_s.freeze
        @schema = schema
        @initial_rows = Array(initial_rows).map { |row| schema.validate_row!(row) }.freeze
        validate_unique_rows!(@initial_rows)
        @schema_digest = Digest::SHA256.hexdigest(JSON.generate(
          adapter: @adapter, isolation: @isolation, connection_count: @connection_count,
          model_class: @model_class, schema: schema.name, columns: schema.columns,
          primary_key: schema.primary_key, unique_keys: schema.unique_keys, initial_rows: @initial_rows
        )).freeze
        freeze
      end

      def insert_row(row, pending_rows: [])
        raise ArgumentError, 'transaction model insert has unexpected columns' unless row.keys.map(&:to_s).sort == schema.columns.keys.sort
        normalized = schema.validate_row!(row)
        validate_unique_rows!(initial_rows + pending_rows + [normalized])
        normalized
      end

      private

      def validate_unique_rows!(rows)
        schema.unique_keys.each do |key|
          values = rows.map do |row|
            tuple = key.map { |column| row.fetch(column) }
            raise ArgumentError, 'unique constraints containing NULL are adapter-specific and unsupported' if tuple.any?(&:nil?)
            tuple
          end
          raise ArgumentError, "duplicate unique key #{key.join(',')}" unless values.uniq.length == values.length
        end
      end
    end

    # Keeps committed and rolled-back postconditions separate. Prism derives
    # the transaction shape; without a checked DB state model, these clauses
    # remain UNKNOWN and cannot promote a proof result.
    class TransactionContract
      DATABASE_CALLS = %w[
        transaction save! save create! create update! update update_all insert! insert delete! delete
        delete_all destroy! destroy where find find_by find_by! pluck count reload lock! after_commit
      ].freeze
      EXTERNAL_IO_CALLS = %w[deliver_now deliver_later publish broadcast write].freeze
      PURE_CALLS = %w[+ - * == != < <= > >= && || ! -@].freeze

      def initialize(method, source_digest)
        @method = method
        @source_digest = source_digest
      end

      def run(database_model: nil, input: nil)
        clauses = @method[:clauses].select { |clause| %w[ensures_commit ensures_rollback].include?(clause[:kind]) }
        return [] if clauses.empty?

        parsed = Prism.parse(@method[:body].to_s)
        return clauses.map { |clause| unknown(clause, 'TRANSACTION_BODY_PARSE_FAILED', parsed.errors.map(&:message)) } unless parsed.success?

        @local_names = Array(@method[:params]).map { |parameter| parameter[:name].to_s }
        events, unknown_calls = source_events(parsed.value)
        transaction_blocks = events.select { |event| event[:event] == 'transaction_enter' }
        rollback_events = events.select { |event| %w[rollback_raise exception_raise].include?(event[:event]) }
        rollback_in_transaction = rollback_events.any? do |raise_event|
          transaction_blocks.any? do |transaction_event|
            raise_event[:offset] >= transaction_event[:block_start] && raise_event[:offset] < transaction_event[:block_end]
          end
        end
        normal_completion = transaction_blocks.any? && !unconditional_raise?(parsed.value) &&
          events.none? { |event| event[:event] == 'nonlocal_exit' }
        commit_possible = normal_completion && (!rollback_in_transaction || conditional_raise?(parsed.value))
        rollback_possible = rollback_in_transaction

        clauses.each_with_index.map do |clause, index|
          expected_exit = clause[:kind] == 'ensures_commit' ? 'commit' : 'rollback'
          exit_possible = expected_exit == 'commit' ? commit_possible : rollback_possible
          expression_error = contract_expression_error(clause[:text])
          reason = if expression_error
                     'TRANSACTION_CLAUSE_UNSUPPORTED'
                   elsif transaction_blocks.empty?
                     'TRANSACTION_BOUNDARY_MISSING'
                   elsif !exit_possible
                     'TRANSACTION_EXIT_UNREACHABLE'
                   elsif !unknown_calls.empty?
                     'TRANSACTION_EFFECT_UNSUPPORTED'
                   else
                     'DATABASE_STATE_MODEL_MISSING'
                   end
          obligation = {
            id: "#{@method[:target]}:#{clause[:kind]}:#{clauses[0...index].count { |item| item[:kind] == clause[:kind] } + 1}",
            claim: clause[:text], status: 'UNKNOWN',
            scope: "#{expected_exit}_exit", requested_scope: 'source', backend: 'none',
            assurance: 'unknown', basis: nil, axioms: [], assumptions: [],
            trusted_components: ['Prism parser', 'RubyVow transaction event classifier'], dependency_ids: [],
            source_digest: @source_digest,
            spec_digest: Digest::SHA256.hexdigest([clause[:kind], clause[:text], @method[:body].to_s].join("\0")),
            artifact_digest: nil,
            evidence: {
              source_target: @method[:target], source_body_digest: Digest::SHA256.hexdigest(@method[:body].to_s),
              clause_line: clause[:line], clause_kind: clause[:kind], clause_text: clause[:text],
              source_events: events, syntactic_exit_candidates: { 'commit' => commit_possible, 'rollback' => rollback_possible },
              unknown_calls: unknown_calls, expression_parse_error: expression_error,
              database_state_proof: 'not_available'
            },
            counterexample: nil, reason_codes: [reason],
            message: expression_error || 'Source-derived transaction exit found, but no checked adapter/schema state model proves this postcondition'
          }
          if database_model
            result = replay_database_model(clause, database_model, input)
            obligation.merge!(result)
          end
          obligation
        end
      end

      private

      def source_events(root)
        events = []
        unknown_calls = []
        visit = lambda do |node|
          if node.is_a?(Prism::CallNode)
            name = node.name.to_s
            receiver = node.receiver&.location&.slice
            if name == 'transaction' && node.block
              block_location = node.block.location
              events << event(node, 'transaction_enter', receiver: receiver,
                              block_start: block_location.start_offset, block_end: block_location.end_offset)
            elsif %w[raise fail].include?(name)
              exception = node.arguments&.arguments&.first&.location&.slice
              kind = exception == 'ActiveRecord::Rollback' ? 'rollback_raise' : 'exception_raise'
              events << event(node, kind, exception: exception)
            elsif name == 'new'
              events << event(node, 'record_construct', receiver: receiver)
            elsif DATABASE_CALLS.include?(name)
              kind = name == 'after_commit' ? 'after_commit_register' : 'database_call'
              events << event(node, kind, call: name, receiver: receiver)
            elsif EXTERNAL_IO_CALLS.include?(name)
              events << event(node, 'external_io', call: name, receiver: receiver)
            elsif !PURE_CALLS.include?(name) && !local_reference?(node)
              unknown_calls << { call: name, receiver: receiver, line: node.location.start_line }
            end
          elsif node.is_a?(Prism::ReturnNode) || node.is_a?(Prism::BreakNode) || node.is_a?(Prism::NextNode)
            events << event(node, 'nonlocal_exit', exit_kind: node.class.name.split('::').last)
          end
          node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
        end
        visit.call(root)
        [events.sort_by { |item| [item[:line], item[:column]] }, unknown_calls]
      end

      def local_reference?(node)
        node.receiver.nil? && node.arguments.nil? && node.block.nil? && @local_names.include?(node.name.to_s)
      end

      def contract_expression_error(text)
        expression = IR::Expression.new(text.to_s)
        types = Array(@method[:params]).to_h do |parameter|
          type = { 'Integer' => :integer, 'Bool' => :boolean }.fetch(parameter[:type], :unsupported)
          [parameter[:name], type]
        end
        result_type = { 'Integer' => :integer, 'Bool' => :boolean }.fetch(@method[:return_type], :unsupported)
        types['result'] = result_type
        return "transaction postcondition must be Bool, got #{expression.inferred_type(expression.tree, types)}" unless
          expression.inferred_type(expression.tree, types) == :boolean
        nil
      rescue IR::ParseError => error
        error.message
      end

      def event(node, name, **details)
        { event: name, line: node.location.start_line, column: node.location.start_column,
          offset: node.location.start_offset }.merge(details)
      end

      def replay_database_model(clause, database_model, input)
        unless database_model.is_a?(TransactionDatabaseModel)
          return model_unknown('TRANSACTION_MODEL_INVALID', 'Expected a checked TransactionDatabaseModel')
        end
        unless input.is_a?(Hash)
          return model_unknown('TRANSACTION_ENTRY_WITNESS_REQUIRED', 'A concrete nonvacuous method input is required for model replay')
        end
        params = Array(@method[:params])
        expected_names = params.map { |parameter| parameter[:name].to_s }.sort
        normalized_input = input.to_h { |name, value| [name.to_s, value] }
        return model_unknown('TRANSACTION_ENTRY_WITNESS_INVALID', 'Model input does not exactly match method parameters') unless normalized_input.keys.sort == expected_names
        return model_unknown('TRANSACTION_ENTRY_WITNESS_INVALID', 'Model input violates declared parameter types') unless
          params.all? { |parameter| value_matches_type?(normalized_input.fetch(parameter[:name].to_s), parameter[:type]) }
        return model_unknown('TRANSACTION_SCHEMA_UNSUPPORTED', 'The declared model class and table schema do not match') unless
          database_model.schema.name == database_model.model_class

        preconditions = @method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| IR::Expression.new(item[:text]) }
        return model_unknown('TRANSACTION_ENTRY_WITNESS_INVALID', 'Concrete model input does not satisfy every requires clause') unless
          preconditions.all? { |expression| expression.evaluate(normalized_input) == true }

        program = Prism.parse(@method[:body].to_s)
        return model_unknown('TRANSACTION_BODY_PARSE_FAILED', 'Method body changed or is not parseable') unless program.success?
        statements = program.value.statements.body
        return model_unknown('TRANSACTION_MODEL_UNSUPPORTED', 'Only one source transaction block is in the supported model') unless statements.length == 1
        transaction = statements.first
        return model_unknown('TRANSACTION_MODEL_UNSUPPORTED', 'Expected one block-form transaction on the declared model class') unless
          transaction.is_a?(Prism::CallNode) && transaction.name.to_s == 'transaction' && transaction.block &&
          transaction.receiver&.location&.slice == database_model.model_class

        block_statements = transaction.block.body&.body || []
        pending_rows = []
        external_events = []
        result_value = nil
        result_known = false
        exit_kind = 'commit'
        source_events = []
        block_statements.each do |statement|
          write_call = if statement.is_a?(Prism::CallNode) && statement.name.to_s == 'create!' &&
                          statement.receiver&.location&.slice == database_model.model_class
                         statement
                       elsif statement.is_a?(Prism::CallNode) && statement.name.to_s == 'save!' &&
                             statement.receiver.is_a?(Prism::CallNode) && statement.receiver.name.to_s == 'new' &&
                             statement.receiver.receiver&.location&.slice == database_model.model_class
                         statement.receiver
                       end
          if write_call
            row = keyword_row(write_call, normalized_input)
            return model_unknown('TRANSACTION_MODEL_UNSUPPORTED', 'create!/save! arguments do not match the declared schema') unless row
            begin
              pending_rows << database_model.insert_row(row, pending_rows: pending_rows)
            rescue TypeError, ArgumentError => error
              return model_unknown('TRANSACTION_SCHEMA_VIOLATION', error.message)
            end
            result_known = false
            source_events << { 'event' => 'write_attempt', 'call' => statement.name.to_s,
                               'model' => database_model.model_class, 'row' => row }
          elsif statement.is_a?(Prism::CallNode) && %w[raise fail].include?(statement.name.to_s)
            exception = statement.arguments&.arguments&.first&.location&.slice
            return model_unknown('TRANSACTION_MODEL_UNSUPPORTED', 'Only ActiveRecord::Rollback is modeled on rollback exits') unless
              exception == 'ActiveRecord::Rollback'
            exit_kind = 'rollback'
            result_value = nil
            result_known = true
            source_events << { 'event' => 'rollback', 'exception' => exception }
            break
          elsif statement.is_a?(Prism::CallNode) && EXTERNAL_IO_CALLS.include?(statement.name.to_s)
            arguments = Array(statement.arguments&.arguments).map do |argument|
              source_value(argument, normalized_input)
            end
            external_events << { 'event' => 'external_io', 'call' => statement.name.to_s, 'arguments' => arguments }
            source_events << external_events.last
            result_known = false
          else
            expression_text = statement.location.slice
            begin
              result_value = IR::Expression.new(expression_text).evaluate(normalized_input)
              result_known = true
            rescue IR::ParseError, KeyError, TypeError, ArgumentError
              return model_unknown('TRANSACTION_MODEL_UNSUPPORTED', "Unsupported transaction statement #{expression_text.inspect}")
            end
            source_events << { 'event' => 'body_expression', 'source' => expression_text, 'value' => result_value }
          end
        end

        expected_exit = clause[:kind] == 'ensures_commit' ? 'commit' : 'rollback'
        return model_unknown('TRANSACTION_EXIT_NOT_REACHED', "Concrete source replay reached #{exit_kind}, not #{expected_exit}") unless exit_kind == expected_exit
        return model_unknown('TRANSACTION_RESULT_UNSUPPORTED', 'The committed block result is produced by an unsupported call') if exit_kind == 'commit' && !result_known
        committed_rows = exit_kind == 'commit' ? database_model.initial_rows + pending_rows : database_model.initial_rows
        environment = normalized_input.merge('result' => result_value)
        expression = IR::Expression.new(clause[:text].to_s)
        satisfied = expression.evaluate(environment) == true
        evidence = {
          model_replay: true, model_status: satisfied ? 'TESTED' : 'REFUTED',
          model_scope: 'one concrete input, one connection, declared finite table schema',
          adapter: database_model.adapter, isolation: database_model.isolation,
          connection_count: database_model.connection_count, schema_digest: database_model.schema_digest,
          runtime_execution: false,
          input: normalized_input, exit: exit_kind, result: result_value,
          initial_rows: database_model.initial_rows, writes_attempted: pending_rows,
          rows_after_exit: committed_rows, external_io_events: external_events,
          source_replay_events: source_events,
          assumption: 'The declared schema and transaction adapter model match the runtime adapter; this replay does not execute Ruby or the database.'
        }
        {
          status: satisfied ? 'TESTED' : 'REFUTED', backend: 'rubyvow_finite_transaction_model',
          assurance: satisfied ? 'single_witness_model_replay' : 'single_witness_model_counterexample',
          assumptions: [evidence[:assumption]], trusted_components: ['Prism parser', 'RubyVow finite transaction model'],
          spec_digest: Digest::SHA256.hexdigest([@source_digest, database_model.schema_digest, clause[:kind], clause[:text],
                                                  @method[:body].to_s, JSON.generate(normalized_input)].join("\0")),
          evidence: evidence,
          counterexample: satisfied ? nil : { input: normalized_input, exit: exit_kind, result: result_value,
                                               writes_attempted: pending_rows, rows_after_exit: committed_rows,
                                               external_io_events: external_events },
          reason_codes: [satisfied ? 'DATABASE_MODEL_WITNESS_ONLY' : 'DATABASE_MODEL_COUNTEREXAMPLE']
        }
      rescue IR::ParseError, KeyError, ArgumentError, TypeError => error
        model_unknown('TRANSACTION_MODEL_UNSUPPORTED', error.message)
      end

      def keyword_row(call, environment)
        arguments = call.arguments&.arguments
        return nil unless arguments&.length == 1 && arguments.first.is_a?(Prism::KeywordHashNode)
        arguments.first.elements.to_h do |association|
          return nil unless association.is_a?(Prism::AssocNode)
          key = association.key.location.slice.to_s.delete_suffix(':').to_s.delete_prefix(':')
          value = source_value(association.value, environment)
          [key, value]
        end
      end

      def source_value(node, environment)
        case node
        when Prism::IntegerNode then node.value
        when Prism::StringNode then node.unescaped
        when Prism::TrueNode then true
        when Prism::FalseNode then false
        when Prism::NilNode then nil
        else IR::Expression.new(node.location.slice.to_s).evaluate(environment)
        end
      end

      def value_matches_type?(value, type)
        case type.to_s
        when 'Integer' then value.is_a?(Integer)
        when 'Bool' then value == true || value == false
        when 'String' then value.is_a?(String)
        else false
        end
      end

      def model_unknown(code, message)
        { status: 'UNKNOWN', backend: 'rubyvow_finite_transaction_model', assurance: 'unknown', assumptions: [],
          evidence: { model_replay: false }, counterexample: nil, reason_codes: [code], message: message }
      end

      def unconditional_raise?(root)
        root.is_a?(Prism::ProgramNode) && root.statements.body.length == 1 &&
          root.statements.body.first.is_a?(Prism::CallNode) && %w[raise fail].include?(root.statements.body.first.name.to_s)
      end

      def conditional_raise?(root)
        found = false
        visit = lambda do |node|
          found = true if node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode) || node.is_a?(Prism::CaseNode)
          node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
        end
        visit.call(root)
        found
      end

      def unknown(clause, code, messages)
        {
          id: "#{@method[:target]}:#{clause[:kind]}:1", claim: clause[:text], status: 'UNKNOWN',
          scope: clause[:kind] == 'ensures_commit' ? 'commit_exit' : 'rollback_exit', requested_scope: 'source',
          backend: 'none', assurance: 'unknown', basis: nil, axioms: [], assumptions: [],
          trusted_components: ['Prism parser'], dependency_ids: [], source_digest: @source_digest,
          spec_digest: Digest::SHA256.hexdigest([clause[:kind], clause[:text], @method[:body].to_s].join("\0")),
          artifact_digest: nil, evidence: { parse_errors: messages }, counterexample: nil, reason_codes: [code]
        }
      end
    end
  end
end
