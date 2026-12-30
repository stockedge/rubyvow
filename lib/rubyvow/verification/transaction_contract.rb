# frozen_string_literal: true

require 'digest'

module RubyVow
  module Verification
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

      def run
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
          {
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
