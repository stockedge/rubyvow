# frozen_string_literal: true

module RubyVow
  module Verification
    # Checks whether an external contract admits any concrete exit under its
    # caller precondition. This is a consistency gate only: a replay witness is
    # TESTED and never proves the external implementation or its guarantee.
    class Guarantees
      DIMENSIONS = %w[type_safety runtime_safety normal_contract exception_contract termination effects no_raise translation].freeze

      # Report requested guarantees independently. Evidence is deliberately
      # passed in from the checker; this method never invents evidence or
      # upgrades bounded witnesses to proofs. Unrequested dimensions are kept
      # separate from the obligation list, as required by RV34.
      def classify(requested:, evidence: {}, id_prefix: 'guarantee')
        requested = requested.transform_keys(&:to_s)
        evidence = evidence.transform_keys(&:to_s)
        obligations = []
        not_requested = []
        DIMENSIONS.each do |dimension|
          flag = requested.fetch(dimension, false)
          unless flag == true
            if flag != false
              obligations << { id: "#{id_prefix}:#{dimension}", dimension: dimension,
                claim: "#{dimension.tr('_', ' ')} guarantee", status: 'UNKNOWN', evidence_ids: [],
                evidence_statuses: [], reason_codes: ['GUARANTEE_REQUEST_FLAG_MALFORMED'] }
              next
            end
            not_requested << dimension
            next
          end

          raw_items = Array(evidence[dimension]).compact
          malformed = raw_items.any? do |item|
            !item.is_a?(Hash) || !(item[:id] || item['id']) || !(item[:status] || item['status'])
          end
          items = malformed ? [] : raw_items
          statuses = items.map { |item| item[:status] || item['status'] }
          obligations << {
            id: "#{id_prefix}:#{dimension}", dimension: dimension,
            claim: "#{dimension.tr('_', ' ')} guarantee", status: malformed ? 'UNKNOWN' : classify_status(statuses),
            evidence_ids: items.filter_map { |item| item[:id] || item['id'] if item.is_a?(Hash) },
            evidence_statuses: statuses,
            reason_codes: malformed ? ['GUARANTEE_EVIDENCE_MALFORMED'] : statuses.empty? ? ['GUARANTEE_EVIDENCE_MISSING'] : []
          }
        end
        unsupported_requests = requested.keys - DIMENSIONS
        { obligations: obligations, not_requested: not_requested, unsupported_requests: unsupported_requests }
      end

      def external_exit_feasibility(preconditions:, exits:, variables:, id: 'external:exit_feasibility')
        return unknown(id, 'EXTERNAL_CONTRACT_NO_EXIT', 'External contract has no declared exits') if exits.empty?
        pre = conjunction(preconditions)
        domains = variables.map { |name, type| [name.to_s, type == 'Bool' ? [false, true] : [-2, -1, 0, 1, 2]] }
        declarations = variables.map do |name, type|
          "(declare-const #{name} #{type == 'Bool' ? 'Bool' : 'Int'})"
        end.join("\n")
        solver = Z3.new
        feasible = exits.filter_map do |text|
          exit_expr = IR::Expression.new(text)
          all = [pre, exit_expr]
          check = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (and #{all.map(&:smt).join(' ')}))")
          next if check[:status] == :unsat
          return unknown(id, 'EXTERNAL_CONTRACT_UNKNOWN', check[:detail]) unless check[:status] == :sat
          witness = find_witness(domains, all)
          return unknown(id, 'EXTERNAL_CONTRACT_REPLAY_CONFLICT', 'Solver reported a feasible exit without a concrete replay witness') unless witness
          { exit: text, input: witness.slice(*variables.keys.map(&:to_s)), outcome: witness }
        end
        return unknown(id, 'EXTERNAL_CONTRACT_NO_EXIT', 'No normal or declared exception exit is feasible under the external contract') if feasible.empty?

        { id: id, claim: 'external contract admits a feasible declared exit', status: 'TESTED', scope: 'bounded concrete exit witness',
          backend: 'z3_plus_ir_replay', assurance: 'bounded_witness_only', basis: nil, assumptions: [],
          evidence: { feasible_exits: feasible,
                      spec_digest: Digest::SHA256.hexdigest(JSON.generate(preconditions: preconditions, exits: exits, variables: variables)),
                      witness_kind: 'bounded concrete replay only' },
          counterexample: nil, reason_codes: ['EXTERNAL_EXIT_WITNESS_ONLY'] }
      rescue IR::ParseError, KeyError, ArgumentError => error
        unknown(id, 'EXTERNAL_CONTRACT_UNSUPPORTED', error.message)
      end

      private

      def classify_status(statuses)
        return 'UNKNOWN' if statuses.empty?
        normalized = statuses.map { |status| status.to_s.upcase }
        return 'REFUTED' if normalized.include?('REFUTED')
        return 'ERROR' if normalized.include?('ERROR')
        return 'UNKNOWN' if normalized.any? { |status| %w[UNKNOWN TESTED UNSUPPORTED].include?(status) }
        return 'PROVED' if normalized.all? { |status| status == 'PROVED' }
        return 'SMT_VALID' if normalized.all? { |status| status == 'SMT_VALID' }
        return 'CONDITIONAL' if normalized.all? { |status| %w[CONDITIONAL SMT_VALID].include?(status) }

        'UNKNOWN'
      end

      def conjunction(conditions)
        IR::Expression.new(conditions.empty? ? 'true' : conditions.map { |condition| "(#{condition})" }.join(' && '))
      end

      def find_witness(domains, expressions)
        search = lambda do |index, environment|
          if index == domains.length
            return environment if expressions.all? { |expression| expression.evaluate(environment) == true }
            return nil
          end
          name, values = domains[index]
          values.each do |value|
            found = search.call(index + 1, environment.merge(name => value))
            return found if found
          end
          nil
        end
        search.call(0, {})
      end

      def unknown(id, code, message)
        { id: id, claim: 'external contract admits a feasible declared exit', status: 'UNKNOWN', scope: 'external contract consistency',
          backend: 'z3_plus_ir_replay', assurance: 'unknown', basis: nil, assumptions: [], evidence: nil,
          counterexample: nil, reason_codes: [code], message: message }
      end
    end
  end
end
