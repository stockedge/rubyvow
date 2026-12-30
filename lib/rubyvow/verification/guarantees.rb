# frozen_string_literal: true

module RubyVow
  module Verification
    # Checks whether an external contract admits any concrete exit under its
    # caller precondition. This is a consistency gate only: a replay witness is
    # TESTED and never proves the external implementation or its guarantee.
    class Guarantees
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
