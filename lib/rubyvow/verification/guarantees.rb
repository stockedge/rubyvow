# frozen_string_literal: true

require 'digest'
require_relative 'process_runner'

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
      def classify(requested:, evidence: {}, id_prefix: 'guarantee', source_digest: nil,
                   validated_evidence_ids: [])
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
            !bound_evidence_item?(item, source_digest: source_digest,
              validated_evidence_ids: validated_evidence_ids)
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
        return unknown(id, 'EXTERNAL_CONTRACT_UNSUPPORTED', 'External variables must be named Integer or Bool values') unless
          variables.is_a?(Hash) && variables.all? { |name, type| name.to_s.match?(/\A[a-zA-Z_][a-zA-Z0-9_]*\z/) && %w[Integer Bool].include?(type.to_s) }
        pre = conjunction(preconditions)
        declarations = variables.map do |name, type|
          "(declare-const #{name} #{type.to_s == 'Bool' ? 'Bool' : 'Int'})"
        end.join("\n")
        solver = Z3.new
        feasible = exits.filter_map do |text|
          exit_expr = IR::Expression.new(text)
          all = [pre, exit_expr]
          check = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert (and #{all.map(&:smt).join(' ')}))")
          next if check[:status] == :unsat
          return unknown(id, 'EXTERNAL_CONTRACT_UNKNOWN', check[:detail]) unless check[:status] == :sat
          witness = find_witness(declarations, all, variables)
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

      # A status label by itself is not a proof. Classifier callers must pass
      # the complete source/spec-bound obligation emitted by a checker. This
      # is a structural guard; replay and trust validation remain the checker's
      # responsibility.
      def bound_evidence_item?(item, source_digest: nil, validated_evidence_ids: [])
        return false unless item.is_a?(Hash)
        return false unless item.keys.map(&:to_s).uniq.length == item.keys.length

        value = ->(key) { item.key?(key) ? item[key] : item[key.to_s] }
        id = value.call(:id)
        status = value.call(:status)
        item_source_digest = value.call(:source_digest)
        spec_digest = value.call(:spec_digest)
        assurance = value.call(:assurance)
        evidence = value.call(:evidence)
        base = id.is_a?(String) && !id.empty? && status.is_a?(String) &&
          item_source_digest.is_a?(String) && item_source_digest.match?(/\A[0-9a-f]{64}\z/) &&
          spec_digest.is_a?(String) && spec_digest.match?(/\A[0-9a-f]{64}\z/) &&
          assurance.is_a?(String) && !assurance.empty? && evidence.is_a?(Hash) && !evidence.empty? &&
          (source_digest.nil? || item_source_digest == source_digest) &&
          %w[PROVED SMT_VALID CONDITIONAL REFUTED ERROR UNKNOWN TESTED UNSUPPORTED].include?(status)
        return false unless base

        case status
        when 'PROVED'
          Array(validated_evidence_ids).include?(id) &&
            value.call(:basis) == 'relative_to_tcb' && assurance == 'kernel_checked' &&
            evidence[:lean_valid] == true && evidence[:lean_source].is_a?(String) &&
            !evidence[:lean_source].empty? &&
            value.call(:artifact_digest) == Digest::SHA256.hexdigest(evidence[:lean_source])
        when 'SMT_VALID'
          Array(validated_evidence_ids).include?(id) && value.call(:basis) == 'relative_to_tcb' &&
            %w[solver_validated solver_validated_with_lean_model_proof].include?(assurance) &&
            (evidence.key?(:z3) || evidence[:lean_valid] == true)
        when 'CONDITIONAL'
          assumptions = value.call(:assumptions)
          if assurance == 'kernel_checked_generated_model'
            certificate_digest = value.call(:translation_certificate_digest)
            Array(validated_evidence_ids).include?(id) &&
              assumptions.is_a?(Array) && !assumptions.empty? && evidence[:lean_valid] == true &&
              evidence[:emitted_ruby_reparsed] == true && certificate_digest.is_a?(String) &&
              certificate_digest.match?(/\A[0-9a-f]{64}\z/)
          else
            Array(validated_evidence_ids).include?(id) && assumptions.is_a?(Array) && !assumptions.empty? &&
              %w[finite_expression_tcb solver_validated_with_lean_model_proof].include?(assurance) &&
              (evidence.key?(:body) || evidence[:lean_valid] == true || evidence.key?(:entry_exit_witness))
          end
        when 'REFUTED'
          Array(validated_evidence_ids).include?(id) &&
            assurance == 'independently_replayed_counterexample' && value.call(:counterexample).is_a?(Hash)
        else
          true
        end
      end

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

      def find_witness(declarations, expressions, variables)
        names = variables.keys.map(&:to_s)
        query = "(set-logic ALL)\n#{declarations}\n(assert (and #{expressions.map(&:smt).join(' ')}))\n(check-sat)\n"
        query << "(get-value (#{names.join(' ')}))\n" unless names.empty?
        result = ProcessRunner.run([ENV.fetch('RUBYVOW_Z3', 'z3'), '-in', '-smt2'], input: query, timeout_seconds: 4)
        return nil if result[:timeout] || !result[:status]&.success?
        output = result[:out].strip
        return nil unless output.match?(/\Asat(?:\s|\z)/)
        return {} if names.empty?
        environment = {}
        names.each do |name|
          match = output.match(/\(\s*#{Regexp.escape(name)}\s+(-?\d+|\(-\s+\d+\)|true|false)\s*\)/m)
          return nil unless match
          raw = match[1]
          value = if raw == 'true'
                    true
                  elsif raw == 'false'
                    false
                  elsif raw.start_with?('(-')
                    -Integer(raw[/\d+/], 10)
                  else
                    Integer(raw, 10)
                  end
          return nil if variables.fetch(name, variables[name.to_sym]).to_s == 'Bool' && ![true, false].include?(value)
          return nil if variables.fetch(name, variables[name.to_sym]).to_s == 'Integer' && !value.is_a?(Integer)
          environment[name] = value
        end
        expressions.all? { |expression| expression.evaluate(environment) == true } ? environment : nil
      rescue IR::ParseError, KeyError, ArgumentError, TypeError, ZeroDivisionError
        nil
      end

      def unknown(id, code, message)
        { id: id, claim: 'external contract admits a feasible declared exit', status: 'UNKNOWN', scope: 'external contract consistency',
          backend: 'z3_plus_ir_replay', assurance: 'unknown', basis: nil, assumptions: [], evidence: nil,
          counterexample: nil, reason_codes: [code], message: message }
      end
    end
  end
end
