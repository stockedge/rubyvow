# frozen_string_literal: true

require "json"
require "digest"
require_relative "../ir/expression"

module RubyVow
  module Analysis
    # Small, deterministic example-guided synthesizer. It proposes expressions
    # from a fixed grammar and never changes a contract or marks a candidate as
    # approved. A unique candidate is unique only within the reported grammar.
    class OfflineSynthesis
      def synthesize(examples:, max_candidates: 10_000)
        return result('CONTRADICTORY_SPEC', [], 0, 'same input has conflicting required outputs') if contradictory?(examples)
        return result('UNKNOWN', [], 0, 'at least one example is required') if examples.empty?
        names = examples.first.fetch(:input).keys.map(&:to_s)
        expected_names = names.sort
        return result('UNKNOWN', [], 0, 'all examples must use the same input variables') unless examples.all? { |example| example.fetch(:input).keys.map(&:to_s).sort == expected_names }
        kind = value_kind(examples.first.fetch(:expected))
        return result('UNKNOWN', [], 0, 'mixed output types are unsupported') unless examples.all? { |example| value_kind(example.fetch(:expected)) == kind }
        return result('UNKNOWN', [], 0, 'only Integer and Bool outputs are supported') unless %i[integer boolean].include?(kind)

        expressions = grammar(names, kind)
        return result('SEARCH_LIMIT', [], max_candidates, 'candidate grammar exceeds the configured budget') if expressions.length > max_candidates
        matching = expressions.select do |expression|
          begin
            evaluator = IR::Expression.new(expression)
            examples.all? { |example| evaluator.evaluate(example.fetch(:input).transform_keys(&:to_s)) == example.fetch(:expected) }
          rescue IR::ParseError, KeyError, TypeError, NoMethodError, ZeroDivisionError
            false
          end
        end
        status = case matching.length
                 when 0 then 'NO_CANDIDATE'
                 when 1 then 'UNIQUE_CANDIDATE'
                 else 'AMBIGUOUS'
                 end
        result(status, matching, expressions.length, nil)
      rescue KeyError, ArgumentError => error
        result('UNKNOWN', [], 0, error.message)
      end

      # Return a proposed in-memory patch. The caller remains responsible for
      # review and re-verification against the immutable approved contract.
      def repair(source:, old_expression:, synthesis:, spec_change_proposal: nil)
        unless synthesis[:status] == 'UNIQUE_CANDIDATE' && synthesis[:candidates].length == 1
          return { status: synthesis[:status], repaired_source: nil, approved: false, errors: ['repair requires one unique grammar candidate'] }
        end
        count = source.scan(Regexp.new(Regexp.escape(old_expression))).length
        return { status: 'UNKNOWN', repaired_source: nil, approved: false, errors: ['mutation site is not unique'] } unless count == 1
        replacement = synthesis[:candidates].first
        repaired = source.sub(old_expression, replacement)
        proposals = spec_change_proposal ? [{ proposal: spec_change_proposal.to_s, status: 'UNAPPROVED' }] : []
        { status: 'PROPOSED_REPAIR', repaired_source: repaired, approved: false,
          patch: { from: old_expression, to: replacement }, source_digest: Digest::SHA256.hexdigest(source),
          repaired_digest: Digest::SHA256.hexdigest(repaired), approval_changed: false,
          spec_change_proposals: proposals }
      end

      # Produce a deterministic, in-memory Boolean repair proposal from a
      # complete finite truth table. It validates the proposed expression by
      # replaying every row. This is bounded example evidence, never a proof
      # or an approval, and it never writes the source file.
      def propose_boolean_repair(source:, old_expression:, examples:, max_candidates: 20_000)
        return repair_error("REPAIR_INPUT_INVALID", "source, old_expression, and examples are required") unless
          source.is_a?(String) && old_expression.is_a?(String) && !old_expression.empty? && examples.is_a?(Array)
        return repair_error("REPAIR_INPUT_INVALID", "max_candidates must be a positive Integer") unless
          max_candidates.is_a?(Integer) && max_candidates.positive?
        return repair_error("REPAIR_SITE_NOT_UNIQUE", "old expression must occur exactly once") unless
          source.scan(Regexp.new(Regexp.escape(old_expression))).length == 1
        return repair_error("REPAIR_EXAMPLES_INVALID", "examples must be nonempty hashes with Boolean inputs and outputs") if
          examples.empty? || examples.any? do |example|
            !example.is_a?(Hash) || !example[:input].is_a?(Hash) || ![true, false].include?(example[:expected]) ||
              example[:input].values.any? { |value| ![true, false].include?(value) }
          end

        names = examples.first.fetch(:input).keys.map(&:to_s).sort
        return repair_error("REPAIR_INPUT_NAMES", "all examples must have the same Boolean input names") unless
          names.length.between?(1, 8) && examples.all? { |example| example.fetch(:input).keys.map(&:to_s).sort == names }
        domain_size = 2**names.length
        rows_by_input = examples.to_h do |example|
          input = example.fetch(:input).transform_keys(&:to_s).sort.to_h
          [JSON.generate(input), example.fetch(:expected)]
        end
        return repair_error("REPAIR_EXAMPLES_CONFLICT", "duplicate input rows have conflicting expected outputs") unless
          rows_by_input.length == examples.length
        return repair_error("REPAIR_DOMAIN_INCOMPLETE", "semantic repair requires every Boolean input row",
          domain_size: domain_size, observed_rows: rows_by_input.length) unless rows_by_input.length == domain_size
        expected_domain = names.map { |name| [name, [false, true]] }.to_h
        complete_keys = expected_domain.values.first.product(*expected_domain.values.drop(1)).map do |values|
          JSON.generate(names.zip(values).to_h)
        end
        return repair_error("REPAIR_DOMAIN_INCOMPLETE", "examples do not cover the complete Boolean domain",
          domain_size: domain_size, observed_rows: rows_by_input.length) unless (complete_keys - rows_by_input.keys).empty?

        candidates = boolean_repair_grammar(names)
        return repair_error("REPAIR_SEARCH_LIMIT", "bounded grammar has #{candidates.length} candidates; limit is #{max_candidates}",
          searched: max_candidates) if candidates.length > max_candidates
        matching = candidates.select do |candidate|
          evaluator = IR::Expression.new(candidate)
          examples.all? { |example| evaluator.evaluate(example.fetch(:input).transform_keys(&:to_s)) == example.fetch(:expected) }
        rescue IR::ParseError, KeyError, TypeError, NoMethodError
          false
        end
        return repair_error("REPAIR_NO_CANDIDATE", "no candidate in the bounded Boolean grammar matches the complete table",
          searched: candidates.length, domain_size: domain_size) if matching.empty?

        selected = matching.min_by { |candidate| [boolean_operator_count(candidate), candidate.length, candidate] }
        repaired_source = source.sub(old_expression, selected)
        # Replay the candidate against the full independent row set after the
        # source substitution. Keep this separate from grammar enumeration.
        raise "REPAIR_REPLAY_FAILED" unless examples.all? do |example|
          IR::Expression.new(selected).evaluate(example.fetch(:input).transform_keys(&:to_s)) == example.fetch(:expected)
        end
        { status: "PROPOSED_REPAIR", approved: false, proof_status: "NOT_PROVED",
          reason_codes: %w[PROPOSAL_ONLY NO_APPROVAL NO_FORMAL_PROOF],
          candidate_expression: selected, repaired_source: repaired_source,
          source_digest: Digest::SHA256.hexdigest(source), repaired_digest: Digest::SHA256.hexdigest(repaired_source),
          domain_size: domain_size, replayed_rows: examples.length, searched: candidates.length,
          matching_candidates: matching.length,
          selection_rule: "minimum operator count, then length, then lexical order",
          scope: "complete finite Boolean truth table and bounded expression grammar" }
      rescue IR::ParseError, KeyError, ArgumentError => error
        repair_error("REPAIR_ANALYSIS_ERROR", error.message)
      end

      private

      def grammar(names, output)
        terms = if output == :boolean
                  names + %w[true false]
                elsif output == :integer
                  names + %w[0 1 -1]
                else
                  return []
                end
        expressions = terms.dup
        if output == :boolean
          ranks = terms.each_with_index.to_h
          expressions.concat(terms.map { |term| "(!#{term})" })
          terms.product(terms).each do |left, right|
            %w[&& || == !=].each do |operator|
              next if ranks.fetch(left) > ranks.fetch(right)
              expressions << "(#{left} #{operator} #{right})"
            end
          end
        elsif output == :integer
          ranks = terms.each_with_index.to_h
          terms.product(terms).each do |left, right|
            %w[+ - *].each do |operator|
              next if %w[+ *].include?(operator) && ranks.fetch(left) > ranks.fetch(right)
              expressions << "(#{left} #{operator} #{right})"
            end
          end
        end
        expressions.uniq.sort
      end

      def boolean_repair_grammar(names)
        terms = names + %w[true false]
        atoms = terms + names.map { |name| "(!#{name})" }
        simple = terms.product(terms).flat_map do |left, right|
          next [] if left > right
          ["(#{left} && #{right})", "(#{left} || #{right})"]
        end
        inner = (atoms + simple).uniq
        nested = atoms.product(simple).flat_map do |atom, expression|
          ["(#{atom} && #{expression})", "(#{expression} && #{atom})",
            "(#{atom} || #{expression})", "(#{expression} || #{atom})"]
        end
        (atoms + simple + nested).uniq.sort
      end

      def boolean_operator_count(expression)
        expression.scan(/&&|\|\||!|==|!=/).length
      end

      def repair_error(code, message, extra = {})
        { status: "UNKNOWN", approved: false, proof_status: "NOT_PROVED",
          reason_codes: [code, "NO_APPROVAL", "NO_FORMAL_PROOF"], errors: [message] }.merge(extra)
      end

      def value_kind(value)
        return :boolean if value == true || value == false
        return :integer if value.is_a?(Integer)
        :unsupported
      end

      def contradictory?(examples)
        examples.group_by { |example| JSON.generate(example.fetch(:input).transform_keys(&:to_s).sort.to_h) }
                .any? { |_input, records| records.map { |record| record.fetch(:expected) }.uniq.length > 1 }
      end

      def result(status, candidates, searched, message)
        { status: status, candidates: candidates, searched: searched, approved: false,
          reason: message, scope: 'fixed finite expression grammar' }
      end
    end
  end
end
