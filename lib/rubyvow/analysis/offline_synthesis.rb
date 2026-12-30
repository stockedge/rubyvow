# frozen_string_literal: true

require "json"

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
