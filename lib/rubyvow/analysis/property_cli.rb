# frozen_string_literal: true

require "json"
require "digest"
require_relative "../ir/expression"

module RubyVow
  module Analysis
    # Small deterministic CLI-facing property runner. It evaluates only the
    # RubyVow expression grammar; it never evals manifest text as Ruby.
    module PropertyCLI
      module_function

      def pbt(manifest, seed:, runs: nil)
        property, generators = parse_manifest(manifest)
        count = runs || manifest.fetch("runs", 100)
        raise ArgumentError, "runs must be an integer from 1 to 100000" unless count.is_a?(Integer) && count.between?(1, 100_000)
        raise ArgumentError, "seed must be an integer" unless seed.is_a?(Integer)
        rng = Random.new(seed)
        failure = nil
        generated = 0
        count.times do
          input = generators.to_h { |name, spec| [name, generate(spec, rng)] }
          generated += 1
          unless evaluate(property, input)
            failure = input
            break
          end
        end
        shrunk, steps = failure ? shrink(property, failure, generators) : [nil, 0]
        status = failure ? "REFUTED" : "TESTED"
        { "schema" => 1, "status" => status, "property" => property,
          "property_digest" => Digest::SHA256.hexdigest(property), "seed" => seed,
          "search_limit" => count, "generated" => generated, "rejected" => 0,
          "original_input" => failure, "counterexample" => shrunk,
          "shrink_steps" => steps,
          "assurance" => "seeded_random_testing", "complete" => false,
          "reason_codes" => failure ? ["PROPERTY_COUNTEREXAMPLE"] : ["SAMPLED_ONLY"] }
      end

      def replay(report)
        raise ArgumentError, "counterexample report must be an object" unless report.is_a?(Hash)
        property = report.fetch("property")
        input = report.fetch("counterexample")
        raise ArgumentError, "counterexample input must be an object" unless input.is_a?(Hash)
        expected_digest = Digest::SHA256.hexdigest(property)
        raise ArgumentError, "property digest mismatch" unless report.fetch("property_digest") == expected_digest
        reproduced = !evaluate(property, input)
        { "schema" => 1, "status" => reproduced ? "REFUTED" : "ERROR",
          "reproduced" => reproduced, "property_digest" => expected_digest,
          "input" => input, "assurance" => "same_expression_concrete_replay",
          "complete" => false, "reason_codes" => reproduced ? ["COUNTEREXAMPLE_REPLAYED"] : ["COUNTEREXAMPLE_NOT_REPRODUCED"] }
      end

      def model_check(manifest)
        property, generators = parse_manifest(manifest)
        raise ArgumentError, "model-check supports finite integer ranges only" unless generators.values.all? { |spec| spec["type"] == "integer" }
        combinations = generators.map { |_name, spec| (spec.fetch("min")..spec.fetch("max")).to_a }
        total = combinations.reduce(1) { |n, values| n * values.length }
        raise ArgumentError, "finite model exceeds 100000 states" if total > 100_000
        states = [{}]
        generators.each_with_index do |(name, _spec), index|
          states = states.flat_map { |state| combinations[index].map { |value| state.merge(name => value) } }
        end
        bad = states.find { |input| !evaluate(property, input) }
        { "schema" => 1, "status" => bad ? "REFUTED" : "BOUNDED",
          "property" => property, "property_digest" => Digest::SHA256.hexdigest(property),
          "explored" => states.length, "search_limit" => total,
          "counterexample" => bad, "assurance" => "exhaustive_finite_model",
          "complete" => false, "reason_codes" => bad ? ["MODEL_COUNTEREXAMPLE"] : ["FINITE_MODEL_ONLY"] }
      end

      def parse_manifest(manifest)
        raise ArgumentError, "manifest must be an object" unless manifest.is_a?(Hash)
        property = manifest.fetch("property")
        raise ArgumentError, "property must be a nonempty expression" unless property.is_a?(String) && !property.strip.empty?
        generators = manifest.fetch("generators")
        raise ArgumentError, "generators must be a nonempty object" unless generators.is_a?(Hash) && !generators.empty?
        normalized = generators.to_h do |raw_name, spec|
          name = raw_name.to_s
          raise ArgumentError, "invalid generator name: #{name}" unless name.match?(/\A[a-zA-Z_][a-zA-Z0-9_]*\z/)
          raise ArgumentError, "generator #{name} must be an object" unless spec.is_a?(Hash)
          case spec.fetch("type")
          when "integer"
            min = spec.fetch("min")
            max = spec.fetch("max")
            raise ArgumentError, "integer bounds for #{name} must be ordered integers" unless min.is_a?(Integer) && max.is_a?(Integer) && min <= max && max - min <= 1_000_000
          when "boolean"
            # Boolean generator has a fixed two-value domain.
          else
            raise ArgumentError, "unsupported generator type for #{name}"
          end
          [name, spec]
        end
        [property, normalized]
      end

      def evaluate(property, input)
        value = RubyVow::IR::Expression.new(property).evaluate(input)
        raise ArgumentError, "property expression must evaluate to Boolean" unless value == true || value == false
        value
      end

      def generate(spec, rng)
        spec["type"] == "boolean" ? rng.rand(2).zero? : rng.rand(spec.fetch("min")..spec.fetch("max"))
      end

      def shrink(property, input, generators)
        current = input.dup
        accepted = 0
        loop do
          changed = false
          current.keys.sort.each do |name|
            next unless generators.fetch(name)["type"] == "integer"
            value = current.fetch(name)
            candidates = shrink_values(value).select do |candidate|
              candidate >= generators.fetch(name).fetch("min") && candidate <= generators.fetch(name).fetch("max") && candidate.abs < value.abs
            end.sort_by(&:abs)
            candidate = candidates.find do |candidate_value|
              evaluate(property, current.merge(name => candidate_value)) == false
            end
            next unless candidate
            current[name] = candidate
            accepted += 1
            changed = true
          end
          break unless changed
        end
        [current, accepted]
      end

      def shrink_values(value)
        return [] if value.zero?
        sign = value.negative? ? -1 : 1
        [0, sign, sign * (value.abs / 2)].uniq.reject { |n| n == value }
      end
    end
  end
end
