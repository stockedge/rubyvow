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
        pre_shrink_failed = failure && !evaluate(property, failure)
        post_shrink_failed = shrunk && !evaluate(property, shrunk)
        raise "shrinker lost the counterexample" if failure && !post_shrink_failed
        status = failure ? "REFUTED" : "TESTED"
        { "schema" => 1, "status" => status, "property" => property,
          "property_digest" => Digest::SHA256.hexdigest(property), "seed" => seed,
          "generators" => generators, "search_limit" => count, "generated" => generated,
          "rejected" => 0, "discarded" => 0,
          "original_input" => failure, "counterexample" => shrunk,
          "shrink_steps" => steps, "pre_shrink_reproduced" => !!pre_shrink_failed,
          "post_shrink_reproduced" => !!post_shrink_failed,
          "assurance" => "seeded_random_testing", "complete" => false,
          "reason_codes" => failure ? ["PROPERTY_COUNTEREXAMPLE"] : ["SAMPLED_ONLY"] }
      end

      def replay(report)
        raise ArgumentError, "counterexample report must be an object" unless report.is_a?(Hash)
        validate_report_envelope!(report, assurance: report["assurance"])
        return replay_model_check(report) if report["assurance"] == "exhaustive_finite_model"
        raise ArgumentError, "unsupported counterexample assurance" unless report.fetch("assurance") == "seeded_random_testing"
        raise ArgumentError, "PBT counterexample report status mismatch" unless report.fetch("status") == "REFUTED"
        property = report.fetch("property")
        input = report.fetch("counterexample")
        generators = report.fetch("generators")
        raise ArgumentError, "counterexample input must be an object" unless input.is_a?(Hash)
        _, parsed_generators = parse_manifest("property" => property, "generators" => generators)
        expected_digest = Digest::SHA256.hexdigest(property)
        raise ArgumentError, "property digest mismatch" unless report.fetch("property_digest") == expected_digest
        validate_input!(input, parsed_generators)
        original = report.fetch("original_input")
        raise ArgumentError, "original input must be an object" unless original.is_a?(Hash)
        validate_input!(original, parsed_generators)
        raise ArgumentError, "original failure does not reproduce" if evaluate(property, original)
        raise ArgumentError, "pre-shrink evidence mismatch" unless report.fetch("pre_shrink_reproduced") == true
        reproduced = !evaluate(property, input)
        raise ArgumentError, "post-shrink evidence mismatch" unless report.fetch("post_shrink_reproduced") == reproduced
        raise ArgumentError, "counterexample must preserve the failure" unless reproduced
        expected_shrunk, expected_steps = shrink(property, original, parsed_generators)
        raise ArgumentError, "shrink evidence mismatch" unless input == expected_shrunk && report.fetch("shrink_steps") == expected_steps
        seed = report.fetch("seed")
        limit = report.fetch("search_limit")
        raise ArgumentError, "invalid seed or search limit" unless seed.is_a?(Integer) && limit.is_a?(Integer)
        sampled = pbt({ "property" => property, "generators" => parsed_generators }, seed: seed, runs: limit)
        %w[generated rejected discarded original_input counterexample shrink_steps].each do |field|
          raise ArgumentError, "seeded run evidence mismatch: #{field}" unless report.fetch(field) == sampled.fetch(field)
        end
        { "schema" => 1, "status" => reproduced ? "REFUTED" : "ERROR",
          "reproduced" => reproduced, "property_digest" => expected_digest,
          "input" => input, "assurance" => "same_expression_concrete_replay",
          "complete" => false, "reason_codes" => reproduced ? ["COUNTEREXAMPLE_REPLAYED"] : ["COUNTEREXAMPLE_NOT_REPRODUCED"] }
      end

      def replay_model_check(report)
        raise ArgumentError, "finite model report assurance mismatch" unless report.fetch("assurance") == "exhaustive_finite_model"
        property = report.fetch("property")
        _, generators = parse_manifest("property" => property, "generators" => report.fetch("generators"))
        raise ArgumentError, "model replay supports finite integer ranges only" unless generators.values.all? { |spec| spec["type"] == "integer" }
        expected = model_check("property" => property, "generators" => generators)
        %w[status explored search_limit enumeration_complete counterexample].each do |field|
          raise ArgumentError, "finite model evidence mismatch: #{field}" unless report.fetch(field) == expected.fetch(field)
        end
        raise ArgumentError, "finite model property digest mismatch" unless report.fetch("property_digest") == Digest::SHA256.hexdigest(property)
        reproduced = expected.fetch("status") == "REFUTED"
        raise ArgumentError, "finite model report status mismatch" unless report.fetch("status") == expected.fetch("status")
        { "schema" => 1, "status" => reproduced ? "REFUTED" : "BOUNDED",
          "reproduced" => reproduced, "property_digest" => report.fetch("property_digest"),
          "input" => expected.fetch("counterexample"), "explored" => expected.fetch("explored"),
          "assurance" => "exhaustive_finite_model_replay", "complete" => false,
          "reason_codes" => reproduced ? ["MODEL_COUNTEREXAMPLE_REPLAYED"] : ["FINITE_MODEL_REPLAYED"] }
      end

      def validate_report_envelope!(report, assurance:)
        raise ArgumentError, "unsupported counterexample report schema" unless report.fetch("schema") == 1
        raise ArgumentError, "counterexample report must remain incomplete" unless report.fetch("complete") == false
        raise ArgumentError, "counterexample assurance is missing" unless assurance.is_a?(String) && !assurance.empty?
      end

      def model_check(manifest)
        property, generators = parse_manifest(manifest)
        raise ArgumentError, "model-check supports finite integer ranges only" unless generators.values.all? { |spec| spec["type"] == "integer" }
        total = generators.values.reduce(1) { |n, spec| n * (spec.fetch("max") - spec.fetch("min") + 1) }
        raise ArgumentError, "finite model exceeds 100000 states" if total > 100_000
        combinations = generators.map { |_name, spec| (spec.fetch("min")..spec.fetch("max")).to_a }
        states = [{}]
        generators.each_with_index do |(name, _spec), index|
          states = states.flat_map { |state| combinations[index].map { |value| state.merge(name => value) } }
        end
        bad_index = states.index { |input| !evaluate(property, input) }
        bad = bad_index && states[bad_index]
        { "schema" => 1, "status" => bad ? "REFUTED" : "BOUNDED",
          "property" => property, "property_digest" => Digest::SHA256.hexdigest(property),
          "generators" => generators, "explored" => bad_index ? bad_index + 1 : total, "search_limit" => total,
          "enumeration_complete" => bad_index.nil?,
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

      def validate_input!(input, generators)
        raise ArgumentError, "counterexample fields do not match generators" unless input.keys.sort == generators.keys.sort
        generators.each do |name, spec|
          value = input.fetch(name)
          valid = if spec["type"] == "boolean"
                    value == true || value == false
                  else
                    value.is_a?(Integer) && value >= spec.fetch("min") && value <= spec.fetch("max")
                  end
          raise ArgumentError, "counterexample value outside generator domain: #{name}" unless valid
        end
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
