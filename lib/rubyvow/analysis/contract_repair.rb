# frozen_string_literal: true

require "digest"
require "pathname"
require "tempfile"
require_relative "../core"
require_relative "../ir/expression"
require_relative "contract_synthesis"

module RubyVow
  module Analysis
    # Makes a temporary expression-only contract proposal. Approval is always external.
    class ContractRepair
      def initialize(synthesizer: nil)
        @synthesizer = synthesizer || ContractSynthesis.new
      end

      def propose(path:, target:, counterexamples:, max_candidates: 10_000, pins: {})
        reject("INVALID_INPUT", "path and target must be strings") unless path.is_a?(String) && target.is_a?(String)
        reject("INVALID_INPUT", "counterexamples must be nonempty string-key input hashes") unless
          counterexamples.is_a?(Array) && !counterexamples.empty? && counterexamples.all? { |row| row.is_a?(Hash) && row.keys.all? { |k| k.is_a?(String) } }
        reject("INVALID_INPUT", "max_candidates must be positive") unless max_candidates.is_a?(Integer) && max_candidates.positive?
        source_path = File.realpath(path)
        reject("INVALID_SOURCE", "path must be a regular .rbv contract") unless File.file?(source_path) && !File.symlink?(path) && File.extname(source_path) == ".rbv"
        source = File.binread(source_path)
        original_digest = Digest::SHA256.hexdigest(source)
        pins_report = check_pins(pins)
        checker_digest = RubyVow::Core.checker_digest
        parsed = Frontend::Source.new(source_path, source).parse
        reject("INVALID_SOURCE", "contract has parse errors", "errors" => stringify(parsed.errors)) unless parsed.errors.empty?
        method = parsed.methods.find { |item| item[:target] == target }
        reject("TARGET_NOT_FOUND", "qualified contract target was not found") unless method
        reject("TARGET_AMBIGUOUS", "qualified target must resolve to exactly one method") unless parsed.methods.count { |item| item[:target] == target } == 1
        expression = method[:body]
        reject("TARGET_AMBIGUOUS", "target body must be one expression") unless expression.is_a?(String) && !expression.empty?
        RubyVow::IR::Expression.new(expression)
        line_offset = source.lines.take(method.fetch(:body_line) - 1).sum(&:bytesize)
        line = source.lines.fetch(method.fetch(:body_line) - 1)
        column = line.index(expression)
        reject("ANCHOR_INVALID", "could not bind method body expression to source") unless column
        start = line_offset + column
        finish = start + expression.bytesize
        baseline = RubyVow::Core.check(source_path)
        reject("BASELINE_NOT_REFUTED", "baseline must contain a refuted obligation", "baseline" => stringify(baseline)) unless
          (baseline[:status] || baseline["status"]) == "REFUTED"
        reject("COUNTEREXAMPLE_NOT_VIOLATION", "each supplied input must violate the implementation's original postcondition") unless
          actual_violations?(method, counterexamples)

        synthesis = stringify(@synthesizer.synthesize(source: source, target: target,
          max_candidates: max_candidates, counterexamples: counterexamples))
        candidates = synthesis["candidates"]
        reject(synthesis["status"] || "SYNTHESIS_FAILED", "synthesis did not produce one unique candidate", "synthesis" => synthesis) unless
          synthesis["status"] == "UNIQUE_CANDIDATE" && candidates.is_a?(Array) && candidates.length == 1
        candidate = candidates.first
        reject("INVALID_CANDIDATE", "candidate must be a string expression") unless candidate.is_a?(String)
        begin
          RubyVow::IR::Expression.new(candidate)
        rescue RubyVow::IR::ParseError
          reject("INVALID_CANDIDATE", "candidate is not a supported expression")
        end
        repaired = source.byteslice(0, start) + candidate + source.byteslice(finish..)
        patched_parse = Frontend::Source.new(source_path, repaired).parse
        patched_method = patched_parse.methods.find { |item| item[:target] == target }
        reject("NON_EXPRESSION_PATCH", "candidate changed contract structure or another target") unless
          patched_parse.errors.empty? && patched_parse.methods.length == parsed.methods.length && patched_method &&
          patched_method[:body] == candidate && patched_method[:clauses] == method[:clauses]
        after = check_temp(source_path, repaired)
        reject("RECHECK_FAILED", "candidate failed a source obligation", "rerun" => stringify(after)) unless verified?(after) && same_obligations?(baseline, after)
        reject("SOURCE_CHANGED", "source changed during proposal") unless Digest::SHA256.file(source_path).hexdigest == original_digest
        reject("CHECKER_CHANGED", "verifier changed during proposal") unless RubyVow::Core.checker_digest == checker_digest
        reject("PIN_CHANGED", "a pinned input changed during proposal") unless check_pins(pins) == pins_report

        { "status" => "PROPOSED_REPAIR", "approved" => false, "diff_accepted" => false,
          "proof_status" => "NOT_PROVED",
          "target" => target, "candidate_expression" => candidate,
          "source_sha256" => original_digest, "candidate_sha256" => Digest::SHA256.hexdigest(repaired),
          "diff" => unified_diff(source_path, source, repaired, method.fetch(:body_line)),
          "evidence" => { "baseline" => stringify(baseline), "rerun" => stringify(after),
            "synthesis" => synthesis, "pins" => pins_report, "checker_sha256" => checker_digest,
            "counterexamples" => counterexamples, "source_unchanged" => true } }
      rescue RepairRejected => error
        { "status" => error.code, "approved" => false, "diff_accepted" => false, "reason" => error.message }.merge(error.extra)
      rescue StandardError => error
        { "status" => "REPAIR_ERROR", "approved" => false, "diff_accepted" => false, "reason" => "#{error.class}: #{error.message}" }
      end

      private

      def check_pins(pins)
        reject("INVALID_INPUT", "pins must be a hash") unless pins.is_a?(Hash)
        pins.map do |role, pin|
          path = pin.is_a?(Hash) && (pin["path"] || pin[:path])
          expected = pin.is_a?(Hash) && (pin["sha256"] || pin[:sha256])
          reject("PIN_INVALID", "pin needs path and sha256") unless role.is_a?(String) && path.is_a?(String) && expected.is_a?(String)
          absolute = File.realpath(path)
          actual = Digest::SHA256.file(absolute).hexdigest
          reject("PIN_STALE", "pin digest mismatch", "role" => role, "expected_sha256" => expected, "actual_sha256" => actual) unless actual == expected.downcase
          { "role" => role, "path" => absolute, "sha256" => actual }
        end
      end

      def check_temp(original, source)
        Tempfile.create(["rubyvow-repair-", ".rbv"]) do |file|
          file.binmode
          file.write(source)
          file.flush
          Core.check(file.path, source_path: original)
        end
      end

      def actual_violations?(method, rows)
        params = Array(method[:params])
        names = params.map { |param| param[:name] }
        return false unless rows.all? do |input|
          input.keys.sort == names.sort && params.all? do |param|
            value = input[param[:name]]
            (param[:type] == "Integer" && value.is_a?(Integer)) ||
              (param[:type] == "Bool" && [true, false].include?(value))
          end
        end
        body = RubyVow::IR::Expression.new(method.fetch(:body))
        preconditions = Array(method[:clauses]).select { |clause| clause[:kind] == "requires" }.map do |clause|
          RubyVow::IR::Expression.new(clause.fetch(:text))
        end
        clauses = Array(method[:clauses]).select { |clause| clause[:kind] == "ensures" }.map do |clause|
          RubyVow::IR::Expression.new(clause.fetch(:text))
        end
        rows.all? do |input|
          next false unless preconditions.all? { |clause| clause.evaluate(input) == true }
          result = body.evaluate(input)
          env = input.merge("result" => result)
          clauses.any? { |clause| clause.evaluate(env) != true }
        end
      rescue RubyVow::IR::ParseError, KeyError, TypeError, ZeroDivisionError
        false
      end

      def unified_diff(path, original, repaired, line_number)
        relative = begin
          Pathname.new(path).relative_path_from(Pathname.new(Dir.pwd)).to_s.tr("\\", "/")
        rescue ArgumentError
          File.basename(path)
        end
        relative = File.basename(path) if relative == ".." || relative.start_with?("../")
        old_lines = original.lines.map { |line| line.sub(/\n\z/, "") }
        new_lines = repaired.lines.map { |line| line.sub(/\n\z/, "") }
        first = [line_number - 4, 0].max
        last = [line_number + 2, old_lines.length - 1].min
        old_count = last - first + 1
        new_count = last - first + 1
        hunk = []
        append_context = lambda do |index|
          hunk << " #{old_lines.fetch(index)}"
          hunk << "\\ No newline at end of file" if index == old_lines.length - 1 && !original.end_with?("\n")
        end
        (first...line_number - 1).each { |index| append_context.call(index) }
        hunk << "-#{old_lines.fetch(line_number - 1)}"
        hunk << "\\ No newline at end of file" if line_number - 1 == old_lines.length - 1 && !original.end_with?("\n")
        hunk << "+#{new_lines.fetch(line_number - 1)}"
        hunk << "\\ No newline at end of file" if line_number - 1 == new_lines.length - 1 && !repaired.end_with?("\n")
        (line_number...last + 1).each { |index| append_context.call(index) }
        "--- a/#{relative}\n+++ b/#{relative}\n@@ -#{first + 1},#{old_count} +#{first + 1},#{new_count} @@\n#{hunk.join("\n")}\n"
      end

      def verified?(report)
        %w[PROVED SMT_VALID].include?(report[:status] || report["status"])
      end

      def same_obligations?(before, after)
        left = Array(before[:obligations] || before["obligations"])
        right = Array(after[:obligations] || after["obligations"])
        !left.empty? && left.map { |o| o[:id] || o["id"] }.sort == right.map { |o| o[:id] || o["id"] }.sort &&
          right.all? { |o| %w[PROVED SMT_VALID].include?(o[:status] || o["status"]) }
      end

      def stringify(value)
        case value
        when Hash then value.to_h { |k, v| [k.to_s, stringify(v)] }
        when Array then value.map { |v| stringify(v) }
        when Symbol then value.to_s
        else value
        end
      end

      def reject(code, message, extra = {})
        raise RepairRejected.new(code, message, extra)
      end

      class RepairRejected < StandardError
        attr_reader :code, :extra
        def initialize(code, message, extra)
          @code, @extra = code, extra
          super(message)
        end
      end
    end
  end
end
