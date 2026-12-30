# frozen_string_literal: true

require "json"
require "optparse"
require "digest"
require "pathname"
require_relative "evidence_checker"
require_relative "spec_diff"

module RubyVow
  module CLI
    EXIT = { "PROVED" => 0, "REFUTED" => 1, "ERROR" => 2, "UNKNOWN" => 3, "UNSUPPORTED" => 3, "STALE" => 3, "CONDITIONAL" => 3, "SMT_VALID" => 3 }.freeze
    COMMANDS = %w[init build check effects verify infer spec-diff equiv assumptions report].freeze

    def self.run(argv)
      args = argv.dup
      command = args.shift
      return usage unless command
      return status_line("ERROR", "unknown command: #{command}", 2) unless COMMANDS.include?(command)

      opts = { format: "text", backend: nil, approval_lock: File.expand_path("../../.rubyvow/approval.lock.json", __dir__) }
      parser = OptionParser.new do |o|
        o.on("--format FORMAT", %w[text json]) { |v| opts[:format] = v }
        o.on("--backend NAME") { |v| opts[:backend] = v }
        o.on("--approval-lock PATH") { |v| opts[:approval_lock] = v }
      end
      begin
        parser.parse!(args)
      rescue OptionParser::ParseError => e
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "CLI_ARGUMENT", message: e.message }] }, 2, opts[:format])
      end
      if command == "spec-diff"
        old_path, new_path = args.shift(2)
        unless old_path && new_path && File.file?(old_path) && File.file?(new_path)
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "SPEC_DIFF_INPUT", message: "spec-diff requires two existing source files" }] }, 2, opts[:format])
        end
        result = RubyVow::SpecDiff.compare(old_path, new_path, approval_path: opts[:approval_lock])
        code = case result[:status]
               when "UNCHANGED", "APPROVED_CHANGE" then 0
               when "UNAPPROVED_CHANGE", "UNSUPPORTED" then 3
               when "ERROR" then Array(result[:errors]).any? { |e| e[:code] == "APPROVAL_LOCK_CHANGED_DURING_CHECK" } ? 4 : 2
               else 4
               end
        return emit(result, code, opts[:format])
      end
      if %w[init build].include?(command)
        payload = { schema: 3, status: "UNSUPPORTED", command: command, message: "#{command} is not implemented in this build" }
        return emit(payload, 3, opts[:format])
      end
      path = args.shift
      unless path && File.file?(path)
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "INPUT_MISSING", message: "provide an existing Ruby source path" }] }, 2, opts[:format])
      end
      unless %w[check verify effects report assumptions infer spec-diff equiv].include?(command)
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "COMMAND_INVALID", message: command }] }, 2, opts[:format])
      end
      begin
        result = RubyVow::Core.check(path)
        result = result.to_h if result.respond_to?(:to_h)
        unless result.is_a?(Hash)
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "CORE_SHAPE", message: "core returned a non-object" }] }, 4, opts[:format])
        end
        result = stringify_keys(result)
        if result["status"] == "ERROR"
          codes = Array(result["errors"]).filter_map { |e| e.is_a?(Hash) ? e["code"] : nil }
          internal = codes.any? { |c| c.to_s.match?(/\A(?:INTERNAL|CHECKER_INTERNAL|EVIDENCE_INCONSISTENT)/) }
          return emit(result, internal ? 4 : 2, opts[:format])
        end
        conflicts = Array(result["obligations"]).select do |obligation|
          obligation.is_a?(Hash) && Array(obligation["reason_codes"]).include?("SOLVER_REPLAY_CONFLICT")
        end
        unless conflicts.empty?
          conflict_ids = conflicts.map { |obligation| obligation["id"] }
          result["status"] = "ERROR"
          result["quarantine"] = { "status" => "QUARANTINED", "reason_code" => "SOLVER_REPLAY_CONFLICT", "obligation_ids" => conflict_ids }
          result["errors"] = Array(result["errors"]) + [{ "code" => "SOLVER_REPLAY_CONFLICT", "message" => "Solver and independently replayed counterexample disagree; result quarantined" }]
          return emit(result, 4, opts[:format])
        end
        if result.key?("policy_digest") || result.key?("input_manifest")
          independent = RubyVow::EvidenceChecker.verify_isolated(path, result)
          result["independent_coverage"] = independent
          unless independent[:valid]
            result["status"] = "ERROR"
            result["errors"] = Array(result["errors"]) + [{ "code" => "INDEPENDENT_COVERAGE_REJECTED", "details" => independent[:errors] }]
            return emit(result, 4, opts[:format])
          end
        end
        # A checker result is only accepted when the exact contract and evidence fields exist.
        # This boundary intentionally refuses producer statuses without complete evidence.
        code = adjudicate(result)
        result["schema"] ||= 3
        result["command"] = command
        result["backend_requested"] = opts[:backend] if opts[:backend]
        emit(result, code, opts[:format])
      rescue StandardError => e
        emit({ schema: 3, status: "ERROR", errors: [{ code: "CORE_FAILURE", message: "#{e.class}: #{e.message}" }] }, 4, opts[:format])
      end
    end

    def self.adjudicate(result)
      obligations = result["obligations"]
      return 3 unless obligations.is_a?(Array) && !obligations.empty?
      return 4 unless obligations.all? { |o| o.is_a?(Hash) }
      return 4 if obligations.any? { |o| Array(o["reason_codes"]).include?("SOLVER_REPLAY_CONFLICT") }
      required = %w[id claim status scope backend assurance basis source_digest spec_digest]
      return 3 unless obligations.all? { |o| required.all? { |k| o.key?(k) && !o[k].nil? } }
      states = obligations.map { |o| o["status"].to_s }
      return 4 if states.any? { |s| !%w[PROVED REFUTED BOUNDED TESTED ASSUMED UNKNOWN UNSUPPORTED STALE CONDITIONAL SMT_VALID].include?(s) }
      return 1 if states.include?("REFUTED")
      return 3 unless states.all? { |s| s == "PROVED" }
      obligation_ids = obligations.map { |o| o["id"].to_s }
      expected_keys = result["expected_keys"]
      checked_keys = result["checked_keys"]
      return 3 unless obligation_ids.uniq.length == obligation_ids.length
      return 3 unless expected_keys.is_a?(Array) && expected_keys.map(&:to_s).sort == obligation_ids.sort
      return 3 unless checked_keys.is_a?(Array) && checked_keys.map(&:to_s).sort == obligation_ids.sort
      # PROVED requires independent kernel evidence and no unreviewed assumptions.
      return 3 unless obligations.all? { |o| o["assurance"] == "kernel_checked" && o["backend"] == "lean" && o["basis"] == "independent_checker" && o["assumptions"] == [] }
      return 3 unless result["independent_checker"] == true && result["complete"] == true
      0
    end

    def self.stringify_keys(value)
      case value
      when Hash then value.to_h { |k, v| [k.to_s, stringify_keys(v)] }
      when Array then value.map { |v| stringify_keys(v) }
      else value
      end
    end

    def self.emit(payload, code, format)
      if format == "json"
        $stdout.puts(JSON.generate(payload))
      else
        $stdout.puts("#{payload['status'] || payload[:status]}: #{payload['message'] || payload[:message] || payload['errors'] || payload[:errors] || ''}")
      end
      code
    end

    def self.status_line(status, message, code)
      warn("#{status}: #{message}")
      code
    end

    def self.usage
      warn("usage: rubyvow <#{COMMANDS.join('|')}> [path] [--format json] [--backend lean|smt]")
      2
    end
  end
end
