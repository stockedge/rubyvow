# frozen_string_literal: true

require "json"
require "optparse"
require "digest"
require "pathname"
require_relative "evidence_checker"
require_relative "spec_diff"
require_relative "analysis/source_effects"
require_relative "consumers"
require_relative "spec_packages"

module RubyVow
  module CLI
    EXIT = Consumers::EXIT_CODES
    COMMANDS = %w[init build check effects verify infer spec-diff equiv assumptions report lsp specs].freeze

    def self.run(argv)
      args = argv.dup
      command = args.shift
      return usage unless command
      return status_line("ERROR", "unknown command: #{command}", 2) unless COMMANDS.include?(command)
      return RubyVow::LSP.run if command == "lsp"

      opts = { format: "text", backend: nil, effect_manifest: nil, store: File.expand_path("../../.rubyvow/spec-packages", __dir__), approval_lock: File.expand_path("../../.rubyvow/approval.lock.json", __dir__) }
      parser = OptionParser.new do |o|
        o.on("--format FORMAT", %w[text json]) { |v| opts[:format] = v }
        o.on("--backend NAME") { |v| opts[:backend] = v }
        o.on("--manifest PATH") { |v| opts[:effect_manifest] = v }
        o.on("--store PATH") { |v| opts[:store] = v }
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
      if command == "specs"
        action = args.shift
        result = case action
                 when "install"
                   package_path = args.shift
                   package_path ? RubyVow::SpecPackages.install(package_path, store: opts[:store]) : { "schema" => 1, "status" => "ERROR", "errors" => [{ "code" => "PACKAGE_INPUT_MISSING", "message" => "specs install needs a package manifest path" }] }
                 when "list" then RubyVow::SpecPackages.list(store: opts[:store])
                 when "audit" then RubyVow::SpecPackages.audit(store: opts[:store])
                 else { "schema" => 1, "status" => "ERROR", "errors" => [{ "code" => "PACKAGE_ACTION_INVALID", "message" => "specs supports install, list, and audit" }] }
                 end
        code = result["status"] == "TESTED" ? 0 : (Array(result["reason_codes"]).include?("PACKAGE_INTEGRITY_FAILED") ? 4 : 2)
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
      if command == "effects"
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "EFFECT_MANIFEST_MISSING", message: "effects requires --manifest with target, declared_effects, and external_effects" }] }, 2, opts[:format]) unless opts[:effect_manifest] && File.file?(opts[:effect_manifest])
        begin
          manifest = JSON.parse(File.read(opts[:effect_manifest]), allow_duplicate_key: false)
          unless manifest.is_a?(Hash) && manifest["target"].is_a?(String) && manifest["declared_effects"].is_a?(Hash) && manifest["external_effects"].is_a?(Hash)
            return emit({ schema: 3, status: "ERROR", errors: [{ code: "EFFECT_MANIFEST_INVALID", message: "manifest fields are malformed" }] }, 2, opts[:format])
          end
          source = File.binread(path).force_encoding(Encoding::UTF_8)
          report = RubyVow::Analysis::SourceEffects.analyze(source, target: manifest["target"],
            declared_effects: manifest["declared_effects"], external_effects: manifest["external_effects"])
          report["command"] = "effects"
          code = report["status"] == "REFUTED" ? 1 : 3
          return emit(report, code, opts[:format])
        rescue JSON::ParserError => error
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "EFFECT_MANIFEST_INVALID", message: error.message }] }, 2, opts[:format])
        end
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
          persisted = RubyVow::Verification::Quarantine.record(reason_code: "SOLVER_REPLAY_CONFLICT",
            details: { "obligation_ids" => conflict_ids, "run_id" => result["run_id"] })
          result["status"] = "ERROR"
          result["quarantine"] = { "status" => persisted ? "QUARANTINED" : "QUARANTINE_PERSIST_FAILED",
            "persisted" => persisted, "reason_code" => "SOLVER_REPLAY_CONFLICT", "obligation_ids" => conflict_ids }
          result["errors"] = Array(result["errors"]) + [{ "code" => "SOLVER_REPLAY_CONFLICT", "message" => "Solver and independently replayed counterexample disagree; result quarantined" }]
          return emit(result, 4, opts[:format])
        end
        coverage = RubyVow::Consumers.verify_source_report(path, result)
        result = coverage.fetch("report")
        return emit(result, 4, opts[:format]) unless coverage.fetch("valid")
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
