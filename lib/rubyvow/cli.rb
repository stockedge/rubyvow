# frozen_string_literal: true

require "json"
require "optparse"
require "digest"
require "pathname"
require "fileutils"
require "securerandom"
require "find"
require_relative "evidence_checker"
require_relative "spec_diff"
require_relative "analysis/source_effects"
require_relative "analysis/effect_inputs"
require_relative "analysis/yield_counts"
require_relative "analysis/linear_resources"
require_relative "analysis/types"
require_relative "consumers"
require_relative "spec_packages"
require_relative "analysis/property_cli"
require_relative "analysis/trace_properties"
require_relative "analysis/offline_synthesis"
require_relative "analysis/contract_synthesis"
require_relative "analysis/contract_repair"
require_relative "build"
require_relative "runtime/proof_binding"

module RubyVow
  module CLI
    EXIT = Consumers::EXIT_CODES
    class PublicationInvalidated < StandardError
      attr_reader :reason_codes

      def initialize(message, reason_codes: [])
        @reason_codes = Array(reason_codes).select { |code| code.is_a?(String) && code.match?(/\A[A-Z0-9_]{1,96}\z/) }.uniq
        super(message)
      end
    end
    COMMANDS = %w[init build check effects resources verify prove infer spec-diff equiv prove-equivalent assumptions report proof-report lsp specs pbt model-check counterexample synthesize repair].freeze

    def self.contract_synthesis_command(command, args, opts)
      repair = command == "verify"
      input_path = args.shift
      unless args.empty? || (repair && args.length == 1 && args.first == "--repair")
        return emit({ schema: 1, status: "ERROR", errors: [{ code: "CLI_ARGUMENT", message: "unexpected positional arguments" }] }, 2, opts[:format])
      end
      if !repair && opts[:contract_repair]
        return emit({ schema: 1, status: "ERROR", errors: [{ code: "CLI_ARGUMENT", message: "--repair is only valid with verify" }] }, 2, opts[:format])
      end
      if (!repair && (opts[:counterexamples] || opts[:pins])) || opts[:verified] || opts[:evidence] || opts[:output] ||
          opts[:backend] || opts[:manifest] || opts[:effect_manifest] || opts[:before] || opts[:seed] || opts[:runs]
        return emit({ schema: 1, status: "ERROR", errors: [{ code: "CLI_ARGUMENT", message: "unsupported option for contract synthesis or repair" }] }, 2, opts[:format])
      end
      unless input_path && File.file?(input_path) && input_path.downcase.end_with?(".rbv") && opts[:target] && !opts[:target].empty?
        message = repair ? "verify --repair requires an existing .rbv source and --target" : "synthesize requires an existing .rbv source and --target"
        return emit({ schema: 1, status: "ERROR", errors: [{ code: "CONTRACT_SYNTHESIS_INPUT", message: message }] }, 2, opts[:format])
      end
      if opts[:max_candidates] && opts[:max_candidates] <= 0
        return emit({ schema: 1, status: "ERROR", errors: [{ code: "MAX_CANDIDATES_INVALID", message: "--max-candidates must be positive" }] }, 2, opts[:format])
      end
      begin
        max_candidates = opts[:max_candidates] || 10_000
        if repair
          unless opts[:counterexamples] && File.file?(opts[:counterexamples])
            raise ArgumentError, "verify --repair requires --counterexamples FILE.json"
          end
          counterexamples = JSON.parse(File.read(opts[:counterexamples]), allow_duplicate_key: false)
          raise ArgumentError, "counterexamples must be an array" unless counterexamples.is_a?(Array)
          pins = {}
          if opts[:pins]
            raise ArgumentError, "--pins must name an existing JSON file" unless File.file?(opts[:pins])
            pins = JSON.parse(File.read(opts[:pins]), allow_duplicate_key: false)
            raise ArgumentError, "pins must be a JSON object" unless pins.is_a?(Hash)
          end
          result = RubyVow::Analysis::ContractRepair.new.propose(path: input_path, target: opts[:target],
            counterexamples: counterexamples, max_candidates: max_candidates, pins: pins)
        else
          source = File.read(input_path, encoding: "UTF-8")
          result = RubyVow::Analysis::ContractSynthesis.new.synthesize(source: source, target: opts[:target],
            max_candidates: max_candidates, counterexamples: [])
        end
        result = stringify_keys(result)
        result["command"] = repair ? "verify --repair" : "synthesize"
        status = result["status"]
        code = case status
               when "REFUTED" then 1
               when "ERROR", "INVALID", "INVALID_INPUT", "INVALID_SOURCE", "TARGET_NOT_FOUND", "TARGET_AMBIGUOUS", "ANCHOR_INVALID", "INVALID_CANDIDATE" then 2
               when "REPAIR_ERROR" then 4
               else 3
               end
        emit(result, code, opts[:format])
      rescue JSON::ParserError, KeyError, ArgumentError, SystemCallError, EncodingError => error
        emit({ schema: 1, status: "ERROR", errors: [{ code: "CONTRACT_SYNTHESIS_INVALID", message: error.message }] }, 2, opts[:format])
      rescue StandardError => error
        emit({ schema: 1, status: "ERROR", errors: [{ code: "CONTRACT_SYNTHESIS_FAILURE", message: "#{error.class}: #{error.message}" }] }, 4, opts[:format])
      end
    end

    def self.run(argv)
      requested_format = requested_format(argv)
      args = argv.dup
      command = args.shift
      unless command
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "CLI_COMMAND_MISSING", message: "provide a RubyVow command" }] }, 2, requested_format) if requested_format == "json"
        return usage
      end
      unless COMMANDS.include?(command)
        payload = { schema: 3, status: "ERROR", errors: [{ code: "CLI_COMMAND_INVALID", message: "unknown command: #{command}" }] }
        return emit(payload, 2, requested_format) if requested_format == "json"
        return status_line("ERROR", "unknown command: #{command}", 2)
      end
      return RubyVow::LSP.run if command == "lsp"
      command = "equiv" if command == "prove-equivalent"
      command = "verify" if command == "prove"

      opts = { format: requested_format || "text", backend: nil, effect_manifest: nil, seed: nil, runs: nil, property: nil,
               left_target: "call", right_target: "call",
               before: nil,
               target: nil, contract_repair: false, counterexamples: nil,
               observations: nil,
               max_candidates: nil, pins: nil,
               verified: false, evidence: nil, manifest: nil, output: nil,
               store: File.expand_path("../../.rubyvow/spec-packages", __dir__), approval_lock: File.expand_path("../../.rubyvow/approval.lock.json", __dir__) }
      parser = OptionParser.new do |o|
        o.on("--format FORMAT", %w[text json]) { |v| opts[:format] = v }
        o.on("--backend NAME") { |v| opts[:backend] = v }
        o.on("--manifest PATH") { |v| opts[:effect_manifest] = v }
        o.on("--store PATH") { |v| opts[:store] = v }
        o.on("--approval-lock PATH") { |v| opts[:approval_lock] = v }
        o.on("--seed INTEGER", Integer) { |v| opts[:seed] = v }
        o.on("--runs INTEGER", Integer) { |v| opts[:runs] = v }
        o.on("--property NAME") { |v| opts[:property] = v }
        o.on("--left-target NAME") { |v| opts[:left_target] = v }
        o.on("--right-target NAME") { |v| opts[:right_target] = v }
        o.on("--before PATH") { |v| opts[:before] = v }
        o.on("--verified") { opts[:verified] = true }
        o.on("--evidence PATH") { |v| opts[:evidence] = v }
        o.on("--manifest PATH") { |v| opts[:effect_manifest] = v; opts[:manifest] = v }
        o.on("--output PATH") { |v| opts[:output] = v }
        o.on("--target NAME") { |v| opts[:target] = v }
        o.on("--observations PATH") { |v| opts[:observations] = v }
        o.on("--repair") { opts[:contract_repair] = true }
        o.on("--counterexamples PATH") { |v| opts[:counterexamples] = v }
        o.on("--max-candidates INTEGER", Integer) { |v| opts[:max_candidates] = v }
        o.on("--pins PATH") { |v| opts[:pins] = v }
      end
      begin
        parser.parse!(args)
      rescue OptionParser::ParseError => e
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "CLI_ARGUMENT", message: e.message }] }, 2, opts[:format])
      end
      if opts[:backend]
        unless %w[lean smt].include?(opts[:backend])
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "VERIFY_BACKEND_INVALID", message: "--backend must be lean or smt" }] }, 2, opts[:format])
        end
        unless command == "verify"
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "VERIFY_BACKEND_COMMAND", message: "--backend is only supported by verify and prove" }] }, 2, opts[:format])
        end
      end
      if (command == "synthesize" && opts[:target]) || (command == "verify" && opts[:contract_repair])
        return contract_synthesis_command(command, args, opts)
      end
      if opts[:observations] && command != "infer"
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "CLI_ARGUMENT", message: "--observations is only valid with infer" }] }, 2, opts[:format])
      end
      if command == "infer" && (!opts[:observations] || !opts[:target])
        return emit({ schema: 3, status: "ERROR", command: "infer",
          errors: [{ code: "INFER_INPUT_REQUIRED", message: "infer requires --target and --observations JSON" }] }, 2, opts[:format])
      end
      if opts[:property] && !%w[model-check counterexample].include?(command)
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "PROPERTY_COMMAND", message: "--property is only supported by model-check and counterexample" }] }, 2, opts[:format])
      end
      if opts[:contract_repair] || opts[:counterexamples] || opts[:pins] ||
          ((opts[:max_candidates] || opts[:target]) && command != "infer")
        return emit({ schema: 1, status: "ERROR", errors: [{ code: "CLI_ARGUMENT", message: "contract synthesis options require synthesize --target or verify --repair --target" }] }, 2, opts[:format])
      end
      if command == "synthesize" && args.first.to_s.downcase.end_with?(".rbv")
        return emit({ schema: 1, status: "ERROR", errors: [{ code: "CONTRACT_SYNTHESIS_INPUT", message: "synthesize FILE.rbv requires --target" }] }, 2, opts[:format])
      end
      if command == "equiv"
        left_path, right_path = args.shift(2)
        unless left_path && right_path && File.file?(left_path) && File.file?(right_path)
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "EQUIVALENCE_INPUT", message: "prove-equivalent requires two existing Ruby source files" }] }, 2, opts[:format])
        end
        begin
          result = stringify_keys(RubyVow::Core.equivalent(left_path, right_path,
            target_a: opts[:left_target], target_b: opts[:right_target]))
          result["command"] = "prove-equivalent"
          code = case result["status"]
                 when "REFUTED" then 1
                 when "ERROR" then 2
                 else 3
                 end
          return emit(result, code, opts[:format])
        rescue StandardError => error
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "EQUIVALENCE_FAILURE", message: "#{error.class}: #{error.message}" }] }, 4, opts[:format])
        end
      end
      if %w[pbt model-check counterexample synthesize repair].include?(command)
        manifest_path = args.shift
        unless manifest_path && File.file?(manifest_path)
          return emit({ schema: 1, status: "ERROR", errors: [{ code: "INPUT_MISSING", message: "#{command} requires an existing JSON manifest or report" }] }, 2, opts[:format])
        end
        begin
          input = JSON.parse(File.read(manifest_path), allow_duplicate_key: false)
          result = case command
                   when "pbt"
                     seed = opts[:seed] || input["seed"]
                     raise ArgumentError, "pbt requires --seed or a manifest seed" unless seed.is_a?(Integer)
                     RubyVow::Analysis::PropertyCLI.pbt(input, seed: seed, runs: opts[:runs])
                   when "model-check"
                     if opts[:property]
                       unless %w[safety progress conformance linearizability].include?(opts[:property])
                         raise ArgumentError, "--property must be safety, progress, conformance, or linearizability"
                       end
                       raise ArgumentError, "property manifest must be a JSON object" unless input.is_a?(Hash)
                       if input.key?("property") && input["property"] != opts[:property]
                         raise ArgumentError, "--property does not match the manifest property"
                       end
                       shape_ok = case opts[:property]
                                  when "safety" then input["states"].is_a?(Array) && input["forbidden_states"].is_a?(Array)
                                  when "progress" then input["events"].is_a?(Array) && input["max_steps"].is_a?(Integer) && input["max_steps"].positive?
                                  when "conformance" then input["model_trace"].is_a?(Array) && input["observed_trace"].is_a?(Array)
                                  when "linearizability" then input["history"].is_a?(Array)
                                  end
                       raise ArgumentError, "manifest does not contain the required #{opts[:property]} property inputs" unless shape_ok
                       RubyVow::Analysis::TraceProperties.analyze(input.merge("property" => opts[:property]))
                     else
                       RubyVow::Analysis::PropertyCLI.model_check(input)
                     end
                   when "counterexample"
                     if opts[:property]
                       unless %w[safety progress conformance linearizability].include?(opts[:property])
                         raise ArgumentError, "--property must be safety, progress, conformance, or linearizability"
                       end
                       unless input.is_a?(Hash) && input["input"].is_a?(Hash) && input["report"].is_a?(Hash)
                         raise ArgumentError, "property counterexample replay requires {\"input\": ..., \"report\": ...}"
                       end
                       replay_input = input.fetch("input")
                       raise ArgumentError, "counterexample input must be a JSON object" unless replay_input.is_a?(Hash)
                       if replay_input.key?("property") && replay_input["property"] != opts[:property]
                         raise ArgumentError, "counterexample --property does not match the saved input"
                       end
                       replay_input = replay_input.merge("property" => opts[:property])
                       raise ArgumentError, "saved property report must contain a concrete REFUTED counterexample" unless input.fetch("report")["status"] == "REFUTED"
                       replayed = RubyVow::Analysis::TraceProperties.replay(replay_input, input.fetch("report"))
                       raise ArgumentError, "property counterexample replay did not reproduce" if replayed["status"] == "REJECTED"
                       if replay_input["property"] == "linearizability" && replayed["status"] == "REPLAYED" &&
                           replayed["reproduced_status"] == "REFUTED"
                         replayed["shrink"] = RubyVow::Analysis::TraceProperties.shrink_counterexample(
                           replay_input, original_report: input.fetch("report"))
                       end
                       replayed
                     else
                       RubyVow::Analysis::PropertyCLI.replay(input)
                     end
                   when "synthesize"
                     examples = input.fetch("examples")
                     unless examples.is_a?(Array)
                       raise ArgumentError, "synthesize examples must be an array"
                     end
                     RubyVow::Analysis::OfflineSynthesis.new.synthesize(
                       examples: examples.map do |example|
                         raise ArgumentError, "each synthesis example needs input and expected" unless example.is_a?(Hash) && example.key?("input") && example.key?("expected")
                         { input: example.fetch("input"), expected: example.fetch("expected") }
                       end,
                       max_candidates: input.fetch("max_candidates", 10_000)
                     ).transform_keys(&:to_s)
                   when "repair"
                     examples = input.fetch("examples")
                     raise ArgumentError, "repair examples must be an array" unless examples.is_a?(Array)
                     normalized = examples.map do |example|
                       raise ArgumentError, "each repair example needs input and expected" unless
                         example.is_a?(Hash) && example["input"].is_a?(Hash) && example.key?("expected")
                       { input: example.fetch("input"), expected: example.fetch("expected") }
                     end
                     RubyVow::Analysis::OfflineSynthesis.new.propose_boolean_repair(
                       source: input.fetch("source"), old_expression: input.fetch("old_expression"),
                       examples: normalized, max_candidates: input.fetch("max_candidates", 20_000)
                     ).transform_keys(&:to_s)
                   end
          result = stringify_keys(result)
          code = case result["status"]
                 when "REFUTED" then 1
                 when "REPLAYED" then result["reproduced_status"] == "REFUTED" ? 1 : 0
                 when "TESTED", "UNIQUE_CANDIDATE" then 0
                 when "REJECTED" then 4
                 when "BOUNDED", "AMBIGUOUS", "NO_CANDIDATE", "SEARCH_LIMIT", "UNKNOWN", "PROPOSED_REPAIR" then 3
                 else 4
                 end
          return emit(result, code, opts[:format])
        rescue JSON::ParserError, KeyError, ArgumentError => error
          return emit({ schema: 1, status: "ERROR", errors: [{ code: "MANIFEST_INVALID", message: error.message }] }, 2, opts[:format])
        end
      end
      if command == "build"
        return opts[:verified] ? build_verified(opts) : build_plain(args, opts)
      end
      if command == "resources"
        path = args.shift
        unless path && File.file?(path) && opts[:manifest] && File.file?(opts[:manifest])
          return emit({ schema: 1, status: "ERROR", errors: [{ code: "LINEAR_SOURCE_INPUT", message: "resources requires a .rbv source and --manifest JSON allowlist" }] }, 2, opts[:format])
        end
        begin
          manifest = JSON.parse(File.read(opts[:manifest]), allow_duplicate_key: false)
          raise ArgumentError, "resource manifest must be a JSON object" unless manifest.is_a?(Hash)
          allowed = manifest.fetch("allowed_operations")
          unless allowed.is_a?(Array) && allowed.all? { |item| item.is_a?(String) }
            raise ArgumentError, "allowed_operations must be an array of operation names"
          end
          result = stringify_keys(Analysis::LinearResources.analyze_file(path, allowed_operations: allowed))
          result["command"] = "resources"
          code = { "TESTED" => 0, "REFUTED" => 1, "UNKNOWN" => 3 }.fetch(result["status"], 4)
          return emit(result, code, opts[:format])
        rescue JSON::ParserError, KeyError, ArgumentError => error
          return emit({ schema: 1, status: "ERROR", errors: [{ code: "LINEAR_MANIFEST_INVALID", message: error.message }] }, 2, opts[:format])
        end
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
      if command == "init"
        begin
          require_relative "initializer"
          raise ArgumentError, "init accepts at most one destination directory" if args.length > 1
          path = RubyVow::Initializer.create(args.first || ".")
          return emit({ schema: 3, status: "CREATED", command: "init", files: [File.basename(path)] }, 0, opts[:format])
        rescue ArgumentError, SystemCallError => error
          return emit({ schema: 3, status: "ERROR", command: "init", errors: [{ code: "INIT_DESTINATION_INVALID", message: error.message }] }, 2, opts[:format])
        end
      end
      path = args.shift
      unless path && File.file?(path)
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "INPUT_MISSING", message: "provide an existing Ruby source path" }] }, 2, opts[:format])
      end
      if opts[:before] && (command != "report" || !File.file?(opts[:before]))
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "REPORT_BEFORE_INPUT", message: "--before is only valid for report and must name an existing source file" }] }, 2, opts[:format])
      end
      unless %w[check verify effects report proof-report assumptions infer spec-diff equiv].include?(command)
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "COMMAND_INVALID", message: command }] }, 2, opts[:format])
      end
      if command == "infer"
        result, code = infer_from_observations(path, opts)
        return emit(result, code, opts[:format])
      end
      if command == "proof-report"
        proof_report = stringify_keys(RubyVow::Verification::FullKProof.release_report(path))
        proof_report["command"] = "proof-report"
        code = proof_report["status"] == "PROVED" && proof_report["promotion_eligible"] == false ? 0 : 3
        return emit(proof_report, code, opts[:format])
      end
      if command == "effects"
        begin
          if opts[:effect_manifest] && !File.file?(opts[:effect_manifest])
            return emit({ schema: 3, status: "ERROR", errors: [{ code: "EFFECT_MANIFEST_MISSING", message: "effects manifest does not exist" }] }, 2, opts[:format])
          end
          source_bytes = File.binread(path)
          input = RubyVow::Analysis::EffectInputs.resolve(path, source_bytes, manifest_path: opts[:effect_manifest])
          report = RubyVow::Analysis::SourceEffects.analyze(input.fetch(:source), target: input.fetch(:target),
            declared_effects: input.fetch(:declared_effects), external_effects: input.fetch(:external_effects),
            typed_method: input.fetch(:typed_method), analyzed_definition_line: input.fetch(:analyzed_definition_line),
            rubyvow_unchecked_source: input.fetch(:rubyvow_unchecked_source))
          if input[:yield_bound]
            yield_report = RubyVow::Analysis::YieldCounts.analyze(input.fetch(:source), target: input.fetch(:target),
              bound: input.fetch(:yield_bound), contract: input.fetch(:yield_contract))
            report["yield_counts"] = stringify_keys(yield_report)
            report["status"] = "REFUTED" if report["yield_counts"]["status"] == "REFUTED"
            # Yield counts do not establish the effects performed by the caller's block.
            # Keep the aggregate open even when this count sub-check succeeds.
            report["status"] = "UNKNOWN" unless report["status"] == "REFUTED"
          end
          report["input_digest"] = Digest::SHA256.hexdigest(source_bytes)
          report["analyzed_source_digest"] = Digest::SHA256.hexdigest(input.fetch(:source))
          report["binding_digests"] = input.fetch(:binding_digests)
          report["command"] = "effects"
          code = report["status"] == "REFUTED" ? 1 : 3
          return emit(report, code, opts[:format])
        rescue JSON::ParserError, ArgumentError, SystemCallError, EncodingError => error
          code = opts[:effect_manifest] ? "EFFECT_MANIFEST_INVALID" : "EFFECT_SOURCE_INVALID"
          return emit({ schema: 3, status: "ERROR", errors: [{ code: code, message: error.message }] }, 2, opts[:format])
        end
      end
      # `check` is the syntax, dialect, static type/effect, override, and
      # erasure-validation command. It intentionally does not invoke SMT/Lean
      # or attach proof status. Use `verify` when solver-backed obligations
      # are wanted.
      return static_check(path, opts) if command == "check"
      begin
        result = RubyVow::Core.check(path, backend: opts[:backend])
        result = result.to_h if result.respond_to?(:to_h)
        unless result.is_a?(Hash)
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "CORE_SHAPE", message: "core returned a non-object" }] }, 4, opts[:format])
        end
        result = stringify_keys(result)
        result["command"] = command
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
          recovery_plan = RubyVow::Verification::Quarantine.plan_recovery(
            obligations: Array(result["obligations"]), roots: conflict_ids,
            checker_digest: result["checker_digest"], impact_known: false)
          persisted = RubyVow::Verification::Quarantine.record(reason_code: "SOLVER_REPLAY_CONFLICT",
            details: { "obligation_ids" => conflict_ids, "run_id" => result["run_id"] })
          result["status"] = "ERROR"
          result["quarantine"] = { "status" => persisted ? "QUARANTINED" : "QUARANTINE_PERSIST_FAILED",
            "persisted" => persisted, "reason_code" => "SOLVER_REPLAY_CONFLICT", "obligation_ids" => conflict_ids,
            "recovery_invalidation" => recovery_plan }
          result["errors"] = Array(result["errors"]) + [{ "code" => "SOLVER_REPLAY_CONFLICT", "message" => "Solver and independently replayed counterexample disagree; result quarantined" }]
          return emit(result, 4, opts[:format])
        end
        coverage = RubyVow::Consumers.verify_source_report(path, result)
        result = coverage.fetch("report")
        result["command"] = command
        result["backend_requested"] = opts[:backend] if opts[:backend]
        if command == "report"
          result["contract_report"] = contract_report(result, before_path: opts[:before],
            current_path: path, approval_lock: opts[:approval_lock], coverage_valid: coverage.fetch("valid"))
        end
        unless coverage.fetch("valid")
          # Missing, stale, or rejected evidence is an unknown result. Reserve
          # exit 4 for a failure of the independent checker itself; malformed
          # producer evidence must never be promoted to an internal error just
          # because it cannot satisfy the schema-3 gate.
          codes = Array(coverage["errors"])
          internal_failure = codes.include?("INDEPENDENT_CHECK_FAILED")
          malformed_identity = codes.any? { |code| code.to_s.match?(/\ASCHEMA3_.*(?:MISSING|INVALID)\z/) }
          integrity_failure = codes.any? do |code|
            code.to_s.match?(/\A(?:GENERIC_|PROOF_(?:KERNEL_REPLAY_FAILED|ADMISSIBILITY_WITNESS_INVALID|REFERENCE_MISMATCH|ARTIFACT_TAMPERED|MODEL_MISMATCH)|COUNTEREXAMPLE_REPLAY_FAILED|CLAIM_MISMATCH|OBLIGATION_(?:DUPLICATE|SOURCE|SCOPE|DEPENDENCY|BASIS|AXIOMS)|SCHEMA3_(?:PROOF_REFS_MISMATCH|EXPECTED_KEYS_MISMATCH|CHECKED_KEYS_MISMATCH|OBLIGATION_IDS_INVALID|GOAL_DIGEST_MISMATCH|COMPLETENESS_INVALID))/)
          end
          integrity_failure = false if malformed_identity && !codes.any? { |code| code.to_s.start_with?("PROOF_KERNEL_REPLAY_FAILED", "COUNTEREXAMPLE_REPLAY_FAILED", "PROOF_ARTIFACT_TAMPERED") }
          return emit(result, internal_failure || integrity_failure ? 4 : 3, opts[:format])
        end
        if opts[:backend] == "lean" && result["status"] == "PROVED" &&
            Array(result["obligations"]).all? { |obligation| obligation["status"] == "PROVED" }
          result["independent_checker"] = true
          result["complete"] = true
          result["obligations"].each { |obligation| obligation["basis"] = "independent_checker" }
        end
        # A checker result is only accepted when the exact contract and evidence fields exist.
        # This boundary intentionally refuses producer statuses without complete evidence.
        code = adjudicate(result)
        result["schema"] ||= 3
        emit(result, code, opts[:format])
      rescue StandardError => e
        emit({ schema: 3, status: "ERROR", errors: [{ code: "CORE_FAILURE", message: "#{e.class}: #{e.message}" }] }, 4, opts[:format])
      end
    end

    # Infer a bounded, unapproved contract proposal from caller supplied
    # observations. This path is intentionally offline: it parses the source
    # and observation JSON but never loads or executes the application.
    def self.infer_from_observations(path, opts)
      source_bytes = File.binread(path)
      source = source_bytes.dup.force_encoding(Encoding::UTF_8)
      raise EncodingError, "source is not valid UTF-8" unless source.valid_encoding?
      observation_path = opts.fetch(:observations)
      raise ArgumentError, "observations file does not exist" unless File.file?(observation_path)
      input = JSON.parse(File.read(observation_path, encoding: "UTF-8"), allow_duplicate_key: false)
      raise ArgumentError, "observations must be a JSON object" unless input.is_a?(Hash)
      rows = input["examples"] || input["observations"]
      raise ArgumentError, "observations must contain an examples array" unless rows.is_a?(Array)
      raise ArgumentError, "at least one observation is required" if rows.empty?
      # Observation outcomes are deliberately not coerced. In particular an
      # exception is not treated as false, since that would invent evidence.
      normalized = rows.map.with_index do |row, index|
        raise ArgumentError, "observation #{index} must be an object" unless row.is_a?(Hash)
        raise ArgumentError, "observation #{index} must contain input" unless row.key?("input")
        raise ArgumentError, "observation #{index} input must be an object" unless row["input"].is_a?(Hash)
        if row.key?("exception") || row.key?("error") || (row.key?("outcome") && row["outcome"] != "returned")
          return [{ schema: 1, status: "OBSERVATION_FAILURE", command: "infer", target: opts[:target],
            approved: false, reason_codes: ["NONRETURN_OBSERVATION"],
            failed_observation: { index: index, kind: row.key?("exception") || row.key?("error") ? "exception" : row["outcome"] } }, 1]
        end
        raise ArgumentError, "observation #{index} must contain expected for returned outcomes" unless row.key?("expected")
        { input: row.fetch("input"), expected: row.fetch("expected") }
      end
      methods, parse_errors = infer_method_inventory(source)
      unless parse_errors.empty?
        raise ArgumentError, "source has Prism parse errors: #{parse_errors.map { |error| error.message }.join('; ')}"
      end
      target = opts.fetch(:target).to_s
      matches = methods.select { |method| method.fetch(:target) == target }
      raise ArgumentError, "target #{target} was not found in source" if matches.empty?
      raise ArgumentError, "target #{target} has duplicate definitions" if matches.length > 1
      parameter_names = matches.first.fetch(:parameters)
      raise ArgumentError, "target has an unsupported parameter shape for observations" unless parameter_names
      unless normalized.all? { |example| example.fetch(:input).keys.all? { |name| name.is_a?(String) } && example.fetch(:input).keys.sort == parameter_names.sort }
        raise ArgumentError, "every observation input must contain exactly the target's parameters: #{parameter_names.join(', ')}"
      end
      allowed_value = ->(value) { value.is_a?(Integer) || value == true || value == false }
      unless normalized.all? { |example| example.fetch(:input).values.all?(&allowed_value) && allowed_value.call(example.fetch(:expected)) }
        raise ArgumentError, "observation values must be Integer or Bool"
      end
      value_kind = ->(value) { value.is_a?(Integer) ? :integer : :boolean }
      unless parameter_names.all? do |name|
        normalized.map { |example| value_kind.call(example.fetch(:input).fetch(name)) }.uniq.length == 1
      end && normalized.map { |example| value_kind.call(example.fetch(:expected)) }.uniq.length == 1
        raise ArgumentError, "observation parameter and result types must be consistent"
      end
      max_candidates = opts[:max_candidates] || 10_000
      raise ArgumentError, "--max-candidates must be positive" unless max_candidates.positive?
      synthesis = RubyVow::Analysis::OfflineSynthesis.new.synthesize(examples: normalized, max_candidates: max_candidates)
      result = stringify_keys(synthesis)
      result["schema"] = 1
      result["command"] = "infer"
      result["target"] = opts[:target]
      result["approved"] = false
      result["normative_approved"] = false
      result["source_digest"] = Digest::SHA256.hexdigest(source_bytes)
      result["observations_digest"] = Digest::SHA256.file(observation_path).hexdigest
      result["evidence_kind"] = "finite_observations"
      result["candidate_scope"] = "fixed_expression_grammar"
      result["suggested_contracts"] = Array(result["candidates"]).map do |expression|
        { "mode" => "suggested", "ensures" => "result == (#{expression})", "approved" => false }
      end
      code = case result["status"]
             when "UNIQUE_CANDIDATE", "AMBIGUOUS" then 0
             when "CONTRADICTORY_SPEC", "NO_CANDIDATE" then 1
             when "UNKNOWN", "SEARCH_LIMIT" then 3
             else 4
             end
      [result, code]
    rescue JSON::ParserError, KeyError, ArgumentError, SystemCallError, EncodingError => error
      [{ schema: 1, status: "ERROR", command: "infer",
        errors: [{ code: "INFER_INPUT_INVALID", message: error.message }] }, 2]
    rescue StandardError => error
      [{ schema: 1, status: "ERROR", command: "infer",
        errors: [{ code: "INFER_FAILURE", message: "#{error.class}: #{error.message}" }] }, 4]
    end

    # Independent, read-only Prism inventory for ordinary Ruby files. Only
    # lexical class/module ownership and explicit singleton receivers are
    # resolved; dynamic definitions are not guessed.
    def self.infer_method_inventory(source)
      parsed = Prism.parse(source)
      errors = Array(parsed.errors)
      methods = []
      constant_name = lambda do |node|
        case node
        when Prism::ConstantReadNode then node.name.to_s
        when Prism::ConstantPathNode
          parent = node.parent ? constant_name.call(node.parent) : ""
          [parent, node.name].compact.reject(&:empty?).join("::")
        else nil
        end
      end
      visit = lambda do |node, namespace|
        case node
        when Prism::ClassNode, Prism::ModuleNode
          name = constant_name.call(node.constant_path)
          current = name ? [namespace, name].compact.reject(&:empty?).join("::") : namespace
          Array(node.body&.body).each { |child| visit.call(child, current) }
        when Prism::DefNode
          receiver = node.receiver
          singleton = receiver.is_a?(Prism::SelfNode)
          explicit_owner = receiver && !singleton ? constant_name.call(receiver) : nil
          owner = explicit_owner || namespace
          if owner && !owner.empty?
            methods << { target: "#{owner}#{singleton || explicit_owner ? '.' : '#'}#{node.name}",
              parameters: infer_parameter_names(node.parameters) }
          end
        else
          Array(node.child_nodes).each { |child| visit.call(child, namespace) }
        end
      end
      visit.call(parsed.value, nil)
      [methods, errors]
    end

    def self.infer_parameter_names(parameters)
      return [] unless parameters
      return nil unless parameters.optionals.empty? && parameters.rest.nil? && parameters.posts.empty? &&
        parameters.keyword_rest.nil? && parameters.block.nil? &&
        parameters.keywords.all? { |parameter| parameter.class.name.end_with?("RequiredKeywordParameterNode") }
      supported = parameters.requireds + parameters.keywords
      supported.map do |parameter|
        parameter.respond_to?(:name) ? parameter.name.to_s : nil
      end.compact
    end

    def self.adjudicate(result)
      errors = Array(result["errors"])
      error_codes = errors.filter_map { |item| item["code"] if item.is_a?(Hash) }
      if error_codes.any? { |code| code.to_s.match?(/\A(?:INTERNAL|CHECKER_INTERNAL|CORE_FAILURE|EVIDENCE_INCONSISTENT|SOLVER_REPLAY_CONFLICT|.*(?:TAMPERED|PROTOCOL_VIOLATION))/) }
        return integrity_error(result)
      end
      obligations = result["obligations"]
      return integrity_error(result) unless obligations.nil? || obligations.is_a?(Array)
      return integrity_error(result) if obligations && !obligations.all? { |o| o.is_a?(Hash) }
      return integrity_error(result) if obligations&.any? { |o| Array(o["reason_codes"]).include?("SOLVER_REPLAY_CONFLICT") }
      states = obligations ? obligations.map { |o| o["status"].to_s } : []
      return integrity_error(result) if states.any? { |s| !%w[PROVED REFUTED BOUNDED TESTED ASSUMED UNKNOWN UNSUPPORTED STALE CONDITIONAL SMT_VALID].include?(s) }
      refuted = obligations ? obligations.select { |o| o["status"] == "REFUTED" } : []
      unless refuted.empty?
        concrete = refuted.all? do |obligation|
          obligation["assurance"] == "independently_replayed_counterexample" && obligation["counterexample"].is_a?(Hash)
        end
        return integrity_error(result) unless concrete
      end
      nonfatal_unknown_errors = errors.reject do |item|
        next false unless item.is_a?(Hash) &&
          %w[GENERIC_SERVICE_LAW_REPLAY_FAILED GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH].include?(item["code"])
        obligations.is_a?(Array) && obligations.any? do |obligation|
          obligation.is_a?(Hash) && obligation["status"] == "UNKNOWN" &&
            Array(obligation["reason_codes"]).include?(item["code"])
        end
      end
      if result["status"] == "ERROR" || !nonfatal_unknown_errors.empty?
        result["status"] = "ERROR"
        return 2
      end
      return 3 unless obligations && !obligations.empty?
      unless refuted.empty?
        return result["replay_result"] == "REFUTED" ? 1 : 3
      end
      return 3 if obligations.empty?
      required = %w[id claim status scope backend assurance basis source_digest spec_digest]
      return 3 unless obligations.all? { |o| required.all? { |k| o.key?(k) && !o[k].nil? } }
      return 3 unless states.all? { |s| s == "PROVED" }
      return 3 unless result["replay_result"] == "PROVED"
      obligation_ids = obligations.map { |o| o["id"].to_s }
      expected_keys = result["expected_keys"]
      checked_keys = result["checked_keys"]
      return integrity_error(result) unless obligation_ids.uniq.length == obligation_ids.length
      return 3 unless expected_keys.is_a?(Array) && expected_keys.map(&:to_s).sort == obligation_ids.sort
      return 3 unless checked_keys.is_a?(Array) && checked_keys.map(&:to_s).sort == obligation_ids.sort
      # PROVED requires independent kernel evidence and no unreviewed assumptions.
      return 3 unless obligations.all? { |o| o["assurance"] == "kernel_checked" && o["backend"] == "lean" && o["basis"] == "independent_checker" && o["assumptions"] == [] }
      return 3 unless result["independent_checker"] == true && result["complete"] == true
      coverage = result["independent_coverage"]
      return 3 unless coverage.is_a?(Hash) && coverage["valid"] == true && coverage["decision"] == "PROVED"
      report_targets = result["target"]
      return 3 unless report_targets.is_a?(Array) && !report_targets.empty? &&
        report_targets.all? { |item| item.is_a?(String) && !item.empty? } && report_targets.uniq.length == report_targets.length
      coverage_rows = coverage["expected_obligations"]
      return 3 unless coverage_rows.is_a?(Array) && !coverage_rows.empty? &&
        coverage_rows.all? do |item|
          item.is_a?(Hash) && item["id"].is_a?(String) && !item["id"].empty? &&
            item["target"].is_a?(String) && !item["target"].empty? && item["claim"].is_a?(String) && !item["claim"].empty? &&
            item["scope"].is_a?(String) && !item["scope"].empty? && item["requested_scope"].is_a?(String) && !item["requested_scope"].empty?
        end
      coverage_ids = coverage_rows.map { |item| item.fetch("id") }
      return 3 unless coverage_ids.uniq.length == coverage_ids.length && coverage_ids.sort == obligation_ids.sort
      coverage_by_id = coverage_rows.to_h { |item| [item.fetch("id"), item] }
      return 3 unless obligations.all? do |obligation|
        expected = coverage_by_id.fetch(obligation.fetch("id"))
        expected_claim = if expected["aggregate_fallback"] || expected.fetch("id").include?(":ensures_on:") ||
                            expected.fetch("id").end_with?(":no_raise") || expected.fetch("id").include?(":call_precondition@")
                           expected.fetch("claim")
                         else
                           "requires -> #{expected.fetch('claim')}"
                         end
        obligation["claim"] == expected_claim && obligation["scope"] == expected.fetch("scope") &&
          obligation["requested_scope"] == expected.fetch("requested_scope") &&
          coverage_target_binding?(expected.fetch("id"), expected.fetch("target")) &&
          report_targets.include?(expected.fetch("target"))
      end
      coverage_checked = coverage["checked_keys"]
      return 3 unless coverage_checked.is_a?(Array) && !coverage_checked.empty? &&
        coverage_checked.all? { |item| item.is_a?(String) && !item.empty? } &&
        coverage_checked.uniq.length == coverage_checked.length && coverage_checked.sort == obligation_ids.sort
      coverage_targets = coverage["expected_targets"]
      return 3 unless coverage_targets.is_a?(Array) && !coverage_targets.empty? &&
        coverage_targets.all? { |item| item.is_a?(String) && !item.empty? } && coverage_targets.uniq.length == coverage_targets.length &&
        coverage_targets.sort == report_targets.sort
      0
    end

    def self.coverage_target_binding?(obligation_id, target)
      return true if obligation_id.start_with?("#{target}:")
      return false unless obligation_id.start_with?("#{target}[")

      bracket_end = obligation_id.rindex("]:")
      !!(bracket_end && bracket_end > target.length + 1)
    end

    def self.integrity_error(result)
      result["status"] = "ERROR"
      4
    end

    def self.requested_format(argv)
      values = Array(argv).map(&:to_s)
      inline = values.find { |value| value.start_with?("--format=") }
      return inline.split("=", 2).last if inline && %w[text json].include?(inline.split("=", 2).last)
      index = values.index("--format")
      return values[index + 1] if index && %w[text json].include?(values[index + 1])
      "text"
    end

    def self.static_check(path, opts)
      source = File.binread(path)
      implementation_path = File.extname(path) == ".rbvs" ? path.sub(/\.rbvs\z/, ".rb") : nil
      parsed = RubyVow::Frontend::Source.new(path, source, source_path: implementation_path).parse
      errors = Array(parsed.errors).map do |item|
        { code: item[:code], message: item[:message], file: File.expand_path(path),
          line: item[:line], column: item[:column] }
      end
      methods = Array(parsed.methods)
      no_target = !methods.any? { |method| %w[verified total].include?(method[:mode]) }
      unresolved_static = []
      unless errors.any?
        override_source = parsed.implementation_source || source
        RubyVow::Analysis::OverrideChecker.check(override_source, methods).each do |item|
          errors << { code: item[:code], message: item[:message], file: item[:file] || File.expand_path(path),
            line: item[:line], column: item[:column] }
        end
        methods.each do |method|
          next unless %w[verified total].include?(method[:mode])
          inferred = static_expression_type(method)
          expected = method[:return_type]
          if inferred[:status] == :invalid
            errors << { code: "TYPE_MISMATCH", message: inferred[:message],
              file: File.expand_path(path), line: method[:header_line], column: 0 }
          elsif inferred[:status] == :unknown
            unresolved_static << { target: method[:target], code: "STATIC_BODY_UNSUPPORTED", message: inferred[:message] }
          elsif !%w[Integer Bool Integer? Bool? nil].include?(expected)
            unresolved_static << { target: method[:target], code: "STATIC_RETURN_TYPE_UNSUPPORTED",
              message: "return type #{method[:return_type]} is outside the static expression checker" }
          elsif !RubyVow::Analysis::Types.compatible?(inferred[:type], expected, method[:types] || {})
            errors << { code: "TYPE_MISMATCH", message: "body type #{inferred[:type]} does not match declared return type #{method[:return_type]}",
              file: File.expand_path(path), line: method[:header_line], column: 0 }
          end
        end
      end
      unless errors.any?
        emitted = if File.extname(path) == ".rbvs"
                    parsed.implementation_source
                  elsif File.extname(path) == ".rbv"
                    RubyVow::Build.erase(path, source, File.basename(path).sub(/\.rbv\z/, ".rb")).first
                  else
                    source
                  end
        syntax = Prism.parse(emitted)
        syntax.errors.each do |item|
          errors << { code: "RUBY_SYNTAX", message: item.message, file: File.expand_path(path),
            line: item.location.start_line, column: item.location.start_column }
        end
      end
      if errors.any?
        report = { schema: 3, command: "check", status: "ERROR", complete: false,
          proof_status: "NOT_RUN", proof_scope: "not_requested", target: methods.filter_map do |method|
            method[:target] if %w[verified total].include?(method[:mode])
          end, reason_codes: errors.map { |item| item[:code] }.uniq, errors: errors }
        return emit(report, 2, opts[:format])
      end
      if no_target
        return emit({ schema: 3, command: "check", status: "UNKNOWN", complete: false,
          proof_status: "NOT_RUN", proof_scope: "not_requested", target: [],
          reason_codes: ["NO_VERIFIED_TARGET"], errors: [] }, 3, opts[:format])
      end
      unless unresolved_static.empty?
        return emit({ schema: 3, command: "check", status: "UNKNOWN", complete: false,
          proof_status: "NOT_RUN", proof_scope: "not_requested",
          target: methods.filter_map { |method| method[:target] if %w[verified total].include?(method[:mode]) },
          static_checks_completed: static_checks_for(path, body_types: false),
          unresolved_checks: unresolved_static,
          reason_codes: unresolved_static.map { |item| item[:code] }.uniq, errors: [] }, 3, opts[:format])
      end
      emit({ schema: 3, command: "check", status: "CHECKED", complete: false,
        proof_status: "NOT_RUN", proof_scope: "not_requested",
        target: methods.filter_map { |method| method[:target] if %w[verified total].include?(method[:mode]) },
        static_checks: static_checks_for(path, body_types: true),
        obligations: [], errors: [], reason_codes: [] }, 0, opts[:format])
    rescue ArgumentError, EncodingError, SystemCallError => error
      emit({ schema: 3, command: "check", status: "ERROR", proof_status: "NOT_RUN",
        reason_codes: ["STATIC_CHECK_INPUT_INVALID"], errors: [{ code: "STATIC_CHECK_INPUT_INVALID", message: error.message }] }, 2, opts[:format])
    end

    def self.static_expression_type(method)
      return { status: :unknown, message: "parameter types are outside the static expression checker" } unless
        Array(method[:params]).all? { |parameter| %w[Integer Bool Integer? Bool? nil].include?(parameter[:type]) }
      environment = method[:params].to_h { |parameter| [parameter[:name], parameter[:type]] }
      RubyVow::Analysis::Types.infer_expression_type(method[:body].to_s, environment, method[:types] || {})
    end

    def self.static_checks_for(path, body_types:)
      checks = %w[frontend_dialect type_annotations effect_clause_shapes override_compatibility]
      checks << "supported_expression_return_types" if body_types
      checks << (File.extname(path) == ".rbv" ? "ruby_erasure_syntax" : "implementation_ruby_syntax")
      checks
    end

    def self.infer_static_node(node, environment)
      case node[0]
      when :integer then { status: :known, type: :integer }
      when :nil then { status: :known, type: :nil }
      when :var
        type = %w[true false].include?(node[1]) ? :boolean : environment[node[1]]
        type ? { status: :known, type: type } : { status: :unknown, message: "unknown local #{node[1]}" }
      when :unary
        operand = infer_static_node(node[2], environment)
        return operand unless operand[:status] == :known
        wanted = node[1] == "!" ? :boolean : :integer
        return { status: :invalid, message: "operator #{node[1]} requires #{wanted}, got #{operand[:type]}" } unless operand[:type] == wanted
        { status: :known, type: wanted }
      when :binary
        left = infer_static_node(node[2], environment)
        right = infer_static_node(node[3], environment)
        return left unless left[:status] == :known
        return right unless right[:status] == :known
        operator = node[1]
        wanted = if %w[+ - * < <= > >=].include?(operator)
                   :integer
                 elsif %w[&& ||].include?(operator)
                   :boolean
                 else
                   left[:type]
                 end
        [left, right].each do |operand|
          return { status: :invalid, message: "operator #{operator} requires #{wanted}, got #{operand[:type]}" } unless operand[:type] == wanted
        end
        if %w[== !=].include?(operator) && left[:type] != right[:type]
          return { status: :invalid, message: "operator #{operator} requires matching operand types" }
        end
        { status: :known, type: %w[== != < <= > >= && ||].include?(operator) ? :boolean : :integer }
      when :if
        condition = infer_static_node(node[1], environment)
        return condition unless condition[:status] == :known
        return { status: :invalid, message: "conditional guard must be Bool, got #{condition[:type]}" } unless condition[:type] == :boolean
        yes_type = infer_static_node(node[2], environment)
        no_type = infer_static_node(node[3], environment)
        return yes_type unless yes_type[:status] == :known
        return no_type unless no_type[:status] == :known
        return { status: :invalid, message: "conditional branches have different types" } unless yes_type[:type] == no_type[:type]
        yes_type
      else
        { status: :unknown, message: "body node is outside the supported static expression subset" }
      end
    end

    def self.contract_report(report, before_path: nil, current_path: nil, approval_lock: nil, coverage_valid: false)
      obligations = Array(report["obligations"])
      source_obligations = if current_path && File.file?(current_path)
                             RubyVow::EvidenceChecker.expected_from_source(current_path).fetch(:obligations, [])
                           else
                             []
                           end
      proof_by_id = obligations.to_h { |item| [stringify_keys(item)["id"], stringify_keys(item)] }
      contract_row = lambda do |source, proof|
        proof ||= {}
        { "id" => source["id"] || proof["id"], "target" => source["target"] || proof["target"],
          "guarantee" => source["claim"] || proof["claim"], "status" => proof.fetch("status", "UNKNOWN"),
          "proof_scope" => proof["scope"] || source["scope"], "assurance" => proof["assurance"],
          "backend" => proof["backend"], "basis" => proof["basis"], "evidence" => proof["evidence"],
          "counterexample" => proof["counterexample"], "reason_codes" => Array(proof["reason_codes"]),
          "dependency_ids" => Array(proof["dependency_ids"] || source["dependency_ids"]),
          "assumptions" => Array(proof["assumptions"]) }
      end
      source_ids = source_obligations.map { |item| item["id"] }
      contracts = source_obligations.map { |source| contract_row.call(source, proof_by_id[source["id"]]) }
      contracts.concat(obligations.map { |obligation| stringify_keys(obligation) }
        .reject { |item| source_ids.include?(item["id"]) }
        .map { |item| contract_row.call(item, item) })
      raw_dependencies = Array(report["dependencies"] || report["dependency_closure"] || report["assumption_closure"]).dup
      obligations.each do |obligation|
        item = stringify_keys(obligation)
        raw_dependencies.concat(Array(item["dependency_ids"]))
        raw_dependencies.concat(Array(item["assumptions"]))
      end
      raw_dependencies.concat(Array(report["tcb"]).map { |component| { "id" => component.to_s, "kind" => "tcb" } })
      dependencies = raw_dependencies.map do |dependency|
        entry = dependency.is_a?(Hash) ? stringify_keys(dependency) : { "id" => dependency.to_s }
        entry["kind"] ||= "assumption" if entry["assumption"] == true
        entry["kind"] ||= "dependency"
        independently_proved = entry["status"] == "PROVED" && entry["independently_verified"] == true && entry["trusted"] == true
        entry.merge("trust_status" => (independently_proved ? "TRUSTED" : "UNVERIFIED"),
                    "trusted" => independently_proved)
      end.uniq { |entry| [entry["id"], entry["digest"], entry["claim"]] }
      diff = if before_path && current_path
               stringify_keys(RubyVow::SpecDiff.compare(before_path, current_path, approval_path: approval_lock))
             end
      independently_proved = lambda do |item|
        item["status"] == "PROVED" && coverage_valid && self.adjudicate(report) == 0
      end
      { "contracts" => contracts,
        "guarantees" => contracts.select { |item| independently_proved.call(item) }.map do |item|
          { "contract_id" => item["id"], "target" => item["target"], "claim" => item["guarantee"],
            "scope" => item["proof_scope"], "assurance" => item["assurance"],
            "backend" => item["backend"], "basis" => item["basis"] }
        end,
        "counterexamples" => contracts.filter_map do |item|
          next unless item.key?("counterexample") && !item["counterexample"].nil?
          { "contract_id" => item["id"], "target" => item["target"], "scope" => item["proof_scope"],
            "input" => item["counterexample"], "reason_codes" => item["reason_codes"] }
        end,
        "unproved_contracts" => contracts.reject { |item| independently_proved.call(item) },
        "dependencies" => dependencies,
        "dependency_status" => (dependencies.empty? ? "NOT_REPORTED" : (dependencies.all? { |item| item["trusted"] } ? "TRUSTED" : "UNVERIFIED")),
        "trusted_dependencies" => dependencies.select { |item| item["trusted"] },
        "unproved_dependencies" => dependencies.reject { |item| item["trusted"] },
        "proof_references" => Array(report["proof_ref"]),
        "tcb" => Array(report["tcb"]),
        "before_after" => diff,
        "scope" => "contract claims and recorded evidence only; no release trust is granted" }
    end

    def self.build_verified(opts)
      runtime_binding = nil
      unless opts[:verified]
        return emit({ schema: 3, status: "UNSUPPORTED", command: "build",
          message: "build requires --verified" }, 3, opts[:format])
      end
      unless opts[:evidence] && opts[:manifest] && opts[:output] &&
             [opts[:evidence], opts[:manifest]].all? { |path| File.file?(path) }
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "BUILD_ARGUMENTS",
          message: "build --verified requires existing --evidence and --manifest files plus --output" }] }, 2, opts[:format])
      end
      unless defined?(RubyVow::DependencyClosure) && RubyVow::DependencyClosure.respond_to?(:check)
        return emit({ schema: 3, status: "UNSUPPORTED", command: "build",
          message: "dependency closure checker is unavailable" }, 3, opts[:format])
      end
      output = File.expand_path(opts[:output])
      parent = File.dirname(output)
      unless File.directory?(parent)
        return emit({ schema: 3, status: "ERROR", errors: [{ code: "BUILD_OUTPUT_PARENT_MISSING",
          message: "verified build output parent directory must already exist" }] }, 2, opts[:format])
      end
      runtime_binding = RubyVow::Runtime::ProofBinding.capture_static(target: "RubyVow::CLI.build_verified")
      unless runtime_binding["status"] == "BOUND"
        return emit({ schema: 3, status: "UNKNOWN", command: "build", errors: [{
          code: "RUNTIME_PROOF_BINDING_UNAVAILABLE",
          message: "verified build runtime dependencies could not be bound",
          reason: runtime_binding["reason"] }] }, 3, opts[:format])
      end
      lock_path = "#{output}.lock"
      lock_token = SecureRandom.hex(24)
      publication_lock = nil
      begin
        publication_lock = File.open(lock_path, File::WRONLY | File::CREAT | File::EXCL, 0o600)
        publication_lock.write(lock_token)
        publication_lock.flush
        publication_lock.fsync
      rescue Errno::EEXIST
        return emit({ schema: 3, status: "UNKNOWN", command: "build", errors: [{ code: "BUILD_OUTPUT_LOCKED",
          message: "verified build output is being published by another process" }] }, 3, opts[:format])
      rescue StandardError => error
        publication_lock.close unless publication_lock.nil? || publication_lock.closed?
        File.delete(lock_path) if File.file?(lock_path) && File.binread(lock_path) == lock_token
        return emit({ schema: 3, status: "ERROR", command: "build", errors: [{ code: "BUILD_LOCK_FAILURE",
          message: "could not initialize verified build publication lock: #{error.class}" }] }, 4, opts[:format])
      end
      begin
        evidence_bytes = File.binread(opts[:evidence])
        manifest_bytes = File.binread(opts[:manifest])
        report = JSON.parse(evidence_bytes, allow_duplicate_key: false)
        manifest = JSON.parse(manifest_bytes, allow_duplicate_key: false)
        checked = RubyVow::DependencyClosure.check(
          report: JSON.parse(evidence_bytes, allow_duplicate_key: false),
          manifest: JSON.parse(manifest_bytes, allow_duplicate_key: false))
        checked = stringify_keys(checked)
        unless checked["status"] == "VALID" && checked["valid"] == true
          status = checked["status"] == "REJECTED" ? "ERROR" : "UNKNOWN"
          code = status == "ERROR" ? 4 : 3
          return emit({ schema: 3, status: status, command: "build", dependency_closure: checked }, code, opts[:format])
        end

        root = File.expand_path(".")
        if File.exist?(output) || File.symlink?(output)
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "BUILD_OUTPUT_EXISTS",
            message: "verified build output already exists" }] }, 2, opts[:format])
        end
        unless File.directory?(parent)
          return emit({ schema: 3, status: "ERROR", errors: [{ code: "BUILD_OUTPUT_PARENT_MISSING",
            message: "verified build output parent directory must already exist" }] }, 2, opts[:format])
        end
        files = manifest.fetch("source_manifest")
        generated = Array(checked["generated_artifacts"])
        expected_stage_files = {}
        files.each do |record|
          relative = record.fetch("path")
          canonical = Pathname(relative).cleanpath.to_s.tr("\\", "/")
          raise ArgumentError, "duplicate build stage path" if expected_stage_files.key?(canonical)
          expected_stage_files[canonical] = record.fetch("digest")
        end
        manifest.fetch("generated_artifacts").each do |record|
          relative = record.fetch("path")
          canonical = Pathname(relative).cleanpath.to_s.tr("\\", "/")
          raise ArgumentError, "duplicate build stage path" if expected_stage_files.key?(canonical)
          artifact = generated.find { |entry| entry["target"] == record.fetch("target") }
          raise ArgumentError, "generated artifact target missing from checked evidence" unless artifact
          expected_stage_files[canonical] = artifact.fetch("digest")
        end
        stage = "#{output}.stage-#{Process.pid}-#{Thread.current.object_id}-#{SecureRandom.hex(8)}"
        raise ArgumentError, "verified build stage path already exists" if File.exist?(stage)
        FileUtils.mkdir(stage)
        begin
          files.each do |record|
            relative = record.fetch("path")
            raise ArgumentError, "build source path must be a string" unless relative.is_a?(String)
            clean = Pathname(relative)
            raise ArgumentError, "unsafe build source path" if clean.absolute? || clean.each_filename.any? { |part| part == ".." }
            source = File.expand_path(relative, root)
            raise ArgumentError, "build source escapes checkout" unless source.start_with?(root + File::SEPARATOR)
            raise ArgumentError, "build source missing: #{relative}" unless File.file?(source)
            real_source = File.realpath(source)
            real_root = File.realpath(root)
            raise ArgumentError, "build source resolves outside checkout: #{relative}" unless real_source.start_with?(real_root + File::SEPARATOR)
            raise ArgumentError, "build source digest changed: #{relative}" unless Digest::SHA256.file(source).hexdigest == record.fetch("digest")
            # Verified builds must apply the same executable-source validation
            # as ordinary builds before staging any marked RubyVow source.
            RubyVow::Build.erase(real_source, File.binread(real_source), relative)
            destination = File.join(stage, relative)
            FileUtils.mkdir_p(File.dirname(destination))
            FileUtils.copy_file(source, destination)
          end
          manifest.fetch("generated_artifacts").each do |record|
            relative = record.fetch("path")
            raise ArgumentError, "generated artifact path must be a string" unless relative.is_a?(String)
            clean = Pathname(relative)
            raise ArgumentError, "unsafe generated artifact path" if clean.absolute? || clean.each_filename.any? { |part| part == ".." }
            artifact = generated.find { |entry| entry["target"] == record.fetch("target") }
            raise ArgumentError, "generated artifact target missing from checked evidence" unless artifact
            raise ArgumentError, "generated artifact digest mismatch" unless artifact["digest"] == record.fetch("digest") && Digest::SHA256.hexdigest(artifact.fetch("bytes")) == record.fetch("digest")
            destination = File.join(stage, relative)
            raise ArgumentError, "generated artifact path collides with staged file" if File.exist?(destination)
            FileUtils.mkdir_p(File.dirname(destination))
            File.binwrite(destination, artifact.fetch("bytes"))
            raise ArgumentError, "generated artifact changed while staging" unless Digest::SHA256.file(destination).hexdigest == record.fetch("digest")
          end
          files.each do |record|
            source = File.expand_path(record.fetch("path"), root)
            raise ArgumentError, "build source changed while staging: #{record.fetch('path')}" unless Digest::SHA256.file(source).hexdigest == record.fetch("digest")
          end
          validate_staged_tree!(stage, expected_stage_files)
          refreshed = begin
            stringify_keys(RubyVow::DependencyClosure.check(
              report: JSON.parse(evidence_bytes, allow_duplicate_key: false),
              manifest: JSON.parse(manifest_bytes, allow_duplicate_key: false)))
          rescue StandardError => error
            raise PublicationInvalidated.new("build evidence could not be revalidated before publication",
              reason_codes: ["DEPENDENCY_REVALIDATION_EXCEPTION"])
          end
          unless refreshed["status"] == "VALID" && refreshed["valid"] == true
            codes = Array(refreshed["errors"]).filter_map do |item|
              item["code"] if item.is_a?(Hash) && item["code"].is_a?(String)
            end
            codes << "DEPENDENCY_REVALIDATION_NOT_VALID" if codes.empty?
            raise PublicationInvalidated.new("build evidence or approval changed before publication", reason_codes: codes)
          end
          unless refreshed["digest"] == checked["digest"] && publication_material(refreshed) == publication_material(checked)
            codes = ["DEPENDENCY_CLOSURE_DIGEST_CHANGED"]
            codes << "TRUSTED_CHECKER_APPROVAL_CHANGED" if refreshed["checker_approval"] != checked["checker_approval"]
            raise PublicationInvalidated.new("revalidated closure identity changed before publication", reason_codes: codes)
          end
          inputs_unchanged = begin
            File.binread(opts[:evidence]) == evidence_bytes && File.binread(opts[:manifest]) == manifest_bytes
          rescue StandardError
            false
          end
          unless inputs_unchanged
            raise PublicationInvalidated.new("build evidence or manifest changed during final revalidation",
              reason_codes: ["BUILD_INPUT_CHANGED_AFTER_REVALIDATION"])
          end
          lock_owned = begin
            File.file?(lock_path) && !File.symlink?(lock_path) && File.binread(lock_path) == lock_token
          rescue StandardError
            false
          end
          raise PublicationInvalidated.new("verified build publication lock was lost",
            reason_codes: ["BUILD_OUTPUT_LOCK_LOST"]) unless lock_owned
          validate_staged_tree!(stage, expected_stage_files)
          if File.exist?(output) || File.symlink?(output)
            raise PublicationInvalidated.new("verified build output appeared during staging",
              reason_codes: ["BUILD_OUTPUT_APPEARED_DURING_STAGING"])
          end
          begin
            RubyVow::Runtime::ProofBinding.guard(runtime_binding) { File.rename(stage, output) }
          rescue RubyVow::Runtime::ProofBinding::StaleProofBinding => error
            raise PublicationInvalidated.new("verified build runtime binding changed before publication",
              reason_codes: ["RUNTIME_PROOF_BINDING_STALE"])
          end
        rescue StandardError
          FileUtils.rm_rf(stage) if File.exist?(stage)
          raise
        end
        emit({ schema: 3, status: "VERIFIED_BUILD_STAGED", command: "build", verified: true,
          output: output, source_count: files.length, dependency_closure: checked }, 0, opts[:format])
      rescue PublicationInvalidated => error
        emit({ schema: 3, status: "UNKNOWN", command: "build", errors: [{ code: "BUILD_PUBLICATION_INVALIDATED",
          message: error.message, reason_codes: error.reason_codes }] }, 3, opts[:format])
      rescue JSON::ParserError, KeyError, ArgumentError => error
        emit({ schema: 3, status: "ERROR", errors: [{ code: "BUILD_INPUT_INVALID", message: error.message }] }, 2, opts[:format])
      rescue StandardError => error
        emit({ schema: 3, status: "ERROR", errors: [{ code: "BUILD_FAILURE", message: "#{error.class}: #{error.message}" }] }, 4, opts[:format])
      ensure
        RubyVow::Runtime::ProofBinding.release!(runtime_binding) if runtime_binding
        publication_lock.close unless publication_lock.nil? || publication_lock.closed?
        begin
          File.delete(lock_path) if File.file?(lock_path) && File.binread(lock_path) == lock_token
        rescue Errno::ENOENT
          nil
        end
      end
    end

    def self.build_plain(args, opts)
      unless opts[:output]
        return emit({ schema: 1, status: "ERROR", command: "build",
          errors: [{ code: "BUILD_ARGUMENTS", message: "build requires source paths and --output DIR" }] }, 2, opts[:format])
      end
      unless !args.empty? && args.all? { |path| File.file?(path) }
        return emit({ schema: 1, status: "ERROR", command: "build",
          errors: [{ code: "BUILD_INPUT_MISSING", message: "build requires existing .rb or .rbv source paths" }] }, 2, opts[:format])
      end
      report = RubyVow::Build.build(inputs: args, output: opts[:output])
      emit(report, 0, opts[:format])
    rescue ArgumentError => error
      emit({ schema: 1, status: "ERROR", command: "build",
        errors: [{ code: "BUILD_INPUT_INVALID", message: error.message }] }, 2, opts[:format])
    rescue StandardError => error
      emit({ schema: 1, status: "ERROR", command: "build",
        errors: [{ code: "BUILD_FAILURE", message: "#{error.class}: #{error.message}" }] }, 4, opts[:format])
    end

    def self.validate_staged_tree!(stage, expected_files)
      actual_files = []
      actual_directories = []
      Find.find(stage) do |entry|
        next if entry == stage
        stat = File.lstat(entry)
        raise PublicationInvalidated.new("staged build contains a symbolic link", reason_codes: ["BUILD_STAGE_SYMLINK"]) if stat.symlink?
        relative = Pathname(entry).relative_path_from(Pathname(stage)).to_s.tr("\\", "/")
        if stat.directory?
          actual_directories << relative
        elsif stat.file?
          actual_files << relative
        else
          raise PublicationInvalidated.new("staged build contains an unsupported filesystem entry",
            reason_codes: ["BUILD_STAGE_ENTRY_INVALID"])
        end
      end
      expected_directories = expected_files.keys.flat_map do |relative|
        parts = relative.split("/")
        (1...parts.length).map { |length| parts.take(length).join("/") }
      end.uniq.sort
      unless actual_files.sort == expected_files.keys.sort && actual_directories.sort == expected_directories
        raise PublicationInvalidated.new("staged build file inventory changed", reason_codes: ["BUILD_STAGE_INVENTORY_MISMATCH"])
      end
      expected_files.each do |relative, digest|
        path = File.join(stage, relative)
        unless File.file?(path) && !File.symlink?(path) && Digest::SHA256.file(path).hexdigest == digest
          raise PublicationInvalidated.new("staged build content changed: #{relative}", reason_codes: ["BUILD_STAGE_CONTENT_MISMATCH"])
        end
      end
      true
    rescue Errno::ENOENT, Errno::EACCES => error
      raise PublicationInvalidated.new("staged build could not be verified", reason_codes: ["BUILD_STAGE_UNREADABLE"])
    end

    def self.publication_material(result)
      artifacts = Array(result["generated_artifacts"]).map do |artifact|
        { "target" => artifact["target"], "path" => artifact["path"],
          "digest" => artifact["digest"], "bytes" => artifact["bytes"] }
      end.sort_by { |artifact| [artifact["target"].to_s, artifact["path"].to_s] }
      { "dependency_closure" => Array(result["dependency_closure"]), "generated_artifacts" => artifacts }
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
