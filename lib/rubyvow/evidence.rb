# frozen_string_literal: true

require "json"
require "digest"
require "optparse"
require_relative "evidence_checker"
require_relative "core"
require_relative "acceptance"
require_relative "consumers"

module RubyVow
  module Evidence
    REQUIRED = %w[schema run_id target status complete suites source_digest plan_digest
      final_report_assurance final_report_assurance_digest].freeze

    class DuplicateJsonKey < StandardError; end

    class UniqueJsonObject < Hash
      def []=(key, value)
        raise DuplicateJsonKey, "duplicate JSON object key: #{key}" if key?(key)
        super
      end
    end

    def self.replay(argv)
      replayed_suites = []
      input = nil
      clean = false
      OptionParser.new do |o|
        o.on("--input PATH") { |v| input = v }
        o.on("--clean") { clean = true }
      end.parse!(argv)
      raise "--input is required" unless input && File.file?(input)
      evidence_input_bytes = File.binread(input)
      doc = JSON.parse(evidence_input_bytes, object_class: UniqueJsonObject, allow_duplicate_key: false)
      raise "evidence must be a JSON object" unless doc.is_a?(Hash)
      replay_input_digest = Digest::SHA256.hexdigest(evidence_input_bytes)
      replay_artifact_snapshots = {}

      # Validate the full inventory before launching any test process. A malformed
      # report must never cause replay to execute a suite (including this suite).
      missing = REQUIRED.reject { |k| doc.key?(k) }
      raise "missing evidence fields: #{missing.join(', ')}" unless missing.empty?
      raise "schema must be 3" unless doc["schema"] == 3
      raise "unknown target scope" unless %w[full-spec 2.0].include?(doc["target"])
      raise "run_id is empty" unless doc["run_id"].is_a?(String) && !doc["run_id"].empty?
      suites = doc["suites"]
      raise "suite list is empty" unless suites.is_a?(Array) && !suites.empty?
      names = suites.map { |s| s.is_a?(Hash) ? s["name"] : nil }
      raise "malformed suite entry" if names.any?(&:nil?)
      raise "duplicate suite entries" unless names.uniq.length == names.length
      expected_suites = case doc["profile"]
                        when nil then RubyVow::Acceptance::SUITES
                        when "base" then RubyVow::Acceptance::BASE_SUITES
                        else raise "unknown acceptance profile: #{doc['profile']}"
                        end
      raise "suite inventory mismatch" unless names.sort == expected_suites.sort
      known_statuses = %w[PROVED REFUTED TESTED UNSUPPORTED UNKNOWN CONDITIONAL STALE SMT_VALID]
      unknown_status = suites.find { |suite| !known_statuses.include?(suite["status"].to_s) }
      raise "unknown suite status: #{unknown_status['status']}" if unknown_status

      # The acceptance report is self-contained for auditing, but its inventory
      # is checked against a fresh inventory rooted at this checkout.
      repository_manifest = doc["repository_manifest"]
      raise "trusted repository manifest is missing" unless repository_manifest.is_a?(Array) && !repository_manifest.empty?
      normalized_repository_manifest = repository_manifest.map do |entry|
        raise "source manifest entry malformed" unless entry.is_a?(Hash) && entry["source_path"] && entry["digest"]
        { "source_path" => entry["source_path"].to_s, "digest" => entry["digest"].to_s }
      end.sort_by { |entry| entry["source_path"] }
      manifest_digest = Digest::SHA256.hexdigest(JSON.generate(normalized_repository_manifest))
      current_manifest = RubyVow::Acceptance.source_inventory
      current_digest = RubyVow::Acceptance.source_inventory_digest(current_manifest)
      raise "repository manifest digest mismatch" unless doc["repository_manifest_digest"] == manifest_digest
      raise "source inventory does not match current checkout" unless normalized_repository_manifest == current_manifest
      raise "source digest mismatch" unless doc["source_digest"] == current_digest
      raise "plan digest mismatch" unless doc["plan_digest"] == RubyVow::Acceptance.plan_digest
      raise "final report assurance summary mismatch" unless
        RubyVow::Acceptance.validate_final_report_assurance!(doc)
      validate_execution_logs!(suites)

      if clean
        raise "nested clean replay is forbidden" if ENV["RUBYVOW_REPLAY_ACTIVE"] == "1"
        previous_replay_state = ENV["RUBYVOW_REPLAY_ACTIVE"]
        ENV["RUBYVOW_REPLAY_ACTIVE"] = "1"
        begin
          suites.each do |saved|
            next unless RubyVow::Acceptance.supported_suite?(saved["name"])
            actual = RubyVow::Acceptance.run_test_suite(saved["name"])
            replayed_suites << {
              name: saved["name"], saved_status: saved["status"], rerun_status: actual[:status],
              saved_expected: saved["expected"], rerun_expected: actual[:expected],
              saved_executed: saved["executed"], rerun_executed: actual[:executed],
              saved_failed: saved["failed"], rerun_failed: actual[:failed],
              saved_skipped: saved["skipped"], rerun_skipped: actual[:skipped],
              saved_test_manifest_digest: saved["test_manifest_digest"],
              rerun_test_manifest_digest: actual[:test_manifest_digest],
              rerun_failure_diagnostics: sanitized_failure_diagnostics(actual)
            }
          end
        ensure
          previous_replay_state ? ENV["RUBYVOW_REPLAY_ACTIVE"] = previous_replay_state : ENV.delete("RUBYVOW_REPLAY_ACTIVE")
        end
      end

      if clean
        supported_saved = suites.select { |s| RubyVow::Acceptance.supported_suite?(s["name"]) }
        raise "supported suite replay inventory mismatch" unless replayed_suites.map { |r| r[:name] }.sort == supported_saved.map { |s| s["name"] }.sort
        mismatch = replayed_suites.find do |r|
          r[:saved_status] != r[:rerun_status] ||
            r[:saved_expected] != r[:rerun_expected] || r[:saved_executed] != r[:rerun_executed] ||
            r[:saved_failed] != r[:rerun_failed] || r[:saved_skipped] != r[:rerun_skipped] ||
            r[:saved_test_manifest_digest] != r[:rerun_test_manifest_digest]
        end
        raise "supported suite replay mismatch: #{mismatch.inspect}" if mismatch
      end

      unless doc["status"] == "PROVED" && doc["complete"] == true
        validate_execution_logs!(suites)
        reasons = suites.filter_map do |s|
          if s["status"] == "UNSUPPORTED"
            "UNSUPPORTED_SUITE:#{s['name']}"
          elsif s["status"] == "REFUTED"
            "FAILED_SUITE:#{s['name']}"
          elsif !%w[PROVED TESTED].include?(s["status"])
            "UNRESOLVED_SUITE:#{s['name']}"
          end
        end
        puts(JSON.generate({ schema: 1, status: "REPLAY_INCOMPLETE", input_digest: Digest::SHA256.file(input).hexdigest,
          run_id: doc["run_id"], clean: clean, replayed_suites: replayed_suites, reason_codes: reasons }))
        return 3
      end

      raise "final evidence needs independent checker provenance" unless doc["independent_checker"] == true
      manifest = doc["source_manifest"]
      raise "trusted source manifest is missing" unless manifest.is_a?(Array) && !manifest.empty?
      normalized_manifest = manifest.map do |entry|
        raise "source manifest entry malformed" unless entry.is_a?(Hash) && entry["source_path"] && entry["digest"]
        { "source_path" => entry["source_path"].to_s, "digest" => entry["digest"].to_s }
      end.sort_by { |entry| entry["source_path"] }
      source_manifest_digest = Digest::SHA256.hexdigest(JSON.generate(normalized_manifest))
      raise "source manifest digest mismatch" unless doc["source_manifest_digest"] == source_manifest_digest
      raise "source report inventory is empty" unless doc["sources"].is_a?(Array) && !doc["sources"].empty?
      supplied_manifest = doc["sources"].map do |entry|
        raise "source report entry malformed" unless entry.is_a?(Hash) && entry["source_path"] && entry["source_digest"]
        { "source_path" => entry["source_path"].to_s, "digest" => entry["source_digest"].to_s }
      end.sort_by { |e| e["source_path"] }
      raise "source report inventory does not match trusted manifest" unless supplied_manifest == normalized_manifest
      suites.each do |s|
        raise "suite is not independently PROVED" unless s["status"] == "PROVED" && s["independent_checker"] == true
        raise "suite has nonzero or missing exit code" unless s["exit_code"] == 0
        raise "suite is incomplete" unless s["expected"] == s["executed"] && s["executed"].to_i.positive?
        raise "suite digest missing" unless s["evidence_digest"].to_s.match?(/\A[0-9a-f]{64}\z/)
      end
      doc["sources"].each do |entry|
        raise "source report entry malformed" unless entry.is_a?(Hash) && entry["source_path"] && entry["report_path"] && entry["source_digest"] && entry["report_digest"]
        source_path = File.expand_path(entry["source_path"], File.dirname(File.expand_path(input)))
        report_path = File.expand_path(entry["report_path"], File.dirname(File.expand_path(input)))
        raise "source file missing" unless File.file?(source_path)
        raise "checker report missing" unless File.file?(report_path)
        source_bytes = File.binread(source_path)
        report_bytes = File.binread(report_path)
        raise "source digest mismatch" unless Digest::SHA256.hexdigest(source_bytes) == entry["source_digest"]
        raise "checker report digest mismatch" unless Digest::SHA256.hexdigest(report_bytes) == entry["report_digest"]
        replay_artifact_snapshots[source_path] = Digest::SHA256.hexdigest(source_bytes)
        replay_artifact_snapshots[report_path] = Digest::SHA256.hexdigest(report_bytes)
        checker_report = stringify(JSON.parse(report_bytes, object_class: UniqueJsonObject, allow_duplicate_key: false))
        validate_v41_report!(checker_report, source_path)
        independent = RubyVow::Consumers.verify_source_report(source_path, checker_report)
        raise "independent source coverage rejected: #{Array(independent['errors']).join(', ')}" unless independent["valid"]
        candidate = stringify(RubyVow::Core.check(source_path))
        fresh = RubyVow::Consumers.verify_source_report(source_path, candidate)
        raise "fresh isolated checker rejected source" unless fresh["valid"]
        replayed = fresh.fetch("report")
        raise "fresh checker run is not independently PROVED" unless replayed["status"] == "PROVED" && replayed["independent_checker"] == true && replayed["complete"] == true
        critical = %w[target policy_digest expected_keys checked_keys status independent_checker complete
          checker_digest environment_digest input_manifest goal_digest proof_ref replay_result tcb reason_codes]
        raise "saved report differs from fresh checker result" unless critical.all? { |k| checker_report[k] == replayed[k] }
        summary = lambda do |r|
          Array(r["obligations"]).map do |o|
            keys = %w[id claim status scope backend assurance basis source_digest spec_digest artifact_digest
              reason_codes assumptions trusted_components dependency_ids]
            keys.to_h { |k| [k, o[k]] }
          end
        end
        raise "saved obligation evidence differs from fresh checker result" unless summary.call(checker_report) == summary.call(replayed)
      end
      validate_replay_snapshots!(input, replay_input_digest, replay_artifact_snapshots)
      puts(JSON.generate({ schema: 1, status: "REPLAY_VALID", input_digest: Digest::SHA256.file(input).hexdigest,
        run_id: doc["run_id"], clean: clean, replayed_suites: replayed_suites }))
      0
    rescue JSON::ParserError => e
      code = e.message.match?(/duplicate key/i) ? "JSON_DUPLICATE_KEY" : "JSON_INVALID"
      fail_replay(code, e.message, replayed_suites)
    rescue DuplicateJsonKey => e
      fail_replay("JSON_DUPLICATE_KEY", e.message, replayed_suites)
    rescue StandardError => e
      fail_replay("EVIDENCE_REJECTED", e.message, replayed_suites)
    end

    def self.fail_replay(code, message, replayed = [])
      puts(JSON.generate({ schema: 1, status: "REJECTED", replayed_suites: replayed, errors: [{ code: code, message: message }] }))
      3
    end

    # This is diagnostic-only data from the fresh suite process. Replay status
    # and acceptance decisions never consume it. Keep only a failure kind and
    # a repository-relative test file/line; omit raw assertion text, absolute
    # paths, and process output that may contain secrets or host details.
    def self.sanitized_failure_diagnostics(result)
      return [] unless result[:failed].to_i.positive?

      # Bound the amount of child-process text inspected. The text itself is
      # never returned: only these fixed, allowlisted codes and safe locations.
      # slice by characters so truncation cannot create invalid UTF-8.
      output = [result[:output], result[:error]].map { |value| value.to_s.slice(0, 65_536).to_s }.join("\n")
      blocks = output.split(/(?=^\s*\d+\)\s+(?:Failure|Error):)/).select do |block|
        block.match?(/^\s*\d+\)\s+(?:Failure|Error):/)
      end.first(20)
      diagnostics = blocks.filter_map do |block|
        kind = block[/^\s*\d+\)\s+(Failure|Error):/, 1]
        raw_path, line = block.match(/\[([^\]\r\n]+):(\d+)\]:?/)&.captures
        normalized = raw_path&.tr('\\', '/')
        relative = normalized && normalized[/((?:\A|\/)test\/[A-Za-z0-9_.\/-]+\.rb)\z/, 1]
        if relative
          relative = relative.delete_prefix('/')
          relative = nil if relative.split('/').include?('..')
        end

        { "kind" => kind.downcase, "code" => failure_diagnostic_code(block),
          "file" => relative, "line" => Integer(line, 10) } if relative
      end
      if diagnostics.empty?
        diagnostics = blocks.map do |block|
          { "kind" => "unclassified", "code" => failure_diagnostic_code(block) }
        end
      end
      diagnostics.uniq.first(20).tap do |items|
        if items.empty?
          items << { "kind" => "unclassified", "code" => failure_diagnostic_code(output) }
        end
      end
    rescue StandardError
      [{ "kind" => "unclassified", "code" => "FAILURE_LOCATION_UNAVAILABLE" }]
    end

    def self.failure_diagnostic_code(text)
      return "RESOURCE_EXHAUSTED" if text.match?(/failed to allocate|cannot allocate memory|not enough memory|NoMemoryError|out of memory|memory exhausted|ENOMEM/i)
      return "SUITE_TIMEOUT" if text.match?(/(?:process|suite|Lean) timed out|timed out after|deadline exceeded/i)
      return "KERNEL_REJECTED" if text.match?(/LEAN_KERNEL_REJECTED|kernel rejected/i)

      "ASSERTION_FAILURE"
    end

    def self.validate_execution_logs!(suites)
      suites.each do |suite|
        next unless suite.key?("exit_code")
        required_log = %w[command output error exit_code expected executed failed skipped execution_log_digest evidence_digest test_manifest_digest]
        raise "execution log fields missing: #{suite['name']}" unless required_log.all? { |key| suite.key?(key) }
        log = { command: suite["command"], output: suite["output"], error: suite["error"], exit_code: suite["exit_code"],
          expected: suite["expected"], executed: suite["executed"], failed: suite["failed"], skipped: suite["skipped"] }
        raise "execution log digest mismatch: #{suite['name']}" unless suite["execution_log_digest"] == Digest::SHA256.hexdigest(JSON.generate(log))
        raise "suite output digest mismatch: #{suite['name']}" unless suite["evidence_digest"] == Digest::SHA256.hexdigest(suite["output"].to_s + suite["error"].to_s)
      end
    end

    def self.validate_v41_report!(report, source_path)
      fields = %w[run_id target status complete independent_checker verification_backend policy_digest input_manifest expected_keys checked_keys goal_digest environment_digest checker_digest proof_ref replay_result tcb reason_codes obligations]
      missing = fields.reject { |field| report.key?(field) }
      raise "V41 checker report fields missing: #{missing.join(', ')}" unless missing.empty?
      raise "V41 checker run_id is invalid" unless report["run_id"].to_s.match?(/\A[0-9a-f]{24}\z/)
      raise "V41 checker report status is invalid" unless report["status"] == "PROVED" && report["complete"] == true && report["independent_checker"] == true
      raise "V41 goal digest is invalid" unless report["goal_digest"].to_s.match?(/\A[0-9a-f]{64}\z/)
      expected = RubyVow::EvidenceChecker.expected_from_source(source_path)
      goal_material = { "targets" => expected[:obligations].map do |item|
          item["id"].sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, "")
        end.uniq.sort,
        "goals" => expected[:obligations].map { |item| { "id" => item["id"], "claim" => "requires -> #{item['claim']}" } }.sort_by { |item| item["id"] } }
      expected_goal_digest = Digest::SHA256.hexdigest(JSON.generate(goal_material))
      raise "V41 goal digest mismatch" unless report["goal_digest"] == expected_goal_digest
      raise "V41 replay result is not PROVED" unless report["replay_result"] == "PROVED"
      raise "V41 TCB is malformed" unless report["tcb"].is_a?(Array) && !report["tcb"].empty? && report["tcb"].all? { |item| item.is_a?(String) && !item.empty? } && report["tcb"].uniq.length == report["tcb"].length
      required_tcb = ["Prism parser", "RubyVow source lowering", "Z3 executable", "CRuby parser correspondence"]
      required_tcb << "Lean kernel" unless report["verification_backend"] == "smt"
      raise "V41 TCB inventory is incomplete" unless (required_tcb - report["tcb"]).empty?
      raise "V41 reason codes are malformed" unless report["reason_codes"].is_a?(Array) && report["reason_codes"].all? { |item| item.is_a?(String) && !item.empty? } && report["reason_codes"].uniq.length == report["reason_codes"].length
      raise "V41 checker/environment/policy digest mismatch" unless ["checker_digest", "environment_digest", "policy_digest"].all? { |key| report[key].to_s.match?(/\A[0-9a-f]{64}\z/) }
      raise "V41 checker digest is stale" unless report["checker_digest"] == RubyVow::Core.checker_digest
      raise "V41 environment digest is stale" unless report["environment_digest"] == RubyVow::Core.environment_digest
      raise "V41 policy digest is stale" unless report["policy_digest"] == expected[:digest]
      manifest = report["input_manifest"]
      raise "V41 input manifest is malformed" unless RubyVow::Consumers.valid_input_manifest?(manifest)
      repository_root = File.expand_path("../..", __dir__)
      main_inputs = manifest.select do |item|
        File.expand_path(item["path"], repository_root) == File.expand_path(source_path) && item["digest"] == expected[:digest]
      end
      raise "V41 input manifest does not identify source" unless main_inputs.length == 1
      manifest.each do |item|
        absolute = File.expand_path(item["path"], repository_root)
        raise "V41 input manifest digest mismatch" unless File.file?(absolute) && Digest::SHA256.file(absolute).hexdigest == item["digest"]
      end
      keys = report["expected_keys"]
      raise "V41 expected/checked key coverage mismatch" unless keys.is_a?(Array) && keys.uniq.length == keys.length && report["checked_keys"] == keys
      raise "V41 source obligation inventory mismatch" unless keys == expected[:obligations].map { |item| item["id"] }
      refs = report["proof_ref"]
      unless refs.is_a?(Array) && refs.map { |item| item.is_a?(Hash) ? item["obligation_id"] : nil }.sort == keys.sort
        raise "V41 proof references do not cover expected keys"
      end
      obligations = report["obligations"]
      raise "V41 obligations are missing" unless obligations.is_a?(Array) && obligations.map { |item| item["id"] }.sort == keys.sort
      obligations.each do |item|
        raise "V41 obligation metadata is incomplete: #{item['id']}" unless %w[reason_codes assumptions trusted_components dependency_ids].all? { |field| item[field].is_a?(Array) }
        raise "V41 obligation is not independently proved: #{item['id']}" unless item["status"] == "PROVED" && item["backend"] == "lean" && item["assurance"] == "kernel_checked" && item["basis"] == "independent_checker" && item["assumptions"].empty?
        ref = refs.find { |entry| entry["obligation_id"] == item["id"] }
        raise "V41 proof reference digest mismatch: #{item['id']}" unless ref && ref["artifact_digest"] == item["artifact_digest"] && ref["artifact_digest"].to_s.match?(/\A[0-9a-f]{64}\z/)
      end
      true
    end

    def self.validate_replay_snapshots!(input, input_digest, artifacts)
      raise "evidence input changed during replay" unless File.file?(input) && Digest::SHA256.file(input).hexdigest == input_digest
      artifacts.each do |path, digest|
        raise "source or checker report changed during replay" unless File.file?(path) && Digest::SHA256.file(path).hexdigest == digest
      end
      true
    end

    def self.stringify(value)
      case value
      when Hash then value.to_h { |k, v| [k.to_s, stringify(v)] }
      when Array then value.map { |v| stringify(v) }
      else value
      end
    end
  end
end
