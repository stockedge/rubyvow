# frozen_string_literal: true

require "json"
require "digest"
require "optparse"
require_relative "evidence_checker"
require_relative "core"
require_relative "acceptance"

module RubyVow
  module Evidence
    REQUIRED = %w[schema run_id target status complete suites source_digest plan_digest].freeze

    def self.replay(argv)
      replayed_suites = []
      input = nil
      clean = false
      OptionParser.new do |o|
        o.on("--input PATH") { |v| input = v }
        o.on("--clean") { clean = true }
      end.parse!(argv)
      raise "--input is required" unless input && File.file?(input)
      doc = JSON.parse(File.read(input))
      raise "evidence must be a JSON object" unless doc.is_a?(Hash)

      # Validate the full inventory before launching any test process. A malformed
      # report must never cause replay to execute a suite (including this suite).
      missing = REQUIRED.reject { |k| doc.key?(k) }
      raise "missing evidence fields: #{missing.join(', ')}" unless missing.empty?
      raise "schema must be 3" unless doc["schema"] == 3
      raise "run_id is empty" unless doc["run_id"].is_a?(String) && !doc["run_id"].empty?
      suites = doc["suites"]
      raise "suite list is empty" unless suites.is_a?(Array) && !suites.empty?
      names = suites.map { |s| s.is_a?(Hash) ? s["name"] : nil }
      raise "malformed suite entry" if names.any?(&:nil?)
      raise "duplicate suite entries" unless names.uniq.length == names.length
      raise "suite inventory mismatch" unless names.sort == RubyVow::Acceptance::SUITES.sort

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
              rerun_test_manifest_digest: actual[:test_manifest_digest]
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
        raise "source digest mismatch" unless Digest::SHA256.file(source_path).hexdigest == entry["source_digest"]
        raise "checker report digest mismatch" unless Digest::SHA256.file(report_path).hexdigest == entry["report_digest"]
        checker_report = stringify(JSON.parse(File.read(report_path)))
        independent = RubyVow::EvidenceChecker.verify_isolated(source_path, checker_report)
        raise "independent source coverage rejected: #{independent[:errors].join(', ')}" unless independent[:valid]
        replayed = stringify(RubyVow::Core.check(source_path))
        raise "fresh checker run is not independently PROVED" unless replayed["status"] == "PROVED" && replayed["independent_checker"] == true && replayed["complete"] == true
        critical = %w[target policy_digest expected_keys checked_keys status independent_checker complete]
        raise "saved report differs from fresh checker result" unless critical.all? { |k| checker_report[k] == replayed[k] }
        summary = lambda do |r|
          Array(r["obligations"]).map do |o|
            keys = %w[id claim status scope backend assurance basis source_digest spec_digest artifact_digest]
            keys.to_h { |k| [k, o[k]] }
          end
        end
        raise "saved obligation evidence differs from fresh checker result" unless summary.call(checker_report) == summary.call(replayed)
      end
      puts(JSON.generate({ schema: 1, status: "REPLAY_VALID", input_digest: Digest::SHA256.file(input).hexdigest,
        run_id: doc["run_id"], clean: clean, replayed_suites: replayed_suites }))
      0
    rescue JSON::ParserError => e
      fail_replay("JSON_INVALID", e.message, replayed_suites)
    rescue StandardError => e
      fail_replay("EVIDENCE_REJECTED", e.message, replayed_suites)
    end

    def self.fail_replay(code, message, replayed = [])
      puts(JSON.generate({ schema: 1, status: "REJECTED", replayed_suites: replayed, errors: [{ code: code, message: message }] }))
      3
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

    def self.stringify(value)
      case value
      when Hash then value.to_h { |k, v| [k.to_s, stringify(v)] }
      when Array then value.map { |v| stringify(v) }
      else value
      end
    end
  end
end
