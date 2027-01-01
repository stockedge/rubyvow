# frozen_string_literal: true

require "digest"

module RubyVow
  module Consumers
    require_relative "evidence_checker"
    EXIT_CODES = {
      "PROVED" => 0, "REFUTED" => 1, "ERROR" => 2,
      "UNKNOWN" => 3, "UNSUPPORTED" => 3, "STALE" => 3,
      "CONDITIONAL" => 3, "SMT_VALID" => 3, "TESTED" => 3
    }.freeze

    module_function

    def exit_code(status)
      EXIT_CODES.fetch(status.to_s, 4)
    end

    def diagnostic(status, message = nil)
      state = status.to_s
      { "status" => state, "message" => message || state,
        "severity" => state == "REFUTED" ? "error" : (state == "PROVED" ? "info" : "warning"),
        "exit_code" => exit_code(state) }
    end

    # Common isolated decision path used by CLI, editor and acceptance
    # consumers. Only this boundary may attach a final replay result.
    def verify_source_report(path, report)
      normalized = stringify(report)
      has_manifest = normalized.key?("policy_digest") || normalized.key?("input_manifest")
      return { "report" => normalized, "required" => false, "valid" => true, "errors" => [] } unless has_manifest || normalized["schema"] == 3
      if normalized["schema"] != 3
        errors = ["REPORT_SCHEMA_UNSUPPORTED"]
        normalized["status"] = "STALE"
        normalized["replay_result"] = "UNKNOWN"
        normalized["complete"] = false
        normalized["errors"] = Array(normalized["errors"]) + errors.map { |code| { "code" => code } }
        return { "report" => normalized, "required" => true, "valid" => false, "errors" => errors }
      end
      identity_errors = schema3_identity_errors(normalized)
      unless identity_errors.empty?
        normalized["status"] = "ERROR"
        normalized["errors"] = Array(normalized["errors"]) + identity_errors.map { |code| { "code" => code } }
        return { "report" => normalized, "required" => true, "valid" => false, "errors" => identity_errors }
      end
      unsupported_scope = Array(normalized["obligations"]).any? do |item|
        item.is_a?(Hash) && item["scope"].to_s.downcase.gsub(/[^a-z0-9]/, "") == "genericserviceinstantiation"
      end
      service_manifest = Array(normalized["input_manifest"]).any? do |item|
        item.is_a?(Hash) && item["path"].to_s.match?(/\.services\.json\z/i)
      end
      if unsupported_scope || service_manifest
        generic_rows = Array(normalized["obligations"]).select do |item|
          item.is_a?(Hash) && (item["scope"].to_s.downcase.gsub(/[^a-z0-9]/, "") == "genericserviceinstantiation" ||
            item["id"].to_s.include?("[generic:"))
        end
        bad_artifact = generic_rows.any? do |item|
          evidence = item["evidence"]
          source = evidence.is_a?(Hash) ? evidence["lean_source"] : nil
          next false if source.nil? && !%w[PROVED REFUTED].include?(item["status"])
          !source.is_a?(String) || item["artifact_digest"] != Digest::SHA256.hexdigest(source)
        end
        if bad_artifact
          errors = ["PROOF_ARTIFACT_TAMPERED"]
          normalized["status"] = "ERROR"
          normalized["replay_result"] = "REJECTED"
          normalized["independent_checker"] = true
          normalized["complete"] = false
          normalized["errors"] = Array(normalized["errors"]) + errors.map { |code| { "code" => code } }
          return { "report" => normalized, "required" => true, "valid" => false,
            "decision" => "REJECTED", "errors" => errors }
        end
        errors = ["INDEPENDENT_REPLAY_UNSUPPORTED_SCOPE"]
        normalized["status"] = "UNKNOWN" if %w[PROVED REFUTED].include?(normalized["status"])
        normalized["replay_result"] = "UNKNOWN"
        normalized["independent_checker"] = false
        normalized["complete"] = false
        normalized["reason_codes"] = (Array(normalized["reason_codes"]) + errors).uniq
        normalized["errors"] = Array(normalized["errors"]) + errors.map { |code| { "code" => code } }
        return { "report" => normalized, "required" => true, "valid" => false,
          "decision" => "UNKNOWN", "errors" => errors }
      end
      backend_unavailable = Array(normalized["reason_codes"]).include?("LEAN_BACKEND_UNAVAILABLE") ||
        Array(normalized["obligations"]).any? do |item|
          item.is_a?(Hash) && Array(item["reason_codes"]).include?("LEAN_BACKEND_UNAVAILABLE")
        end
      if backend_unavailable
        errors = ["INDEPENDENT_REPLAY_BACKEND_UNAVAILABLE"]
        normalized["status"] = "UNKNOWN" if normalized["status"] == "PROVED"
        normalized["replay_result"] = "UNKNOWN"
        normalized["independent_checker"] = false
        normalized["complete"] = false
        normalized["reason_codes"] = (Array(normalized["reason_codes"]) + errors).uniq
        normalized["errors"] = Array(normalized["errors"]) + errors.map { |code| { "code" => code } }
        return { "report" => normalized, "required" => true, "valid" => false,
          "decision" => "UNKNOWN", "errors" => errors }
      end
      input_snapshot = input_manifest_snapshot(normalized.fetch("input_manifest"))
      unless input_snapshot
        identity_errors = ["SCHEMA3_INPUT_MANIFEST_UNREADABLE"]
        normalized["status"] = "ERROR"
        normalized["errors"] = Array(normalized["errors"]) + identity_errors.map { |code| { "code" => code } }
        return { "report" => normalized, "required" => true, "valid" => false, "errors" => identity_errors }
      end
      check = EvidenceChecker.verify_isolated(path, normalized)
      unless input_manifest_snapshot(normalized.fetch("input_manifest")) == input_snapshot
        errors = ["SCHEMA3_INPUT_CHANGED_DURING_REPLAY"]
        normalized["status"] = "ERROR"
        normalized["replay_result"] = "REJECTED"
        normalized["independent_checker"] = true
        normalized["complete"] = false
        normalized["errors"] = Array(normalized["errors"]) + errors.map { |code| { "code" => code } }
        return { "report" => normalized, "required" => true, "valid" => false,
          "decision" => "REJECTED", "errors" => errors }
      end
      if check[:valid]
        normalized["independent_coverage"] = stringify(check)
        all_proved = check[:decision] == "PROVED"
        normalized["replay_result"] = %w[PROVED REFUTED].include?(check[:decision]) ? check[:decision] : "UNKNOWN"
        normalized["independent_checker"] = true
        normalized["complete"] = all_proved
        if all_proved
          normalized["obligations"].each { |item| item["basis"] = "independent_checker" }
        end
        normalized["proof_ref"] = normalized["obligations"].map do |item|
          { "obligation_id" => item["id"], "artifact_digest" => item["artifact_digest"] }
        end
        { "report" => normalized, "required" => true, "valid" => true,
          "decision" => normalized["replay_result"], "errors" => [] }
      else
        normalized["status"] = "ERROR"
        normalized["replay_result"] = "REJECTED"
        normalized["independent_checker"] = true
        normalized["complete"] = false
        normalized["errors"] = Array(normalized["errors"]) + [{ "code" => "INDEPENDENT_COVERAGE_REJECTED", "details" => check[:errors] }]
        { "report" => normalized, "required" => true, "valid" => false,
          "decision" => "REJECTED", "errors" => check[:errors] }
      end
    rescue StandardError => error
      { "report" => { "schema" => 3, "status" => "ERROR", "errors" => [{ "code" => "INDEPENDENT_CHECK_FAILED", "message" => "#{error.class}: #{error.message}" }] },
        "required" => true, "valid" => false, "errors" => ["INDEPENDENT_CHECK_FAILED"] }
    end

    def schema3_identity_errors(report)
      return [] unless report["schema"] == 3
      errors = []
      errors << "SCHEMA3_STATUS_INVALID" unless report["status"].is_a?(String) && EXIT_CODES.key?(report["status"])
      errors << "SCHEMA3_RUN_ID_MISSING" unless report["run_id"].is_a?(String) && report["run_id"].match?(/\A[0-9a-f]{24}\z/)
      errors << "SCHEMA3_POLICY_DIGEST_MISSING" unless digest?(report["policy_digest"])
      errors << "SCHEMA3_INPUT_MANIFEST_INVALID" unless valid_input_manifest?(report["input_manifest"])
      errors << "SCHEMA3_CHECKER_DIGEST_MISSING" unless digest?(report["checker_digest"])
      errors << "SCHEMA3_ENVIRONMENT_DIGEST_MISSING" unless digest?(report["environment_digest"])
      errors << "SCHEMA3_GOAL_DIGEST_MISSING" unless digest?(report["goal_digest"])
      errors << "SCHEMA3_TARGETS_INVALID" unless report["target"].is_a?(Array) && report["target"].all? { |target| target.is_a?(String) && !target.empty? } && report["target"].uniq.length == report["target"].length
      errors << "SCHEMA3_OBLIGATIONS_INVALID" unless report["obligations"].is_a?(Array)
      errors << "SCHEMA3_EXPECTED_KEYS_INVALID" unless unique_string_array?(report["expected_keys"])
      errors << "SCHEMA3_CHECKED_KEYS_INVALID" unless unique_string_array?(report["checked_keys"])
      errors << "SCHEMA3_PROOF_REFS_INVALID" unless report["proof_ref"].is_a?(Array)
      errors << "SCHEMA3_REPLAY_RESULT_INVALID" unless %w[not_applicable PROVED REFUTED UNKNOWN REJECTED].include?(report["replay_result"].to_s)
      errors << "SCHEMA3_COMPLETENESS_INVALID" unless [true, false].include?(report["complete"]) && [true, false].include?(report["independent_checker"])
      errors << "SCHEMA3_REASON_CODES_INVALID" unless report["reason_codes"].is_a?(Array) && report["reason_codes"].all? { |code| code.is_a?(String) && !code.empty? } && report["reason_codes"].uniq.length == report["reason_codes"].length
      errors << "SCHEMA3_TCB_INVALID" unless report["tcb"].is_a?(Array) && !report["tcb"].empty? && report["tcb"].all? { |item| item.is_a?(String) && !item.empty? } && report["tcb"].uniq.length == report["tcb"].length
      required_tcb = ["Prism parser", "RubyVow source lowering", "Z3 executable", "CRuby parser correspondence"]
      required_tcb << "Lean kernel" unless report["verification_backend"] == "smt"
      errors << "SCHEMA3_TCB_INCOMPLETE" unless report["tcb"].is_a?(Array) && (required_tcb - report["tcb"]).empty?
      obligations = report["obligations"]
      if obligations.is_a?(Array)
        ids = obligations.filter_map { |item| item.is_a?(Hash) ? item["id"] : nil }
        errors << "SCHEMA3_OBLIGATION_IDS_INVALID" unless ids.length == obligations.length && ids.all? { |id| id.is_a?(String) && !id.empty? } && ids.uniq.length == ids.length
        expected_refs = obligations.map do |item|
          item.is_a?(Hash) ? { "obligation_id" => item["id"], "artifact_digest" => item["artifact_digest"] } : nil
        end
        errors << "SCHEMA3_PROOF_REFS_MISMATCH" unless report["proof_ref"] == expected_refs
        checked = obligations.select { |item| item.is_a?(Hash) && item["status"] != "UNKNOWN" }.map { |item| item["id"] }
        errors << "SCHEMA3_CHECKED_KEYS_MISMATCH" unless report["checked_keys"] == checked
        errors << "SCHEMA3_EXPECTED_KEYS_MISMATCH" unless report["expected_keys"] == ids
      end
      if valid_input_manifest?(report["input_manifest"])
        report["input_manifest"].each do |item|
          absolute = File.expand_path(item.fetch("path"))
          errors << "SCHEMA3_INPUT_DIGEST_MISMATCH" unless File.file?(absolute) && Digest::SHA256.file(absolute).hexdigest == item["digest"]
        end
      end
      begin
        errors << "SCHEMA3_CHECKER_DIGEST_STALE" if digest?(report["checker_digest"]) && report["checker_digest"] != RubyVow::Core.checker_digest
        errors << "SCHEMA3_ENVIRONMENT_DIGEST_STALE" if digest?(report["environment_digest"]) && report["environment_digest"] != RubyVow::Core.environment_digest
      rescue StandardError
        errors << "SCHEMA3_CURRENT_IDENTITY_UNAVAILABLE"
      end
      errors
    end

    def digest?(value)
      value.is_a?(String) && value.match?(/\A[0-9a-f]{64}\z/)
    end

    def unique_string_array?(value)
      value.is_a?(Array) && value.all? { |item| item.is_a?(String) && !item.empty? } && value.uniq.length == value.length
    end

    def valid_input_manifest?(manifest)
      manifest.is_a?(Array) && !manifest.empty? && manifest.all? do |item|
        item.is_a?(Hash) && item["path"].is_a?(String) && !item["path"].empty? &&
          digest?(item["digest"])
      end
    end

    def input_manifest_snapshot(manifest)
      return nil unless valid_input_manifest?(manifest)
      manifest.map do |item|
        path = File.expand_path(item.fetch("path"))
        return nil unless File.file?(path)
        bytes = File.binread(path)
        return nil unless Digest::SHA256.hexdigest(bytes) == item.fetch("digest")
        [path, Digest::SHA256.hexdigest(bytes)]
      end
    rescue StandardError
      nil
    end

    def stringify(value)
      case value
      when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
      when Array then value.map { |item| stringify(item) }
      else value
      end
    end
  end
end
