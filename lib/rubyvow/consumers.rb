# frozen_string_literal: true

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

    # Common independent source check used by CLI, editor and acceptance
    # consumers. The producer's status is never upgraded here.
    def verify_source_report(path, report)
      normalized = stringify(report)
      has_manifest = normalized.key?("policy_digest") || normalized.key?("input_manifest")
      return { "report" => normalized, "required" => false, "valid" => true, "errors" => [] } unless has_manifest || normalized["schema"] == 3
      identity_errors = schema3_identity_errors(normalized)
      unless identity_errors.empty?
        normalized["status"] = "ERROR"
        normalized["errors"] = Array(normalized["errors"]) + identity_errors.map { |code| { "code" => code } }
        return { "report" => normalized, "required" => true, "valid" => false, "errors" => identity_errors }
      end
      check = EvidenceChecker.verify_isolated(path, normalized)
      if check[:valid]
        normalized["independent_coverage"] = stringify(check)
        { "report" => normalized, "required" => true, "valid" => true, "errors" => [] }
      else
        normalized["status"] = "ERROR"
        normalized["errors"] = Array(normalized["errors"]) + [{ "code" => "INDEPENDENT_COVERAGE_REJECTED", "details" => check[:errors] }]
        { "report" => normalized, "required" => true, "valid" => false, "errors" => check[:errors] }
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
      errors << "SCHEMA3_COMPLETENESS_INVALID" unless [true, false].include?(report["complete"]) && [true, false].include?(report["independent_checker"])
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
          (item["digest"].nil? || digest?(item["digest"]))
      end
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
