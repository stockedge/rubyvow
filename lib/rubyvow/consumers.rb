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
      return { "report" => normalized, "required" => false, "valid" => true, "errors" => [] } unless has_manifest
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

    def stringify(value)
      case value
      when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
      when Array then value.map { |item| stringify(item) }
      else value
      end
    end
  end
end
