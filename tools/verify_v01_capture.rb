# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "optparse"
require "base64"

module RubyVowV01CaptureChecker
  module_function

  CRITERIA = %w[gem_build_and_install input_unchanged rails_startup collision_refusal].freeze
  SUITE_NAMES = { "gem_build_and_install" => "package", "input_unchanged" => "t01",
                  "rails_startup" => "t12" }.freeze

  def verify(summary, root: File.expand_path("..", __dir__), replay: true)
    errors = []
    errors << "V01_SCHEMA" unless summary.is_a?(Hash) && summary["schema"] == 1 && summary["item_id"] == "V01"
    components = summary.is_a?(Hash) && summary["components"].is_a?(Array) ? summary["components"] : []
    names = components.map { |component| component.is_a?(Hash) ? component["criterion"] : nil }
    valid_names = names.all? { |name| name.is_a?(String) }
    errors << "V01_COMPONENT_SET" unless valid_names && names.sort == CRITERIA.sort && names.uniq.length == names.length
    components.each do |component|
      unless component.is_a?(Hash)
        errors << "V01_COMPONENT_MALFORMED"
        next
      end
      errors << "V01_COMPONENT_STATUS" unless component["status"] == "TESTED" && component["exit_code"] == 0
      expected = component["expected"]
      executed = component["executed"]
      errors << "V01_COMPONENT_COUNTS" unless expected.is_a?(Integer) && expected.positive? && executed == expected &&
        component["failed"] == 0 && component["skipped"] == 0
      %w[source_sha256 report_sha256].each do |key|
        errors << "V01_COMPONENT_DIGEST" unless component[key].is_a?(String) && /\A[0-9a-f]{64}\z/.match?(component[key])
      end
      has_retained_bytes = %w[report_bytes_base64 stdout_bytes_base64 stderr_bytes_base64].all? do |key|
        component[key].is_a?(String)
      end
      if has_retained_bytes
        begin
          raw = Base64.strict_decode64(component.fetch("report_bytes_base64"))
          errors << "V01_REPORT_DIGEST" unless Digest::SHA256.hexdigest(raw) == component["report_sha256"]
          stdout = Base64.strict_decode64(component.fetch("stdout_bytes_base64"))
          stderr = Base64.strict_decode64(component.fetch("stderr_bytes_base64"))
          errors << "V01_REPORT_BYTES" unless raw == stdout + stderr
          errors << "V01_REPORT_SEMANTICS" unless retained_report_matches?(component, stdout)
        rescue StandardError
          errors << "V01_REPORT_BYTES"
        end
      else
        errors << "V01_RETAINED_REPORT_BYTES_REQUIRED"
      end
    end
    expected_total = components.sum { |item| item.is_a?(Hash) && item["expected"].is_a?(Integer) ? item["expected"] : 0 }
    observed_total = components.sum { |item| item.is_a?(Hash) && item["executed"].is_a?(Integer) ? item["executed"] : 0 }
    counts = summary.is_a?(Hash) && summary["obligations"].is_a?(Hash) ? summary["obligations"] : {}
    errors << "V01_AGGREGATE_COUNTS" unless counts["expected"] == CRITERIA.length && counts["observed"] == components.count { |item| item.is_a?(Hash) && item["status"] == "TESTED" } &&
      counts["observed"] == CRITERIA.length
    errors << "V01_AGGREGATE_SOURCE_DIGEST" unless summary["source_sha256"] == Digest::SHA256.hexdigest(
      JSON.generate(components.filter_map { |item| item["source_sha256"] if item.is_a?(Hash) }))
    test_counts = summary.is_a?(Hash) && summary["test_counts"].is_a?(Hash) ? summary["test_counts"] : {}
    %w[expected executed assertions failed skipped].each do |key|
      total = components.sum { |item| item.is_a?(Hash) && item[key].is_a?(Integer) ? item[key] : 0 }
      errors << "V01_TEST_TOTALS" unless test_counts[key] == total
    end
    if replay && valid_names && names.sort == CRITERIA.sort && names.uniq.length == names.length
      fresh = capture_components(root)
      components.zip(fresh).each do |saved, current|
        keys = %w[criterion status exit_code expected executed assertions failed skipped source_sha256]
        differing = saved.is_a?(Hash) && current.is_a?(Hash) ? keys.select { |key| saved[key] != current[key] } : ["malformed"]
        errors << "V01_INDEPENDENT_REPLAY_MISMATCH:#{saved.is_a?(Hash) ? saved['criterion'] : 'malformed'}:#{differing.join(',')}" unless differing.empty?
      end
    end
    errors << "V01_REPLAY_REQUIRED" unless replay
    { "status" => errors.empty? ? "PASSED" : "REJECTED", "errors" => errors,
      "expected_components" => CRITERIA.length, "observed_components" => names.compact.uniq.length,
      "expected_tests" => expected_total, "observed_tests" => observed_total }
  end

  def retained_report_matches?(component, stdout)
    criterion = component["criterion"]
    if criterion == "collision_refusal"
      count = stdout.scan(/^\s*(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\s*$/).last
      return false unless count
      return component["expected"] == count[0].to_i && component["executed"] == count[0].to_i - count[4].to_i &&
        component["assertions"] == count[1].to_i && component["failed"] == count[2].to_i + count[3].to_i &&
        component["skipped"] == count[4].to_i && component["exit_code"] == 0
    end
    report = JSON.parse(stdout)
    suite = Array(report["suites"]).find { |entry| entry.is_a?(Hash) && entry["name"] == SUITE_NAMES.fetch(criterion) }
    suite && report["target"] == "full-spec" && report["status"] == "TESTED" && report["complete"] == true &&
      suite["status"] == "TESTED" && component["exit_code"] == 0 &&
      %w[expected executed assertions failed skipped].all? { |key| suite[key] == component[key] } &&
      suite["test_manifest_digest"] == component["source_sha256"]
  rescue StandardError
    false
  end

  def capture(root: File.expand_path("..", __dir__))
    components = capture_components(root)
    digests = components.map { |component| component["source_sha256"] }.compact
    summary = {
      "schema" => 1, "kind" => "task_evidence_summary", "item_id" => "V01",
      "command" => "ruby tools/verify_v01_capture.rb --capture",
      "components" => components,
      "source_sha256" => Digest::SHA256.hexdigest(JSON.generate(digests)),
      "obligations" => { "expected" => CRITERIA.length,
                         "observed" => components.count { |item| item["status"] == "TESTED" } },
      "test_counts" => %w[expected executed assertions failed skipped].to_h do |key|
        [key, components.sum { |item| item[key] }]
      end
    }
    summary["independent_check"] = verify(summary, root: root)
    summary["status"] = summary.dig("independent_check", "status") == "PASSED" ? "CAPTURED_UNREVIEWED" : "INCOMPLETE"
    summary["complete"] = summary["status"] == "CAPTURED_UNREVIEWED"
    summary["approved"] = false
    summary["plan_state_effect"] = "NONE"
    summary["authoritative"] = false
    summary["capture_output_scope"] = "informational redacted capture; raw report bytes are omitted"
    summary
  end

  # Captured process output is retained in memory for independent semantic
  # replay, but the CLI only emits hashes and normalized counts. Raw output can
  # contain host paths, environment details, or other local data.
  def public_summary(value)
    case value
    when Hash
      value.each_with_object({}) do |(key, child), result|
        next if key.to_s.end_with?("_bytes_base64")
        result[key] = public_summary(child)
      end
    when Array
      value.map { |child| public_summary(child) }
    else
      value
    end
  end

  def capture_components(root)
    commands = {
      "gem_build_and_install" => [RbConfig.ruby, "bin/acceptance", "--suite", "package", "--target", "full-spec"],
      "input_unchanged" => [RbConfig.ruby, "bin/acceptance", "--suite", "t01", "--target", "full-spec"],
      "rails_startup" => [RbConfig.ruby, "bin/acceptance", "--suite", "t12", "--target", "full-spec"],
      "collision_refusal" => [RbConfig.ruby, "-I", "lib", "test/v01_acceptance_test.rb"]
    }
    commands.map do |criterion, argv|
      stdout, stderr, process = Open3.capture3({ "RUBYVOW_RUBY" => RbConfig.ruby }, *argv, chdir: root)
      count = stdout.to_s.scan(/^\s*(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\s*$/).last
      report = criterion == "collision_refusal" ? nil : JSON.parse(stdout)
      suite = report && Array(report["suites"]).first
      expected = count ? count[0].to_i : suite&.fetch("expected", 0).to_i
      executed = count ? [count[0].to_i - count[4].to_i, 0].max : suite&.fetch("executed", 0).to_i
      failures = count ? count[2].to_i + count[3].to_i : suite&.fetch("failed", 1).to_i
      skipped = count ? count[4].to_i : suite&.fetch("skipped", 1).to_i
      source = if suite
                 suite["test_manifest_digest"]
               else
                 entries = %w[test/v01_acceptance_test.rb lib/rubyvow/cli.rb lib/rubyvow/dependency_closure.rb].map do |relative|
                   { "source_path" => relative, "digest" => Digest::SHA256.file(File.join(root, relative)).hexdigest }
                 end
                 Digest::SHA256.hexdigest(JSON.generate(entries))
               end
      { "criterion" => criterion, "status" => process.success? && expected.positive? && expected == executed && failures.zero? && skipped.zero? ? "TESTED" : "REFUTED",
        "exit_code" => process.exitstatus || 128, "expected" => expected, "executed" => executed,
        "assertions" => count ? count[1].to_i : suite&.fetch("assertions", 0).to_i,
        "failed" => failures, "skipped" => skipped, "source_sha256" => source,
        "report_sha256" => Digest::SHA256.hexdigest(stdout.to_s + stderr.to_s),
        "report_bytes_base64" => Base64.strict_encode64(stdout.to_s + stderr.to_s),
        "stdout_bytes_base64" => Base64.strict_encode64(stdout.to_s),
        "stderr_bytes_base64" => Base64.strict_encode64(stderr.to_s) }
    end
  end

  def run(argv = ARGV)
    input = nil
    do_capture = false
    OptionParser.new do |o|
      o.on("--input PATH") { |v| input = v }
      o.on("--capture") { do_capture = true }
    end.parse!(argv)
    raise ArgumentError, "choose --capture or --input PATH" unless do_capture ^ !input.nil?
    if do_capture
      summary = capture
      puts JSON.generate(public_summary(summary))
      summary["complete"] ? 0 : 1
    else
      raise ArgumentError, "--input must be a file" unless File.file?(input)
      summary = JSON.parse(File.read(input), allow_duplicate_key: false)
      result = verify(summary)
      puts JSON.generate(public_summary(result))
      result["status"] == "PASSED" ? 0 : 1
    end
  rescue StandardError => error
    puts JSON.generate("status" => "REJECTED", "errors" => [error.class.name])
    1
  end
end

exit RubyVowV01CaptureChecker.run if $PROGRAM_NAME == __FILE__
