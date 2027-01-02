# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "fileutils"
require "stringio"
require_relative "../lib/rubyvow/cli"
require_relative "../tools/verify_v01_capture"
require_relative "../work/collect-evidence"

class V01AcceptanceTest < Minitest::Test
  def test_independent_capture_checker_accepts_only_complete_bound_component_counts
    components = RubyVowV01CaptureChecker::CRITERIA.map do |criterion|
      stdout = if criterion == "collision_refusal"
                 "2 runs, 3 assertions, 0 failures, 0 errors, 0 skips\n"
               else
                 suite = { "name" => { "gem_build_and_install" => "package", "input_unchanged" => "t01",
                                      "rails_startup" => "t12" }.fetch(criterion),
                           "status" => "TESTED", "expected" => 2, "executed" => 2,
                           "assertions" => 3, "failed" => 0, "skipped" => 0,
                           "test_manifest_digest" => "a" * 64 }
                 JSON.generate("target" => "full-spec", "status" => "TESTED", "complete" => true,
                   "suites" => [suite])
               end
      stderr = ""
      bytes = stdout + stderr
      { "criterion" => criterion, "status" => "TESTED", "exit_code" => 0,
        "expected" => 2, "executed" => 2, "failed" => 0, "skipped" => 0,
        "assertions" => 3, "source_sha256" => "a" * 64,
        "report_sha256" => Digest::SHA256.hexdigest(bytes),
        "report_bytes_base64" => Base64.strict_encode64(bytes),
        "stdout_bytes_base64" => Base64.strict_encode64(stdout),
        "stderr_bytes_base64" => Base64.strict_encode64(stderr) }
    end
    summary = { "schema" => 1, "item_id" => "V01", "components" => components,
      "source_sha256" => Digest::SHA256.hexdigest(JSON.generate(components.map { |item| item["source_sha256"] })),
      "obligations" => { "expected" => 4, "observed" => 4 },
      "test_counts" => { "expected" => 8, "executed" => 8, "assertions" => 12, "failed" => 0, "skipped" => 0 } }
    fixture_result = RubyVowV01CaptureChecker.verify(summary, replay: false)
    assert_equal "REJECTED", fixture_result.fetch("status")
    assert_includes fixture_result.fetch("errors"), "V01_REPLAY_REQUIRED"
    redacted_summary = RubyVowV01CaptureChecker.public_summary(summary)
    redacted_result = RubyVowV01CaptureChecker.verify(redacted_summary, replay: false)
    assert_includes redacted_result.fetch("errors"), "V01_RETAINED_REPORT_BYTES_REQUIRED"
    original_capture_components = RubyVowV01CaptureChecker.method(:capture_components)
    begin
      RubyVowV01CaptureChecker.define_singleton_method(:capture_components) do |_root|
        redacted_summary.fetch("components")
      end
      replayed_redacted = RubyVowV01CaptureChecker.verify(redacted_summary, root: ".", replay: true)
      assert_equal "REJECTED", replayed_redacted.fetch("status")
      assert_includes replayed_redacted.fetch("errors"), "V01_RETAINED_REPORT_BYTES_REQUIRED"
    ensure
      RubyVowV01CaptureChecker.define_singleton_method(:capture_components, original_capture_components)
    end

    forged = Marshal.load(Marshal.dump(summary))
    forged["independent_check"] = { "status" => "PASSED" }
    forged["components"][0]["executed"] = 0
    result = RubyVowV01CaptureChecker.verify(forged, replay: false)
    assert_equal "REJECTED", result.fetch("status")
    assert_includes result.fetch("errors"), "V01_COMPONENT_COUNTS"

    fake_digest = Marshal.load(Marshal.dump(summary))
    fake_digest["components"][0]["report_sha256"] = "b" * 64
    assert_includes RubyVowV01CaptureChecker.verify(fake_digest, replay: false).fetch("errors"), "V01_REPORT_DIGEST"

    substituted_report = Marshal.load(Marshal.dump(summary))
    unrelated = "unrelated output with recomputed digest\n"
    substituted_report["components"][0]["stdout_bytes_base64"] = Base64.strict_encode64(unrelated)
    substituted_report["components"][0]["report_bytes_base64"] = Base64.strict_encode64(unrelated)
    substituted_report["components"][0]["report_sha256"] = Digest::SHA256.hexdigest(unrelated)
    assert_includes RubyVowV01CaptureChecker.verify(substituted_report, replay: false).fetch("errors"), "V01_REPORT_SEMANTICS"

    bad_totals = Marshal.load(Marshal.dump(summary))
    bad_totals["test_counts"]["assertions"] += 1
    assert_includes RubyVowV01CaptureChecker.verify(bad_totals, replay: false).fetch("errors"), "V01_TEST_TOTALS"

    malformed = Marshal.load(Marshal.dump(summary))
    malformed["components"][0] = nil
    assert_includes RubyVowV01CaptureChecker.verify(malformed, replay: false).fetch("errors"), "V01_COMPONENT_MALFORMED"

    duplicate = Marshal.load(Marshal.dump(summary))
    duplicate["components"][1]["criterion"] = duplicate["components"][0]["criterion"]
    assert_includes RubyVowV01CaptureChecker.verify(duplicate, replay: false).fetch("errors"), "V01_COMPONENT_SET"
  end

  def test_verified_build_refuses_a_preexisting_output_path
    Dir.mktmpdir("rubyvow-v01-collision") do |root|
      evidence = File.join(root, "evidence.json")
      manifest = File.join(root, "manifest.json")
      output = File.join(root, "existing-output")
      File.write(evidence, "{}\n")
      File.write(manifest, "{}\n")
      File.write(output, "preserve me")

      checker = RubyVow::DependencyClosure.method(:check)
      RubyVow::DependencyClosure.define_singleton_method(:check) do |**_arguments|
        { status: "VALID", valid: true, generated_artifacts: [] }
      end
      stdout, = capture_io do
        @exit_code = RubyVow::CLI.build_verified({ verified: true, evidence: evidence,
          manifest: manifest, output: output, format: "json" })
      end

      assert_equal 2, @exit_code
      assert_equal "BUILD_OUTPUT_EXISTS", JSON.parse(stdout).dig("errors", 0, "code")
      assert_equal "preserve me", File.read(output)
    ensure
      RubyVow::DependencyClosure.define_singleton_method(:check, checker) if checker
    end
  end

  def test_capture_cli_redacts_raw_reports_and_never_replaces_plan_or_evidence
    Dir.mktmpdir("rubyvow-v01-capture") do |root|
      FileUtils.mkdir_p(File.join(root, "work", "evidence"))
      plan_path = File.join(root, "work", "plan.json")
      evidence_path = File.join(root, "work", "evidence", "V01.json")
      ledger_path = File.join(root, "WORK_LEDGER.md")
      old_evidence = "previous reviewed evidence must remain byte-identical\n"
      old_plan = {
        "items" => [{ "id" => "V01", "state" => "VERIFYING", "command" => "old command",
          "evidence" => { "path" => "work/evidence/V01.json", "sha256" => "a" * 64,
            "approval" => "previous-approval-marker" } }]
      }
      File.write(plan_path, JSON.generate(old_plan))
      File.binwrite(evidence_path, old_evidence)
      File.write(ledger_path, "ledger marker\n")
      original_plan = File.binread(plan_path)
      original_ledger = File.binread(ledger_path)
      original_capture3 = Open3.method(:capture3)
      original_verify = RubyVowV01CaptureChecker.method(:verify)
      local_path = "C:/private/workspace/sentinel-output-path"
      fake_status = Struct.new(:exitstatus) do
        def success? = exitstatus.zero?
      end
      Open3.define_singleton_method(:capture3) do |*_arguments, **_options|
        command = _arguments.last(6).join(" ")
        if command.include?("test/v01_acceptance_test.rb")
          ["1 runs, 2 assertions, 0 failures, 0 errors, 0 skips\n", local_path, fake_status.new(0)]
        else
          suite = %w[package t01 t12].find { |name| command.include?(name) }
          report = { "target" => "full-spec", "status" => "TESTED", "complete" => true,
            "suites" => [{ "name" => suite, "status" => "TESTED", "expected" => 1, "executed" => 1,
              "assertions" => 2, "failed" => 0, "skipped" => 0, "test_manifest_digest" => "b" * 64 }] }
          [JSON.generate(report), local_path, fake_status.new(0)]
        end
      end
      RubyVowV01CaptureChecker.define_singleton_method(:verify) do |_summary, root:, replay: true|
        { "status" => "PASSED", "errors" => [], "replay" => replay }
      end

      result = RubyVowEvidenceAudit.capture("V01", root: root)
      output = JSON.generate(result)
      assert_equal "CAPTURED_UNREVIEWED", result.fetch("status")
      assert_equal true, result.fetch("complete")
      assert_equal "VERIFYING", result.fetch("plan_state_preserved")
      assert_equal false, result.fetch("evidence_written")
      assert_equal false, result.fetch("ledger_written")
      assert_equal true, result.fetch("old_evidence_preserved")
      refute_includes output, local_path
      refute_includes output, "bytes_base64"
      assert_equal original_plan, File.binread(plan_path)
      assert_equal old_evidence, File.binread(evidence_path)
      assert_equal original_ledger, File.binread(ledger_path)
    ensure
      Open3.define_singleton_method(:capture3, original_capture3) if original_capture3
      RubyVowV01CaptureChecker.define_singleton_method(:verify, original_verify) if original_verify
    end
  end

  def test_public_capture_cli_strips_retained_process_bytes
    secret_path = "C:/private/workspace/secret"
    raw = Base64.strict_encode64("suite failure detail #{secret_path}")
    original_capture = RubyVowV01CaptureChecker.method(:capture)
    RubyVowV01CaptureChecker.define_singleton_method(:capture) do
      { "status" => "CAPTURED_UNREVIEWED", "complete" => true, "approved" => false,
        "authoritative" => false,
        "capture_output_scope" => "informational redacted capture; raw report bytes are omitted",
        "components" => [{ "stdout_bytes_base64" => raw, "report_bytes_base64" => raw,
          "report_sha256" => Digest::SHA256.hexdigest(Base64.strict_decode64(raw)) }] }
    end
    original_stdout = $stdout
    output = StringIO.new
    $stdout = output
    assert_equal 0, RubyVowV01CaptureChecker.run(["--capture"])
    rendered = output.string
    refute_includes rendered, secret_path
    refute_includes rendered, raw
    refute_includes rendered, "bytes_base64"
    assert_includes rendered, "CAPTURED_UNREVIEWED"
    assert_includes rendered, '"authoritative":false'
  ensure
    $stdout = original_stdout if original_stdout
    RubyVowV01CaptureChecker.define_singleton_method(:capture, original_capture) if original_capture
  end
end
