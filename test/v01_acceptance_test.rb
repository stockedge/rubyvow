# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "fileutils"
require_relative "../lib/rubyvow/cli"
require_relative "../tools/verify_v01_capture"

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
end
