# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "stringio"
require "rbconfig"
require_relative "../../lib/rubyvow/evidence"
require_relative "../../lib/rubyvow/core"
require_relative "../../lib/rubyvow/cli"
require_relative "../../lib/rubyvow/verification/process_runner"

class T20EvidenceFormatTest < Minitest::Test
  def test_broken_json_is_nonzero_and_machine_readable
    Dir.mktmpdir("rubyvow-t20") do |dir|
      path = File.join(dir, "bad.json")
      File.write(path, "{not json")
      output = StringIO.new
      old = $stdout
      $stdout = output
      code = RubyVow::Evidence.replay(["--input", path, "--clean"])
      report = JSON.parse(output.string)
      assert_equal 3, code
      assert_equal "REJECTED", report["status"]
      assert_equal "JSON_INVALID", report.dig("errors", 0, "code")
    ensure
      $stdout = old
    end
  end

  def test_duplicate_json_object_keys_are_rejected
    Dir.mktmpdir("rubyvow-t20-duplicate-json") do |dir|
      path = File.join(dir, "duplicate.json")
      File.write(path, '{"schema":3,"schema":3}')
      output = StringIO.new
      old = $stdout
      $stdout = output
      code = RubyVow::Evidence.replay(["--input", path, "--clean"])
      report = JSON.parse(output.string)
      assert_equal 3, code
      assert_equal "JSON_DUPLICATE_KEY", report.dig("errors", 0, "code")
    ensure
      $stdout = old
    end
  end

  def test_missing_and_duplicated_suite_rows_are_rejected
    names = RubyVow::Acceptance::SUITES
    base = names.map { |name| { "name" => name, "status" => "UNSUPPORTED", "expected" => nil, "executed" => 0, "failed" => 0, "skipped" => 1 } }
    omitted = replay_doc(base.reject { |row| row["name"] == names.first }, clean: true)
    duplicated = replay_doc(base + [base.first.dup], clean: true)
    assert_match(/suite inventory mismatch|missing evidence fields/, omitted.fetch(:message))
    assert_match(/duplicate suite entries/, duplicated.fetch(:message))
  end

  def test_v37_v38_aliases_replay_through_single_canonical_suite_rows
    suites = RubyVow::Acceptance::SUITES
    assert_equal 1, suites.count("t49")
    assert_equal 1, suites.count("t50")
    refute_includes suites, "v37"
    refute_includes suites, "v38"
    assert_equal "t49", RubyVow::Acceptance.canonical_suite_name("v37")
    assert_equal "t50", RubyVow::Acceptance.canonical_suite_name("v38")
    assert_equal suites.length, suites.uniq.length
  end

  def test_base_profile_accepts_six_named_suites_with_full_spec_scope
    suites = RubyVow::Acceptance::BASE_SUITES.map do |name|
      { "name" => name, "status" => "TESTED", "expected" => 1, "executed" => 1, "failed" => 0, "skipped" => 0 }
    end
    result = replay_doc(suites, profile: "base")
    refute_match(/suite inventory mismatch/, result.fetch(:message))
    assert_equal 3, result.fetch(:code)
  end

  def test_nested_clean_replay_is_rejected_before_starting_suite
    suites = RubyVow::Acceptance::SUITES.map do |name|
      { "name" => name, "status" => "UNSUPPORTED", "expected" => nil, "executed" => 0, "failed" => 0, "skipped" => 1 }
    end
    prior = ENV["RUBYVOW_REPLAY_ACTIVE"]
    ENV["RUBYVOW_REPLAY_ACTIVE"] = "1"
    result = replay_doc(suites, clean: true)
    assert_match(/nested clean replay is forbidden/, result.fetch(:message))
  ensure
    prior ? ENV["RUBYVOW_REPLAY_ACTIVE"] = prior : ENV.delete("RUBYVOW_REPLAY_ACTIVE")
  end

  def test_unknown_suite_status_is_rejected
    suites = RubyVow::Acceptance::SUITES.map do |name|
      { "name" => name, "status" => "UNSUPPORTED", "expected" => nil, "executed" => 0, "failed" => 0, "skipped" => 1 }
    end
    suites.first["status"] = "TESTD"
    result = replay_doc(suites, clean: true)
    assert_match(/unknown suite status/, result.fetch(:message))
  end

  def test_timeout_is_unknown_and_never_a_success
    result = RubyVow::Verification::ProcessRunner.run([RbConfig.ruby, "-e", "sleep 2"], timeout_seconds: 0.01)
    assert_equal true, result[:timeout]
    assert_nil result[:status]
  end

  def test_replay_failure_diagnostics_keep_only_relative_test_location
    result = RubyVow::Evidence.sanitized_failure_diagnostics(
      failed: 1,
      output: "1) Failure:\nT39#test_issue [C:/Users/private-user/work/rubyvow/test/conformance/T39_test.rb:42]:\nsecret assertion value\n"
    )

    assert_equal [{ "kind" => "failure", "code" => "ASSERTION_FAILURE", "file" => "test/conformance/T39_test.rb", "line" => 42 }], result
    refute_includes JSON.generate(result), "private-user"
    refute_includes JSON.generate(result), "secret assertion value"
  end

  def test_replay_failure_diagnostics_have_a_safe_fallback
    result = RubyVow::Evidence.sanitized_failure_diagnostics(failed: 1, output: "failure contains secrets")

    assert_equal [{ "kind" => "unclassified", "code" => "ASSERTION_FAILURE" }], result
  end

  def test_replay_failure_diagnostics_classify_safe_process_failures
    {
      "failed to allocate memory for buffer" => "RESOURCE_EXHAUSTED",
      "process timed out after deadline" => "SUITE_TIMEOUT",
      "LEAN_KERNEL_REJECTED: theorem was rejected" => "KERNEL_REJECTED",
      "Permission denied while opening a file" => "ASSERTION_FAILURE"
    }.each do |message, code|
      result = RubyVow::Evidence.sanitized_failure_diagnostics(failed: 1, error: message)
      assert_equal code, result.fetch(0).fetch("code")
      refute_includes JSON.generate(result), message
    end
  end

  def test_nested_t35_failure_blocks_keep_distinct_causes_and_locations
    output = <<~OUTPUT
      1) Failure:
      T35BridgeMatrixTest#test_memory_path [C:/src/rubyvow/test/verification/t35_bridge_matrix_test.rb:73]:
      Lean kernel rejected the generated proof: failed to allocate memory for buffer
      timeout_seconds=90

      2) Error:
      FullKProofTest#test_kernel_rejection [C:/src/rubyvow/test/named/full_k_proof_test.rb:304]:
      LEAN_KERNEL_REJECTED: theorem type was rejected
      Permission denied is not proof of kernel rejection
    OUTPUT
    result = RubyVow::Evidence.sanitized_failure_diagnostics(failed: 2, output: output)

    assert_equal [
      { "kind" => "failure", "code" => "RESOURCE_EXHAUSTED", "file" => "test/verification/t35_bridge_matrix_test.rb", "line" => 73 },
      { "kind" => "error", "code" => "KERNEL_REJECTED", "file" => "test/named/full_k_proof_test.rb", "line" => 304 }
    ], result
    refute_includes JSON.generate(result), "failed to allocate"
    refute_includes JSON.generate(result), "Permission denied"
  end

  def test_empty_target_is_an_input_error
    Dir.mktmpdir("rubyvow-t20-empty") do |dir|
      path = File.join(dir, "ordinary.rb")
      File.write(path, "puts 'ordinary'\n")
      output = StringIO.new
      old = $stdout
      $stdout = output
      code = RubyVow::CLI.run(["check", path, "--format", "json"])
      report = JSON.parse(output.string)
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      assert_includes report.fetch("reason_codes"), "NO_VERIFIED_TARGET"
    ensure
      $stdout = old
    end
  end

  def test_claimed_complete_report_without_source_inventory_is_rejected
    suites = RubyVow::Acceptance::SUITES.map do |name|
      passed_suite(name)
    end
    result = replay_doc(suites, status: "PROVED", complete: true, independent_checker: true)
    assert_match(/trusted source manifest is missing/, result.fetch(:message))
  end

  def test_omitted_source_report_is_rejected_against_manifest
    suites = RubyVow::Acceptance::SUITES.map do |name|
      passed_suite(name)
    end
    manifest = RubyVow::Acceptance.source_inventory
    normalized = manifest.sort_by { |entry| entry["source_path"] }
    digest = Digest::SHA256.hexdigest(JSON.generate(normalized))
    provided = normalized[0...-1].map do |entry|
      { "source_path" => entry["source_path"], "source_digest" => entry["digest"],
        "report_path" => "missing-report.json", "report_digest" => "c" * 64 }
    end
    result = replay_doc(suites, status: "PROVED", complete: true, independent_checker: true,
      source_manifest: manifest, source_manifest_digest: digest, sources: provided)
    assert_match(/does not match trusted manifest/, result.fetch(:message))
  end

  def test_incomplete_report_rejects_source_and_plan_digest_tampering
    base = RubyVow::Acceptance::SUITES.map do |name|
      { "name" => name, "status" => "UNSUPPORTED", "expected" => nil, "executed" => 0, "failed" => 0, "skipped" => 1 }
    end
    inventory = RubyVow::Acceptance.source_inventory
    inventory_digest = Digest::SHA256.hexdigest(JSON.generate(inventory.sort_by { |entry| entry["source_path"] }))
    source_bad = replay_doc(base, source_digest: "0" * 64, repository_manifest: inventory, repository_manifest_digest: inventory_digest)
    plan_bad = replay_doc(base, plan_digest: "0" * 64, repository_manifest: inventory, repository_manifest_digest: inventory_digest)
    assert_match(/source digest mismatch/, source_bad.fetch(:message))
    assert_match(/plan digest mismatch/, plan_bad.fetch(:message))
  end

  def test_incomplete_report_rejects_execution_log_tampering
    suites = RubyVow::Acceptance::SUITES.map { |name| passed_suite(name) }
    suites.first["output"] = "forged successful output\n"
    inventory = RubyVow::Acceptance.source_inventory
    result = replay_doc(suites, repository_manifest: inventory,
      repository_manifest_digest: Digest::SHA256.hexdigest(JSON.generate(inventory.sort_by { |entry| entry["source_path"] })))
    assert_match(/execution log digest mismatch/, result.fetch(:message))
  end

  def test_altered_manifest_cannot_forge_a_complete_inventory
    suites = RubyVow::Acceptance::SUITES.map { |name| passed_suite(name) }
    manifest = RubyVow::Acceptance.source_inventory
    manifest.first["digest"] = "f" * 64
    digest = Digest::SHA256.hexdigest(JSON.generate(manifest.sort_by { |entry| entry["source_path"] }))
    result = replay_doc(suites, repository_manifest: manifest, repository_manifest_digest: digest)
    assert_match(/source inventory does not match current checkout/, result.fetch(:message))
  end

  def test_changed_contract_fixture_is_in_repository_digest
    Dir.mktmpdir("rubyvow-repository-inventory") do |dir|
      FileUtils.mkdir_p(File.join(dir, "work"))
      FileUtils.mkdir_p(File.join(dir, "test", "fixtures"))
      File.write(File.join(dir, "work", "plan.json"), "{}\n")
      contract = File.join(dir, "test", "fixtures", "contract.rbv")
      File.write(contract, "ensures result == 1\n")
      before = RubyVow::Acceptance.source_inventory(root: dir)
      File.write(contract, "ensures result == 2\n")
      after = RubyVow::Acceptance.source_inventory(root: dir)
      refute_equal RubyVow::Acceptance.source_inventory_digest(before), RubyVow::Acceptance.source_inventory_digest(after)
    end
  end

  def test_temporary_external_copies_are_not_in_checkout_digest
    before = RubyVow::Acceptance.source_inventory_digest
    Dir.mktmpdir("rubyvow-outside-checkout") do |dir|
      File.write(File.join(dir, "copied-contract.rbv"), "ensures result == 100\n")
      assert File.file?(File.join(dir, "copied-contract.rbv"))
      assert_equal before, RubyVow::Acceptance.source_inventory_digest
    end
  end

  def test_generated_evidence_copy_is_not_in_source_inventory
    Dir.mktmpdir("rubyvow-generated-evidence") do |dir|
      FileUtils.mkdir_p(File.join(dir, "work"))
      FileUtils.mkdir_p(File.join(dir, "test", "conformance"))
      File.write(File.join(dir, "work", "plan.json"), "{}\n")
      File.write(File.join(dir, "test", "conformance", "T01.evidence.json"), "{}\n")
      inventory = RubyVow::Acceptance.source_inventory(root: dir)
      refute inventory.any? { |entry| entry["source_path"].end_with?("T01.evidence.json") }
    end
  end

  def test_v41_checker_report_requires_matching_goal_and_key_coverage
    Dir.mktmpdir("rubyvow-v41") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, <<~RBV)
        # rubyvow: 1
        class V41Policy
          verified def self.value() -> Integer
            pure
            ensures result == 7
            7
          end
        end
      RBV
      expected = RubyVow::EvidenceChecker.expected_from_source(path)
      ids = expected[:obligations].map { |item| item["id"] }
      goal_material = { "targets" => expected[:obligations].map do |item|
          item["id"].sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, "")
        end.uniq.sort,
        "goals" => expected[:obligations].map { |item| { "id" => item["id"], "claim" => "requires -> #{item['claim']}" } }.sort_by { |item| item["id"] } }
      artifact = "c" * 64
      report = { "run_id" => "a" * 24,
        "target" => expected[:obligations].map { |item| item["target"] }.uniq,
        "status" => "PROVED", "complete" => true, "independent_checker" => true,
        "verification_backend" => "lean", "policy_digest" => expected[:digest],
        "input_manifest" => [{ "path" => path, "digest" => expected[:digest] }],
        "expected_keys" => ids, "checked_keys" => ids,
        "goal_digest" => Digest::SHA256.hexdigest(JSON.generate(goal_material)),
        "environment_digest" => RubyVow::Core.environment_digest, "checker_digest" => RubyVow::Core.checker_digest,
        "proof_ref" => ids.map { |id| { "obligation_id" => id, "artifact_digest" => artifact } },
        "replay_result" => "PROVED", "tcb" => ["Prism parser", "RubyVow source lowering", "Z3 executable",
          "CRuby parser correspondence", "Lean kernel"], "reason_codes" => [],
        "obligations" => ids.map { |id| { "id" => id, "artifact_digest" => artifact,
          "target" => expected[:obligations].find { |item| item["id"] == id }.fetch("target"),
          "status" => "PROVED", "backend" => "lean", "assurance" => "kernel_checked",
          "basis" => "independent_checker", "reason_codes" => [], "assumptions" => [],
          "trusted_components" => ["Lean kernel"], "dependency_ids" => [] } } }
      assert RubyVow::Evidence.validate_v41_report!(report, path)
      report["checked_keys"] = []
      error = assert_raises(RuntimeError) { RubyVow::Evidence.validate_v41_report!(report, path) }
      assert_match(/expected\/checked key coverage mismatch/, error.message)
      report["checked_keys"] = ids
      report["goal_digest"] = "d" * 64
      error = assert_raises(RuntimeError) { RubyVow::Evidence.validate_v41_report!(report, path) }
      assert_match(/goal digest mismatch/, error.message)
      report["goal_digest"] = Digest::SHA256.hexdigest(JSON.generate(goal_material))
      report["proof_ref"][0]["artifact_digest"] = "e" * 64
      error = assert_raises(RuntimeError) { RubyVow::Evidence.validate_v41_report!(report, path) }
      assert_match(/proof reference digest mismatch/, error.message)
    end
  end

  private

  def passed_suite(name)
    row = { "name" => name, "status" => "PROVED", "independent_checker" => true,
      "exit_code" => 0, "expected" => 1, "executed" => 1, "failed" => 0, "skipped" => 0,
      "command" => "fixed", "output" => "1 runs, 1 assertions, 0 failures, 0 errors, 0 skips\n", "error" => "",
      "test_manifest_digest" => "b" * 64 }
    row["evidence_digest"] = Digest::SHA256.hexdigest(row["output"] + row["error"])
    log = { command: row["command"], output: row["output"], error: row["error"], exit_code: row["exit_code"],
      expected: row["expected"], executed: row["executed"], failed: row["failed"], skipped: row["skipped"] }
    row["execution_log_digest"] = Digest::SHA256.hexdigest(JSON.generate(log))
    row
  end

  def replay_doc(suites, status: "UNKNOWN", complete: false, independent_checker: false, clean: false, profile: nil,
                 source_manifest: nil, source_manifest_digest: nil, sources: nil,
                 repository_manifest: nil, repository_manifest_digest: nil,
                 source_digest: nil,
                 plan_digest: RubyVow::Acceptance.plan_digest)
    Dir.mktmpdir("rubyvow-t20") do |dir|
      path = File.join(dir, "evidence.json")
      repository_manifest ||= RubyVow::Acceptance.source_inventory
      repository_manifest_digest ||= Digest::SHA256.hexdigest(JSON.generate(repository_manifest.sort_by { |entry| entry["source_path"] }))
      source_digest ||= RubyVow::Acceptance.source_inventory_digest
      assurance = RubyVow::Acceptance.final_report_assurance
      doc = { schema: 3, run_id: "fixture-run", target: "full-spec", status: status, complete: complete,
        independent_checker: independent_checker,
        source_digest: source_digest, repository_manifest: repository_manifest,
        repository_manifest_digest: repository_manifest_digest, plan_digest: plan_digest, suites: suites,
        final_report_assurance: assurance,
        final_report_assurance_digest: RubyVow::Acceptance.final_report_assurance_digest(assurance) }
      doc[:profile] = profile if profile
      doc[:source_manifest] = source_manifest if source_manifest
      doc[:source_manifest_digest] = source_manifest_digest if source_manifest_digest
      doc[:sources] = sources if sources
      File.write(path, JSON.generate(doc))
      output = StringIO.new
      old = $stdout
      $stdout = output
      argv = ["--input", path]
      argv << "--clean" if clean
      code = RubyVow::Evidence.replay(argv)
      report = JSON.parse(output.string)
      { code: code, message: report.dig("errors", 0, "message") || report["reason_codes"]&.join(",") }
    ensure
      $stdout = old
    end
  end
end
