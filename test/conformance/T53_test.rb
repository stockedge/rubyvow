# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "stringio"
require "fileutils"
require_relative "../../lib/rubyvow/acceptance"
require_relative "../../lib/rubyvow/cli"
require_relative "../../lib/rubyvow/consumers"
require_relative "../../lib/rubyvow/evidence"

class T53AtomicAcceptancePublicationTest < Minitest::Test
  def test_atomic_write_replaces_complete_output
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      File.write(path, "old complete report\n")
      RubyVow::Acceptance.atomic_write(path, "new complete report\n")
      assert_equal "new complete report\n", File.read(path)
      refute File.exist?(path + ".lock")
      assert_empty Dir.glob(File.join(dir, ".final.json.tmp-*"))
    end
  end

  def test_schema3_consumer_rejects_source_mutated_during_isolated_replay
    Dir.mktmpdir("rubyvow-t53-input-race") do |dir|
      source = File.join(dir, "policy.rbv")
      File.write(source, "# rubyvow: 1\nverified def run(value: Integer) -> Integer\nrequires true\nensures result == value\nvalue\nend\n")
      report = schema3_unknown_report(source)
      singleton = RubyVow::EvidenceChecker.singleton_class
      original = singleton.instance_method(:verify_isolated)
      singleton.define_method(:verify_isolated) do |_path, _report, **_options|
        File.write(source, File.binread(source) + "# concurrent mutation\n")
        { valid: true, decision: "UNKNOWN", errors: [], expected_targets: [], expected_obligations: [], checked_keys: [] }
      end
      result = RubyVow::Consumers.verify_source_report(source, report)
      refute result.fetch("valid")
      assert_equal "REJECTED", result.dig("report", "replay_result")
      assert_includes result.fetch("errors"), "SCHEMA3_INPUT_CHANGED_DURING_REPLAY"
    ensure
      singleton.define_method(:verify_isolated, original) if singleton && original
    end
  end

  def test_schema3_identity_rejects_same_count_proof_reference_swap
    Dir.mktmpdir("rubyvow-t53-proof-refs") do |dir|
      source = File.join(dir, "policy.rbv")
      File.write(source, "# rubyvow: 1\n")
      report = schema3_unknown_report(source)
      report["obligations"] << { "id" => "T53Policy#run:ensures:2", "status" => "UNKNOWN", "artifact_digest" => "b" * 64 }
      report["expected_keys"] << "T53Policy#run:ensures:2"
      report["proof_ref"] << { "obligation_id" => "T53Policy#run:ensures:2", "artifact_digest" => "b" * 64 }
      report["proof_ref"][0] = { "obligation_id" => "T53Policy#run:ensures:2", "artifact_digest" => "b" * 64 }
      errors = RubyVow::Consumers.schema3_identity_errors(report)
      assert_includes errors, "SCHEMA3_PROOF_REFS_MISMATCH"
    end
  end

  def test_evidence_replay_rechecks_every_snapshotted_byte_before_success
    Dir.mktmpdir("rubyvow-t53-replay-race") do |dir|
      input = File.join(dir, "evidence.json")
      source = File.join(dir, "policy.rbv")
      report = File.join(dir, "checker.json")
      File.write(input, "original evidence")
      File.write(source, "original source")
      File.write(report, "original report")
      input_digest = Digest::SHA256.file(input).hexdigest
      snapshots = [source, report].to_h { |path| [path, Digest::SHA256.file(path).hexdigest] }
      assert RubyVow::Evidence.validate_replay_snapshots!(input, input_digest, snapshots)
      File.write(report, "concurrent report replacement")
      error = assert_raises(RuntimeError) do
        RubyVow::Evidence.validate_replay_snapshots!(input, input_digest, snapshots)
      end
      assert_match(/changed during replay/, error.message)
    end
  end

  def test_counterexample_replay_requires_exact_typed_result
    source = "# rubyvow: 1\nclass T53Policy\nverified def self.run(x: Integer) -> Integer\nrequires true\nensures result >= 0\nx\nend\nend"
    Dir.mktmpdir("rubyvow-t53-counterexample") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, source)
      report = refuted_report(path, { "x" => -1, "result" => -1 })
      replay = RubyVow::EvidenceChecker.verify(path, report)
      assert replay.fetch(:valid), replay.fetch(:errors).inspect
      assert_equal "REFUTED", replay.fetch(:decision)

      report.fetch("obligations").first.fetch("counterexample")["result"] = -1.0
      float_result = RubyVow::EvidenceChecker.verify(path, report)
      refute float_result.fetch(:valid)
      assert_includes float_result.fetch(:errors), "COUNTEREXAMPLE_REPLAY_FAILED:T53Policy.run:ensures:1"

      report = refuted_report(path, { "x" => -1, "result" => -2 })
      wrong_value = RubyVow::EvidenceChecker.verify(path, report)
      refute wrong_value.fetch(:valid)
      assert_includes wrong_value.fetch(:errors), "COUNTEREXAMPLE_REPLAY_FAILED:T53Policy.run:ensures:1"
    end
  end

  def test_counterexample_replay_fails_closed_on_unsupported_boolean_and_parenthesized_forms
    sources = [
      "# rubyvow: 1\nclass T53Policy\nverified def self.run(x: Integer) -> Integer\nrequires nil || true\nensures result >= 0\nx\nend\nend",
      "# rubyvow: 1\nclass T53Policy\nverified def self.run(x: Integer) -> Integer\nrequires !nil\nensures result >= 0\nx\nend\nend",
      "# rubyvow: 1\nclass T53Policy\nverified def self.run(x: Integer) -> Integer\nrequires true\nensures result >= 0\n(x; x)\nend\nend"
    ]
    Dir.mktmpdir("rubyvow-t53-unsupported-counterexample") do |dir|
      sources.each_with_index do |source, index|
        path = File.join(dir, "policy#{index}.rbv")
        File.write(path, source)
        replay = RubyVow::EvidenceChecker.verify(path, refuted_report(path, { "x" => -1, "result" => -1 }))
        refute replay.fetch(:valid)
        assert replay.fetch(:errors).any? { |error| error.start_with?("COUNTEREXAMPLE_REPLAY_FAILED:") }
      end
    end
  end

  def test_concurrent_writer_lock_preserves_existing_output
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      lock = path + ".lock"
      File.write(path, "previous report\n")
      File.write(lock, "another process owns this lock")
      error = assert_raises(RuntimeError) { RubyVow::Acceptance.atomic_write(path, "candidate report\n") }
      assert_match(/concurrent writer/, error.message)
      assert_equal "previous report\n", File.read(path)
      assert File.exist?(lock)
    end
  end

  def test_interrupted_rename_leaves_prior_output_and_cleans_temp
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      File.write(path, "previous report\n")
      singleton = File.singleton_class
      original_rename = singleton.instance_method(:rename)
      singleton.define_method(:rename) { |_source, _destination| raise IOError, "injected publication interruption" }
      begin
        assert_raises(IOError) { RubyVow::Acceptance.atomic_write(path, "partial candidate\n") }
      ensure
        singleton.define_method(:rename, original_rename)
      end
      assert_equal "previous report\n", File.read(path)
      refute File.exist?(path + ".lock")
      assert_empty Dir.glob(File.join(dir, ".final.json.tmp-*"))
    end
  end

  def test_verified_build_refuses_an_output_locked_by_another_publisher
    Dir.mktmpdir("rubyvow-t53-build-lock") do |dir|
      evidence = File.join(dir, "evidence.json")
      manifest = File.join(dir, "manifest.json")
      output = File.join(dir, "verified")
      lock = output + ".lock"
      File.write(evidence, "{}")
      File.write(manifest, JSON.generate(schema: 1, artifact_kind: "release_source",
        source_manifest: [], generated_artifacts: []))
      File.write(lock, "owned by another process")
      stdout = StringIO.new
      old = $stdout
      $stdout = stdout
      code = RubyVow::CLI.run(["build", "--verified", "--evidence", evidence,
        "--manifest", manifest, "--output", output, "--format", "json"])
      report = JSON.parse(stdout.string)
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      assert_equal "BUILD_OUTPUT_LOCKED", report.dig("errors", 0, "code")
      assert File.exist?(lock)
      refute File.exist?(output)
      assert_empty Dir.glob(output + ".stage-*")
    ensure
      $stdout = old
    end
  end

  def test_verified_build_rejects_evidence_mutated_during_initial_check
    with_valid_dependency_closure do |evidence, _manifest, calls|
      File.write(evidence, "{\"changed\":true}")
    end
  end

  def test_verified_build_rechecks_approval_before_atomic_promotion
    calls = with_dependency_closure_revalidation do |calls|
      calls[:count] += 1
      calls[:count] == 1 ? valid_closure : { status: "REJECTED", valid: false, digest: "b" * 64,
        errors: [{ code: "TRUSTED_CHECKER_APPROVAL_INVALID", message: "test-only invalidated approval" }] }
    end
    assert_includes calls.fetch(:result).dig("errors", 0, "reason_codes"), "TRUSTED_CHECKER_APPROVAL_INVALID"
  end

  def test_repeat_valid_closure_with_reissued_approval_keeps_same_publication_material
    first = RubyVow::CLI.stringify_keys(valid_closure).merge("digest" => "a" * 64, "dependency_closure" => %w[base target],
      "checker_approval" => { "approval_file_sha256" => "1" * 64 })
    refreshed = RubyVow::CLI.stringify_keys(valid_closure).merge("digest" => "b" * 64, "dependency_closure" => %w[base target],
      "checker_approval" => { "approval_file_sha256" => "2" * 64 })

    assert_equal "VALID", first.fetch("status")
    assert_equal "VALID", refreshed.fetch("status")
    assert_equal RubyVow::CLI.publication_material(first), RubyVow::CLI.publication_material(refreshed)
  end

  def test_verified_build_succeeds_when_pristine_repeat_check_has_same_closure_identity
    Dir.mktmpdir("rubyvow-t53-repeat-success") do |dir|
      evidence = File.join(dir, "evidence.json")
      manifest = File.join(dir, "manifest.json")
      output = File.join(dir, "verified")
      File.write(evidence, "{}")
      File.write(manifest, JSON.generate(schema: 1, artifact_kind: "release_source",
        source_manifest: [], generated_artifacts: []))
      calls = []
      closure = RubyVow::CLI.stringify_keys(valid_closure).merge("digest" => "a" * 64,
        "dependency_closure" => ["base", "target"])
      singleton = RubyVow::DependencyClosure.singleton_class
      original = singleton.instance_method(:check)
      singleton.define_method(:check) do |report:, manifest:|
        calls << [JSON.generate(report), JSON.generate(manifest)]
        if calls.length == 1
          report["run_id"] = "checker-side-mutation"
          manifest["targets"] = ["checker-side-mutation"]
        end
        closure
      end
      stdout = StringIO.new
      old = $stdout
      $stdout = stdout
      code = RubyVow::CLI.run(["build", "--verified", "--evidence", evidence,
        "--manifest", manifest, "--output", output, "--format", "json"])
      result = JSON.parse(stdout.string)
      assert_equal 0, code, result.inspect
      assert_equal "VERIFIED_BUILD_STAGED", result.fetch("status")
      assert_equal 2, calls.length
      assert_equal calls.first, calls.last
      assert File.directory?(output)
      refute File.exist?(output + ".lock")
    ensure
      $stdout = old if old
      singleton.define_method(:check, original) if singleton && original
    end
  end

  def test_verified_build_rechecks_input_bytes_after_second_closure_check
    calls = with_dependency_closure_revalidation do |state|
      state[:count] += 1
      File.write(state.fetch(:evidence), "{\"changed_during_replay\":true}") if state[:count] == 2
      valid_closure
    end
    assert_equal 2, calls.fetch(:count)
  end

  def test_verified_build_rejects_lost_lock_after_second_closure_check
    calls = with_dependency_closure_revalidation do |state|
      state[:count] += 1
      File.delete(state.fetch(:output) + ".lock") if state[:count] == 2
      valid_closure
    end
    assert_equal 2, calls.fetch(:count)
  end

  def test_verified_build_rejects_modified_stage_after_second_closure_check
    calls = with_dependency_closure_revalidation do |state|
      state[:count] += 1
      if state[:count] == 2
        stage = Dir.glob(state.fetch(:output) + ".stage-*").fetch(0)
        File.write(File.join(stage, "unexpected"), "tampered")
      end
      valid_closure
    end
    assert_equal 2, calls.fetch(:count)
  end

  def test_unsupported_suite_publication_cannot_become_proved
    Dir.mktmpdir("rubyvow-t53") do |dir|
      prior_quint = ENV["RUBYVOW_QUINT"]
      ENV["RUBYVOW_QUINT"] = File.join(dir, "missing-quint")
      path = File.join(dir, "final.json")
      File.write(path, JSON.generate(schema: 3, status: "PROVED", run_id: "stale-success"))
      old = $stdout
      $stdout = StringIO.new
      code = RubyVow::Acceptance.run(["--suite", "end-to-end", "--output", path])
      report = JSON.parse(File.read(path))
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      refute_equal "PROVED", report.fetch("status")
      assert_equal "UNSUPPORTED", report.fetch("suites").fetch(0).fetch("status")
    ensure
      $stdout = old
      ENV["RUBYVOW_QUINT"] = prior_quint
    end
  end

  def test_default_all_uses_full_scope_without_product_version_and_base_profile_stays_available
    previous = RubyVow::Acceptance.method(:run_test_suite)
    previous_supported = RubyVow::Acceptance.method(:supported_suite?)
    RubyVow::Acceptance.define_singleton_method(:run_test_suite) do |name|
      { name: name, status: "PROVED", expected: 1, executed: 1, failed: 0, skipped: 0 }
    end
    RubyVow::Acceptance.define_singleton_method(:supported_suite?) { |_name| true }
    output = StringIO.new
    old_stdout = $stdout
    $stdout = output
    assert_equal 0, RubyVow::Acceptance.run([])
    full = JSON.parse(output.string)
    assert_equal RubyVow::Acceptance::SUITES.sort, full.fetch("suites").map { |suite| suite.fetch("name") }.sort
    assert_equal "full-spec", full.fetch("target")

    output = StringIO.new
    $stdout = output
    RubyVow::Acceptance.define_singleton_method(:run_test_suite) do |name|
      { name: name, status: "TESTED", expected: 1, executed: 1, failed: 0, skipped: 0 }
    end
    assert_equal 0, RubyVow::Acceptance.run(["--profile", "base", "--all"])
    base = JSON.parse(output.string)
    assert_equal "base", base.fetch("profile")
    assert_equal RubyVow::Acceptance::BASE_SUITES.sort, base.fetch("suites").map { |suite| suite.fetch("name") }.sort
    assert_equal "full-spec", base.fetch("target")
  ensure
    $stdout = old_stdout if old_stdout
    RubyVow::Acceptance.define_singleton_method(:run_test_suite, previous) if previous
    RubyVow::Acceptance.define_singleton_method(:supported_suite?, previous_supported) if previous_supported
  end

  def test_unknown_legacy_target_is_rejected
    old_stdout = $stdout
    output = StringIO.new
    $stdout = output
    assert_equal 2, RubyVow::Acceptance.run(["--target", "future-version"])
    report = JSON.parse(output.string)
    assert_equal "ERROR", report.fetch("status")
    assert_match(/unknown target compatibility value/, report.dig("errors", 0, "message"))
  ensure
    $stdout = old_stdout if old_stdout
  end

  private

  def schema3_unknown_report(source)
    id = "T53Policy#run:ensures:1"
    digest = Digest::SHA256.file(source).hexdigest
    {
      "schema" => 3, "run_id" => "a" * 24, "status" => "UNKNOWN", "target" => ["T53Policy#run"],
      "policy_digest" => digest, "input_manifest" => [{ "path" => File.expand_path(source), "digest" => digest }],
      "expected_keys" => [id], "checked_keys" => [], "goal_digest" => "c" * 64,
      "environment_digest" => RubyVow::Core.environment_digest, "checker_digest" => RubyVow::Core.checker_digest,
      "proof_ref" => [{ "obligation_id" => id, "artifact_digest" => nil }], "replay_result" => "not_applicable",
      "tcb" => ["T53 test checker"], "reason_codes" => [], "complete" => false, "independent_checker" => false,
      "obligations" => [{ "id" => id, "status" => "UNKNOWN", "artifact_digest" => nil }]
    }
  end

  def refuted_report(path, counterexample)
    expected = RubyVow::EvidenceChecker.expected_from_source(path)
    obligations = expected.fetch(:obligations).map do |item|
      { "id" => item.fetch("id"), "claim" => "requires -> #{item.fetch('claim')}",
        "status" => "REFUTED", "scope" => item.fetch("scope"), "requested_scope" => item.fetch("requested_scope"),
        "basis" => nil, "axioms" => [], "dependency_ids" => [], "source_digest" => expected.fetch(:digest),
        "assurance" => "independently_replayed_counterexample", "counterexample" => counterexample }
    end
    { "schema" => 2, "status" => "REFUTED", "target" => obligations.map { |item| item.fetch("id").split(":ensures:", 2).first }.uniq,
      "policy_digest" => expected.fetch(:digest), "obligations" => obligations,
      "expected_keys" => obligations.map { |item| item.fetch("id") }, "checked_keys" => obligations.map { |item| item.fetch("id") } }
  end

  def valid_closure
    { status: "VALID", valid: true, digest: "a" * 64, generated_artifacts: [] }
  end

  def with_valid_dependency_closure
    with_dependency_closure_revalidation do |calls|
      calls[:count] += 1
      yield(calls.fetch(:evidence), calls.fetch(:manifest), calls) if calls[:count] == 1
      valid_closure
    end
  end

  def with_dependency_closure_revalidation
    Dir.mktmpdir("rubyvow-t53-build-recheck") do |dir|
      evidence = File.join(dir, "evidence.json")
      manifest = File.join(dir, "manifest.json")
      output = File.join(dir, "verified")
      File.write(evidence, "{}")
      File.write(manifest, JSON.generate(schema: 1, artifact_kind: "release_source",
        source_manifest: [], generated_artifacts: []))
      calls = { count: 0, evidence: evidence, manifest: manifest, output: output }
      singleton = RubyVow::DependencyClosure.singleton_class
      original = singleton.instance_method(:check)
      singleton.define_method(:check) do |report:, manifest:|
        yield calls
      end
      stdout = StringIO.new
      old = $stdout
      $stdout = stdout
      code = RubyVow::CLI.run(["build", "--verified", "--evidence", evidence,
        "--manifest", manifest, "--output", output, "--format", "json"])
      result = JSON.parse(stdout.string)
      assert_equal 3, code
      assert_equal "UNKNOWN", result.fetch("status")
      assert_equal "BUILD_PUBLICATION_INVALIDATED", result.dig("errors", 0, "code")
      refute File.exist?(output)
      refute File.exist?(output + ".lock")
      assert_empty Dir.glob(output + ".stage-*")
      calls[:result] = result
      calls
    ensure
      $stdout = old if old
      singleton.define_method(:check, original) if singleton && original
    end
  end
end
