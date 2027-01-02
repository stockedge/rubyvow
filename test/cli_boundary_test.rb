# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rubyvow/cli"
require "json"
require "stringio"

class RubyVowCliBoundaryTest < Minitest::Test
  def with_cli(result)
    core = RubyVow::Core
    original_check = core.method(:check)
    core.define_singleton_method(:check) { |_path, **_options| result }
    begin
      out = StringIO.new
      old = $stdout
      $stdout = out
      code = RubyVow::CLI.run(["verify", __FILE__, "--format", "json"])
      [code, JSON.parse(out.string)]
    ensure
      $stdout = old
      core.define_singleton_method(:check, original_check)
    end
  end

  def test_empty_obligation_set_is_unknown
    code, json = with_cli({ "schema" => 3, "status" => "PROVED", "obligations" => [] })
    assert_equal 3, code
    assert_equal [], json["obligations"]
  end

  def test_solver_success_without_kernel_evidence_is_not_proved
    obligation = { "id" => "o1", "claim" => "x >= 0", "status" => "PROVED", "scope" => "ir", "backend" => "smt", "assurance" => "solver_valid", "basis" => "producer", "source_digest" => "abc", "spec_digest" => "def", "assumptions" => [] }
    code, = with_cli({ "schema" => 3, "status" => "PROVED", "obligations" => [obligation] })
    assert_equal 3, code
  end

  def test_refuted_has_exit_one
    obligation = { "id" => "o1", "claim" => "x >= 0", "status" => "REFUTED", "scope" => "ir", "backend" => "cruby", "assurance" => "independently_replayed_counterexample", "basis" => "counterexample", "source_digest" => "abc", "spec_digest" => "def", "counterexample" => { "x" => -1 } }
    assert_equal 3, RubyVow::CLI.adjudicate({ "schema" => 3, "status" => "REFUTED", "obligations" => [obligation] })
    assert_equal 1, RubyVow::CLI.adjudicate({ "schema" => 3, "status" => "REFUTED", "replay_result" => "REFUTED", "obligations" => [obligation] })
  end

  def test_real_cli_prefers_input_error_to_confirmed_refutation
    obligation = { "id" => "o1", "claim" => "x >= 0", "status" => "REFUTED",
      "assurance" => "independently_replayed_counterexample", "counterexample" => { "x" => -1 } }
    code, report = with_cli({ "status" => "REFUTED", "replay_result" => "REFUTED",
      "errors" => [{ "code" => "SOURCE_INPUT_INVALID" }], "obligations" => [obligation] })
    assert_equal 2, code
    assert_equal "ERROR", report.fetch("status")
  end

  def test_real_cli_prefers_internal_conflict_to_input_error_and_refutation
    obligation = { "id" => "o1", "claim" => "x >= 0", "status" => "REFUTED",
      "assurance" => "independently_replayed_counterexample", "counterexample" => { "x" => -1 } }
    code, report = with_cli({ "status" => "REFUTED", "replay_result" => "REFUTED",
      "errors" => [{ "code" => "SOLVER_REPLAY_CONFLICT" }], "obligations" => [obligation] })
    assert_equal 4, code
    assert_equal "ERROR", report.fetch("status")
  end

  def test_real_cli_integrity_conflict_precedes_top_level_input_error
    obligation = { "id" => "o1", "claim" => "x >= 0", "status" => "UNKNOWN",
      "reason_codes" => ["SOLVER_REPLAY_CONFLICT"] }
    quarantine = RubyVow::Verification::Quarantine
    original_record = quarantine.method(:record)
    original_plan = quarantine.method(:plan_recovery)
    quarantine.define_singleton_method(:record) { |**_options| true }
    quarantine.define_singleton_method(:plan_recovery) { |**_options| { "status" => "PLANNED" } }
    code, report = with_cli({ "status" => "UNKNOWN", "errors" => [{ "code" => "SOURCE_INPUT_INVALID" }],
      "obligations" => [obligation] })
    assert_equal 4, code
    assert_equal "ERROR", report.fetch("status")
    assert_equal "QUARANTINED", report.dig("quarantine", "status")
  ensure
    quarantine.define_singleton_method(:record, original_record) if original_record
    quarantine.define_singleton_method(:plan_recovery, original_plan) if original_plan
  end

  def test_real_cli_integrity_state_and_invalid_refutation_precede_input_error
    impossible = { "id" => "bad-state", "status" => "CHECKED" }
    code, report = with_cli({ "status" => "UNKNOWN", "errors" => [{ "code" => "SOURCE_INPUT_INVALID" }],
      "obligations" => [impossible] })
    assert_equal 4, code
    assert_equal "ERROR", report.fetch("status")

    malformed = { "id" => "bad-refutation", "status" => "REFUTED",
      "assurance" => "producer_claim", "counterexample" => { "x" => -1 } }
    code, report = with_cli({ "status" => "REFUTED", "replay_result" => "REFUTED",
      "errors" => [{ "code" => "SOURCE_INPUT_INVALID" }], "obligations" => [malformed] })
    assert_equal 4, code
    assert_equal "ERROR", report.fetch("status")
  end

  def test_multi_status_adjudication_uses_refutation_before_unknown
    refuted = { "id" => "bad", "status" => "REFUTED",
      "assurance" => "independently_replayed_counterexample", "counterexample" => { "x" => -1 } }
    unknown = { "id" => "open", "status" => "UNKNOWN" }
    code, report = with_cli({ "status" => "REFUTED", "replay_result" => "REFUTED",
      "obligations" => [unknown, refuted] })
    assert_equal 1, code
    assert_equal "REFUTED", report.fetch("status")
  end

  def test_invalid_command_and_option_still_emit_single_json_object_when_requested
    [
      ["not-a-command", "--format", "json"],
      ["check", "--not-supported", "--format", "json"],
      ["check", "--not-supported", "--format=json"],
      ["--format", "json"],
      ["--format=json"]
    ].each do |argv|
      out = StringIO.new
      old = $stdout
      $stdout = out
      code = RubyVow::CLI.run(argv)
      assert_equal 2, code
      assert_equal 1, out.string.lines.length
      assert_equal "ERROR", JSON.parse(out.string).fetch("status")
    ensure
      $stdout = old
    end
  end

  def test_malformed_refutation_is_rejected
    obligation = { "id" => "o1", "claim" => "x >= 0", "status" => "REFUTED", "scope" => "ir", "backend" => "cruby", "assurance" => "independently_replayed_counterexample", "basis" => "counterexample", "source_digest" => "abc", "spec_digest" => "def", "counterexample" => "x=-1" }
    assert_equal 4, RubyVow::CLI.adjudicate({ "schema" => 3, "status" => "REFUTED", "obligations" => [obligation] })
  end

  def test_missing_required_evidence_fields_is_unknown
    code, = with_cli({ "schema" => 3, "status" => "PROVED", "obligations" => [{ "id" => "o1", "status" => "PROVED" }] })
    assert_equal 3, code
  end

  def test_unknown_status_cannot_replay_as_final_evidence
    require_relative "../lib/rubyvow/evidence"
    require "tempfile"
    doc = { schema: 3, run_id: "test-run", target: "2.0", status: "UNKNOWN", complete: false, suites: [], source_digest: "x", plan_digest: "y" }
    Tempfile.create(["rubyvow", ".json"]) do |f|
      f.write(JSON.generate(doc)); f.flush
      oldout = $stdout; sink = StringIO.new; $stdout = sink
      code = RubyVow::Evidence.replay(["--input", f.path, "--clean"])
      assert_equal 3, code
      assert_equal "REJECTED", JSON.parse(sink.string)["status"]
    ensure
      $stdout = oldout
    end
  end

  def test_producer_cannot_promote_tested_suite_to_final_proof
    require_relative "../lib/rubyvow/evidence"
    require "tempfile"
    sha = "a" * 64
    doc = { schema: 3, run_id: "test-run", target: "2.0", status: "PROVED", complete: true,
      independent_checker: true, source_digest: sha, plan_digest: sha,
      suites: [{ status: "TESTED", independent_checker: false, exit_code: 0, expected: 1, executed: 1, evidence_digest: sha, command: "test" }] }
    Tempfile.create(["rubyvow", ".json"]) do |f|
      f.write(JSON.generate(doc)); f.flush
      oldout = $stdout; sink = StringIO.new; $stdout = sink
      code = RubyVow::Evidence.replay(["--input", f.path, "--clean"])
      assert_equal 3, code
      assert_equal "REJECTED", JSON.parse(sink.string)["status"]
    ensure
      $stdout = oldout
    end
  end

  def test_ledger_rejects_done_without_machine_checked_evidence
    require_relative "../lib/rubyvow/ledger"
    items = plan_items
    items.first["state"] = "DONE"
    error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(items) }
    assert_match(/without evidence/, error.message)
  end

  def test_ledger_rejects_duplicate_ids
    require_relative "../lib/rubyvow/ledger"
    items = plan_items
    items[1]["id"] = "V00"
    error = assert_raises(RuntimeError) { RubyVow::Ledger.validate!(items) }
    assert_match(/duplicate/, error.message)
  end

  def test_independent_checker_matches_source_targets_and_claims
    require_relative "../lib/rubyvow/evidence_checker"
    path = File.expand_path("withdraw.rbv", __dir__)
    expected = RubyVow::EvidenceChecker.expected_from_source(path)
    obligations = expected[:obligations].map do |o|
      { "id" => o["id"], "claim" => "requires -> #{o['claim']}", "status" => "UNKNOWN", "source_digest" => expected[:digest] }
    end
    report = { "target" => expected[:obligations].map { |o| o["target"] }.uniq, "policy_digest" => expected[:digest],
      "expected_keys" => obligations.map { |o| o["id"] }, "checked_keys" => [], "obligations" => obligations }
    assert RubyVow::EvidenceChecker.verify(path, report)[:valid]
  end

  def test_independent_checker_rejects_omitted_duplicate_and_altered_claim
    require_relative "../lib/rubyvow/evidence_checker"
    path = File.expand_path("withdraw.rbv", __dir__)
    expected = RubyVow::EvidenceChecker.expected_from_source(path)
    obligations = expected[:obligations].map do |o|
      { "id" => o["id"], "claim" => "requires -> #{o['claim']}", "status" => "UNKNOWN", "source_digest" => expected[:digest] }
    end
    obligations[0]["claim"] = "requires -> result == 0"
    obligations[1]["id"] = obligations[0]["id"]
    report = { "target" => ["AccountMath.other"], "policy_digest" => expected[:digest],
      "expected_keys" => expected[:obligations].map { |o| o["id"] }, "checked_keys" => [], "obligations" => obligations }
    result = RubyVow::EvidenceChecker.verify(path, report)
    refute result[:valid]
    assert_includes result[:errors], "TARGET_SET_MISMATCH"
    assert_includes result[:errors], "OBLIGATION_DUPLICATE"
    assert result[:errors].any? { |e| e.start_with?("CLAIM_MISMATCH:") }
    assert_includes result[:errors], "OBLIGATION_COVERAGE_MISMATCH"
  end

  def test_evidence_replay_rejects_source_digest_tampering
    require_relative "../lib/rubyvow/evidence"
    require "tmpdir"
    Dir.mktmpdir("rubyvow-replay") do |dir|
      source = File.join(dir, "source.rbv")
      report_path = File.join(dir, "report.json")
      input = File.join(dir, "final.json")
      File.write(source, "# rubyvow: 1\n")
      File.write(report_path, "{}\n")
      report_digest = Digest::SHA256.file(report_path).hexdigest
      repository_manifest = RubyVow::Acceptance.source_inventory
      repository_manifest_digest = RubyVow::Acceptance.source_inventory_digest(repository_manifest)
      fake_suites = RubyVow::Acceptance::SUITES.map do |name|
        { name: name, status: "PROVED", independent_checker: true, exit_code: 0, expected: 1, executed: 1, evidence_digest: "a" * 64, command: "test" }
      end
      assurance = RubyVow::Acceptance.final_report_assurance
      doc = { schema: 3, run_id: "tamper", target: "2.0", status: "PROVED", complete: true,
        independent_checker: true, source_digest: "x", plan_digest: "y", suites: fake_suites,
        repository_manifest: repository_manifest, repository_manifest_digest: repository_manifest_digest,
        sources: [], final_report_assurance: assurance,
        final_report_assurance_digest: RubyVow::Acceptance.final_report_assurance_digest(assurance) }
      File.write(input, JSON.generate(doc))
      oldout = $stdout; sink = StringIO.new; $stdout = sink
      code = RubyVow::Evidence.replay(["--input", input])
      assert_equal 3, code
      assert_match(/source digest mismatch/, JSON.parse(sink.string).dig("errors", 0, "message"))
    ensure
      $stdout = oldout
    end
  end

  def test_acceptance_does_not_count_skipped_tests_as_tested
    require_relative "../lib/rubyvow/acceptance"
    status = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(0)
    stdout = "1 runs, 2 assertions, 0 failures, 0 errors, 1 skips"
    result = RubyVow::Acceptance.summarize_outputs("cli", ["test/cli_boundary_test.rb"], [[stdout, "", status]])
    assert_equal "REFUTED", result[:status]
    assert_equal 1, result[:expected]
    assert_equal 0, result[:executed]
    assert_equal 1, result[:unexecuted_tests]
    assert_equal 1, result[:skipped]
  end

  def test_acceptance_does_not_count_crashed_process_as_tested
    require_relative "../lib/rubyvow/acceptance"
    status = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(2)
    result = RubyVow::Acceptance.summarize_outputs("cli", ["test/cli_boundary_test.rb"], [["boot error", "", status]])
    assert_equal "REFUTED", result[:status]
    assert_equal 0, result[:expected]
    assert_equal 0, result[:executed]
    assert_equal 1, result[:failed]
  end

  def test_acceptance_counts_a_reported_error_once_even_when_process_exits_nonzero
    require_relative "../lib/rubyvow/acceptance"
    status = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(1)
    stdout = "1 runs, 2 assertions, 0 failures, 1 errors, 0 skips"
    result = RubyVow::Acceptance.summarize_outputs("cli", ["test/cli_boundary_test.rb"], [[stdout, "", status]])
    assert_equal 1, result[:failed]
    assert_equal "REFUTED", result[:status]
  end

  def test_acceptance_counts_crash_without_minitest_summary_once
    require_relative "../lib/rubyvow/acceptance"
    status = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(2)
    result = RubyVow::Acceptance.summarize_outputs("cli", ["test/cli_boundary_test.rb"], [["boot error", "", status]])
    assert_equal 1, result[:failed]
    assert_equal "REFUTED", result[:status]
  end

  def test_acceptance_counts_missing_summary_as_failure
    require_relative "../lib/rubyvow/acceptance"
    status = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(0)
    result = RubyVow::Acceptance.summarize_outputs("cli", ["test/cli_boundary_test.rb"], [["no test output", "", status]])
    assert_equal 1, result[:failed]
    assert_equal "REFUTED", result[:status]
  end

  def plan_items
    (0..42).map { |n| { "id" => format("V%02d", n), "state" => "TODO", "command" => "run", "independent_check" => "review", "depends_on" => [], "evidence" => nil } } +
      (1..54).map { |n| { "id" => format("T%02d", n), "state" => "TODO", "command" => "run", "independent_check" => "review", "depends_on" => [], "evidence" => nil } }
  end
end
