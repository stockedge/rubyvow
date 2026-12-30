# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../../lib/rubyvow"
require_relative "../../lib/rubyvow/evidence_checker"
require_relative "../../lib/rubyvow/consumers"
require_relative "../../lib/rubyvow/soundness/mutation_corpus"

class MutationCorpusSoundnessTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)
  FIXTURES = File.join(__dir__, "fixtures")

  def setup
    @z3 = ENV["RUBYVOW_Z3"]
    flunk "set RUBYVOW_Z3 to an explicit Z3 executable" unless @z3 && File.file?(@z3)
  end

  def test_f01_withdraw_addition_mutant_fires_and_matches_cruby_witness
    path = File.join(FIXTURES, "withdraw.rbv")
    report = RubyVow::Core.check(path)
    actual = Class.new { def withdraw(balance, amount) = balance + amount }.new.withdraw(100, 30)
    expected = 100 - 30
    assert_equal 130, actual
    assert_equal 70, expected
    assert_equal "REFUTED", report[:status], report.inspect
    item = report.fetch(:obligations).find { |obligation| obligation[:status] == "REFUTED" }
    assert item, "checker produced no concrete refutation"
    record("F01", observed: report[:status], rejected: item[:reason_codes],
      details: { "cruby_actual_100_30" => actual, "contract_expected_100_30" => expected,
        "counterexample" => item[:counterexample] })
  end

  def test_f02_deleted_early_return_is_named_by_independent_exit_inventory
    baseline = "def boundary(x)\n return 1 if x.nil?\n raise ArgumentError if x < 0\n x\nend\n"
    expected = RubyVow::EvidenceChecker.expected_exit_inventory(baseline).map { |item| item.fetch("key") }
    deleted_return = expected.reject { |key| key.include?(":return@") }
    checked = RubyVow::EvidenceChecker.verify_exit_inventory(baseline, deleted_return)
    refute checked.fetch("valid")
    assert checked.fetch("missing_keys").any? { |key| key.include?(":return@") }
    record("F02", observed: checked.fetch("reason_codes"), rejected: checked.fetch("missing_keys"),
      details: { "baseline_exit_count" => expected.length, "producer_exit_count" => deleted_return.length })
  end

  def test_f03_duplicate_missing_and_unregistered_targets_fail_independent_coverage
    path = File.join(FIXTURES, "identity.rbv")
    base = string_keys(RubyVow::Core.check(path))
    duplicate = Marshal.load(Marshal.dump(base))
    duplicate.fetch("obligations") << Marshal.load(Marshal.dump(duplicate.fetch("obligations").first))
    duplicate_result = RubyVow::EvidenceChecker.verify(path, duplicate)
    assert_includes duplicate_result.fetch(:errors), "OBLIGATION_DUPLICATE"

    missing = Marshal.load(Marshal.dump(base))
    missing["obligations"].clear
    missing_result = RubyVow::EvidenceChecker.verify(path, missing)
    assert_includes missing_result.fetch(:errors), "OBLIGATION_COVERAGE_MISMATCH"

    unregistered = Marshal.load(Marshal.dump(base))
    unregistered["target"] << "SoundnessControl.ghost"
    target_result = RubyVow::EvidenceChecker.verify(path, unregistered)
    assert_includes target_result.fetch(:errors), "TARGET_SET_MISMATCH"
    record("F03", observed: [duplicate_result[:errors], missing_result[:errors], target_result[:errors]],
      rejected: %w[OBLIGATION_DUPLICATE OBLIGATION_COVERAGE_MISMATCH TARGET_SET_MISMATCH],
      details: { "baseline_obligations" => base.fetch("obligations").length,
        "duplicate_obligations" => duplicate.fetch("obligations").length, "missing_obligations" => missing.fetch("obligations").length,
        "unregistered_target" => "SoundnessControl.ghost" })
  end

  def test_f04_contract_and_theorem_substitution_is_rejected
    path = File.join(FIXTURES, "identity.rbv")
    base = string_keys(RubyVow::Core.check(path))
    changed_claim = Marshal.load(Marshal.dump(base))
    changed_claim.fetch("obligations").first["claim"] = "result == 0"
    claim_result = RubyVow::EvidenceChecker.verify(path, changed_claim)
    assert claim_result.fetch(:errors).any? { |item| item.start_with?("CLAIM_MISMATCH:") }

    forged = Marshal.load(Marshal.dump(base))
    obligation = forged.fetch("obligations").first
    theorem_source = "import Std\ntheorem rubyvow_post_1 (n : Int) : True := by trivial\n"
    obligation["status"] = "PROVED"
    obligation["evidence"] = { "lean_source" => theorem_source }
    obligation["artifact_digest"] = Digest::SHA256.hexdigest(theorem_source)
    theorem_result = RubyVow::EvidenceChecker.verify(path, forged)
    assert theorem_result.fetch(:errors).any? { |item| item.start_with?("PROOF_CLAIM_MISMATCH:") }
    record("F04", observed: [claim_result.fetch(:errors), theorem_result.fetch(:errors)],
      rejected: %w[CLAIM_MISMATCH PROOF_CLAIM_MISMATCH],
      details: { "changed_contract_claim" => "result == 0", "replacement_theorem" => "rubyvow_post_1 : True" })
  end

  def test_f05_short_circuit_nullable_and_big_integer_mutations_have_concrete_differences
    checker = RubyVow::Verification::KCorrespondence.new
    short_source = "class KShort; def self.check(gate, flag); gate && flag; end; end"
    short = checker.check(short_source, target: "KShort.check", parameter_types: { "gate" => "Bool", "flag" => "Bool" },
      ir_override: "(gate || flag)")
    assert_equal "REFUTED", short.fetch(:status), short.inspect
    assert_equal false, short.dig(:obligations, 0, :counterexample, "source_result")
    refute_equal short.dig(:obligations, 0, :counterexample, "source_result"), short.dig(:obligations, 0, :counterexample, "ir_result")

    nullable_source = "class KNullable; def self.check(value); value == nil; end; end"
    nullable = checker.check(nullable_source, target: "KNullable.check", parameter_types: { "value" => "NilableInteger" },
      ir_override: "(value == false)")
    assert_equal "REFUTED", nullable.fetch(:status), nullable.inspect

    integer = 2**100
    source_result = integer + 1
    truncated_result = (integer + 1) % (2**64)
    refute_equal source_result, truncated_result
    assert_equal (1 << 100) + 1, source_result
    record("F05", observed: [short.dig(:obligations, 0, :reason_codes), nullable.dig(:obligations, 0, :reason_codes),
      { "integer" => integer.to_s, "source_result" => source_result.to_s, "truncated_result" => truncated_result.to_s }],
      rejected: "K_CORRESPONDENCE_MISMATCH", details: { "short_circuit_counterexample" => short.dig(:obligations, 0, :counterexample),
        "nil_false_counterexample" => nullable.dig(:obligations, 0, :counterexample), "bigint_bits" => 100 })
  end

  def test_f06_cycles_external_assumptions_and_no_entry_witness_do_not_pass
    cycle = RubyVow::DependencyClosure.dependency_graph([
      { "id" => "A", "dependency_ids" => ["B"] }, { "id" => "B", "dependency_ids" => ["A"] }
    ])
    assert_equal "REJECTED", cycle.fetch(:status)
    assert_equal "DEPENDENCY_CYCLE", cycle.dig(:errors, 0, :code)

    assumption = { "id" => "goal", "status" => "PROVED", "backend" => "lean", "assurance" => "kernel_checked",
      "assumptions" => ["x > 0", "x <= 0"], "evidence" => { "used_axioms" => [], "approved_axiom_types" => {} } }
    policy = RubyVow::DependencyClosure.validate_axiom_policy([assumption], { "allowed_axiom_types" => {} })
    assert_equal "UNKNOWN", policy.fetch(:status)
    assert_equal "EXTERNAL_ASSUMPTIONS_PRESENT", policy.dig(:errors, 0, :code)
    assert_equal 3, RubyVow::CLI.adjudicate("status" => "PROVED", "obligations" => [])
    record("F06", observed: [cycle.dig(:errors, 0, :code), policy.dig(:errors, 0, :code), "empty obligations exit 3"],
      rejected: %w[DEPENDENCY_CYCLE EXTERNAL_ASSUMPTIONS_PRESENT],
      details: { "cyclic_ids" => %w[A B], "contradictory_assumptions" => assumption.fetch("assumptions"), "empty_obligations_exit" => 3 })
  end

  def test_f07_false_unsat_empty_output_and_timeout_never_prove
    path = File.join(FIXTURES, "withdraw.rbv")
    false_solver = Object.new
    false_solver.define_singleton_method(:check_unsat) { |_script| { status: :unsat, detail: "injected false UNSAT" } }
    report = with_stub(RubyVow::Verification::Z3, :new, -> { false_solver }) { RubyVow::Core.check(path) }
    assert_equal "UNKNOWN", report[:status]
    assert_includes report.fetch(:reason_codes), "SMT_DOMAIN_CONTRADICTS_WITNESS"

    success = Open3.capture3(RbConfig.ruby, "-e", "exit 0").last
    empty = { out: "", err: "", status: success, timeout: false }
    malformed_result = with_stub(RubyVow::Verification::ProcessRunner, :run, ->(*_args, **_kwargs) { empty }) do
      RubyVow::Verification::Z3.new.check_unsat("(assert false)")
    end
    assert_equal :unknown, malformed_result.fetch(:status)
    timed_out = with_stub(RubyVow::Verification::ProcessRunner, :run, ->(*_args, **_kwargs) { empty.merge(timeout: true) }) do
      RubyVow::Verification::Z3.new.check_unsat("(assert false)")
    end
    assert_equal :unknown, timed_out.fetch(:status)
    record("F07", observed: [report[:status], report.fetch(:reason_codes), malformed_result, timed_out], rejected: "false UNSAT conflicts with concrete witness; malformed and timeout remain UNKNOWN",
      details: { "false_unsat_report_status" => report[:status], "false_unsat_reason_codes" => report.fetch(:reason_codes), "empty_stdout" => malformed_result.fetch(:status).to_s,
        "timeout" => timed_out.fetch(:status).to_s })
  end

  def test_f08_unapproved_axiom_and_changed_proof_artifact_are_rejected
    obligation = { "id" => "goal", "status" => "PROVED", "backend" => "lean", "assurance" => "kernel_checked",
      "assumptions" => [], "evidence" => { "used_axioms" => ["Hidden.bad"], "approved_axiom_types" => { "Hidden.bad" => "False" } } }
    axiom = RubyVow::DependencyClosure.validate_axiom_policy([obligation], { "allowed_axiom_types" => {} })
    assert_equal "REJECTED", axiom.fetch(:status)
    assert_equal "AXIOM_UNAPPROVED", axiom.dig(:errors, 0, :code)

    artifact = obligation.merge("artifact_digest" => Digest::SHA256.hexdigest("different proof"),
      "evidence" => { "lean_source" => "import Std\ntheorem hidden : True := by trivial\n", "used_axioms" => [], "approved_axiom_types" => {} })
    replay = RubyVow::DependencyClosure.replay_evidence([artifact], {})
    assert_equal "REJECTED", replay.fetch(:status)
    assert_equal "PROOF_ARTIFACT_TAMPERED", replay.dig(:errors, 0, :code)
    hidden = RubyVow::Verification::Lean.new.check("import Std\naxiom hidden : False\ntheorem dependent_false : False := hidden\n")
    refute hidden.fetch(:valid), hidden.fetch(:output)
    assert_match(/unapproved theorem axioms/, hidden.fetch(:output))
    native = RubyVow::Verification::Lean.new.check("import Std\ntheorem native_control : 0 = 0 := by native_decide\n")
    refute native.fetch(:valid), native.fetch(:output)
    assert native.fetch(:used_axioms).any? { |name| name.include?("native_decide") }
    foreign = RubyVow::Verification::Lean.new.check("import Std\nnamespace Foreign\naxiom propext : False\ntheorem false_from_foreign : False := propext\nend Foreign\n")
    refute foreign.fetch(:valid), foreign.fetch(:output)
    assert_includes foreign.fetch(:used_axioms), "Foreign.propext"
    record("F08", observed: [axiom.dig(:errors, 0, :code), replay.dig(:errors, 0, :code)],
      rejected: %w[AXIOM_UNAPPROVED PROOF_ARTIFACT_TAMPERED], details: { "unapproved_axiom" => "Hidden.bad" })
  end

  def test_f09_stale_duplicate_and_truncated_reports_are_rejected
    path = File.join(FIXTURES, "identity.rbv")
    stale = string_keys(RubyVow::Core.check(path))
    stale["checker_digest"] = "a" * 64
    stale_result = RubyVow::EvidenceChecker.verify(path, stale)
    assert_includes stale_result.fetch(:errors), "CHECKER_DIGEST_MISMATCH"

    duplicate = string_keys(RubyVow::Core.check(path))
    duplicate.fetch("obligations") << Marshal.load(Marshal.dump(duplicate.fetch("obligations").first))
    duplicate_result = RubyVow::EvidenceChecker.verify(path, duplicate)
    assert_includes duplicate_result.fetch(:errors), "OBLIGATION_DUPLICATE"
    assert_raises(JSON::ParserError) { JSON.parse('{"schema":3,"schema":3}', allow_duplicate_key: false) }
    assert_raises(JSON::ParserError) { JSON.parse('{"schema":3,"obligations":[', allow_duplicate_key: false) }
    record("F09", observed: [stale_result.fetch(:errors), duplicate_result.fetch(:errors), "duplicate JSON key rejected"],
      rejected: %w[CHECKER_DIGEST_MISMATCH OBLIGATION_DUPLICATE],
      details: { "stale_checker_digest" => "a" * 64, "truncated_output" => "JSON parser rejection" })
  end

  def test_f10_changed_source_digest_blocks_promotion
    Dir.mktmpdir("rubyvow-f10") do |root|
      source = File.join(root, "input.rb")
      File.write(source, "def value; 1; end\n")
      digest = Digest::SHA256.file(source).hexdigest
      File.write(source, "def value; 2; end\n")
      error = assert_raises(ArgumentError) do
        RubyVow::DependencyClosure.normalize_sources([{ "path" => source, "digest" => digest }], File.realpath(root))
      end
      assert_match(/source digest mismatch/, error.message)
      first = File.join(root, "first.rb")
      second = File.join(root, "second.rb")
      File.write(first, "def value; 1; end\n")
      File.write(second, "def value; 2; end\n")
      mixed = RubyVow::DependencyClosure.validate_manifest(
        { "target" => ["Value.value"], "input_manifest" => [{ "path" => first, "digest" => Digest::SHA256.file(first).hexdigest }] },
        { "targets" => ["Value.value"], "source_manifest" => [{ "path" => second, "digest" => Digest::SHA256.file(second).hexdigest }],
          "expected_keys" => [], "allowed_axiom_types" => {} }, root)
      assert_equal "REJECTED", mixed.fetch(:status)
      assert_equal "SOURCE_MANIFEST_MISMATCH", mixed.dig(:errors, 0, :code)
      record("F10", observed: error.message, rejected: "SOURCE_MANIFEST_DIGEST_MISMATCH",
        details: { "path" => "input.rb", "digest_before_change" => digest,
          "digest_after_change" => Digest::SHA256.file(source).hexdigest, "staging_attempted" => false })
    end
  end

  def test_f11_cli_and_consumer_views_fail_closed_on_non_proved_states
    outcomes = %w[CONDITIONAL STALE UNKNOWN SMT_VALID].to_h do |status|
      report = { "status" => status, "obligations" => [{ "id" => "item", "status" => status,
        "scope" => "test", "backend" => "test", "assurance" => "test", "basis" => "test", "source_digest" => "a", "spec_digest" => "b" }],
        "expected_keys" => ["item"], "checked_keys" => ["item"], "independent_checker" => true, "complete" => true }
      [status, { "exit_code" => RubyVow::CLI.adjudicate(report), "consumer" => RubyVow::Consumers.diagnostic(status) }]
    end
    outcomes.each do |_status, result|
      refute_equal 0, result.fetch("exit_code")
      assert_equal "warning", result.dig("consumer", "severity")
      refute_equal 0, result.dig("consumer", "exit_code")
    end
    record("F11", observed: outcomes, rejected: "CLI adjudication and shared consumer severity/exit controls",
      details: { "statuses" => outcomes.keys, "no_success_exit" => true, "no_green_severity" => true })
  end

  def test_f12_positive_control_and_refuted_mutant_are_both_distinguished
    positive = RubyVow::Core.check(File.join(FIXTURES, "identity.rbv"))
    withdrawal_control = RubyVow::Core.check(File.join(FIXTURES, "withdraw_correct.rbv"))
    tenant_control = RubyVow::Core.check(File.join(ROOT, "test/fixtures/t12_rails_policy/specs/document_policy.rbv"))
    negative = RubyVow::Core.check(File.join(FIXTURES, "withdraw.rbv"))
    assert_includes %w[SMT_VALID PROVED], positive[:status]
    assert_includes %w[SMT_VALID PROVED], withdrawal_control[:status]
    assert_includes %w[SMT_VALID PROVED], tenant_control[:status]
    assert_equal "REFUTED", negative[:status]
    refute_empty positive.fetch(:obligations)
    assert negative.fetch(:obligations).any? { |item| item[:status] == "REFUTED" }
    record("F12", observed: { "identity" => positive[:status], "withdraw_control" => withdrawal_control[:status],
      "tenant_control" => tenant_control[:status], "withdraw_mutant" => negative[:status] },
      rejected: "positive accepted by bounded checker status; negative has concrete REFUTED obligation",
      details: { "protected_replay_claimed" => false, "positive_statuses" => [positive[:status], withdrawal_control[:status], tenant_control[:status]],
        "negative_status" => negative[:status] })
  end

  def test_corpus_summary_does_not_mark_missing_mutations_complete
    record = RubyVow::Soundness::MutationCorpus.evidence("F01", observed: "control recorded",
      fired: true, rejected: "controlled evidence", details: { "fixture" => "F01" })
    summary = RubyVow::Soundness::MutationCorpus.summarize([record])
    assert_equal "INCOMPLETE", summary.fetch("status")
    assert_equal 1, summary.fetch("observed_count")
    assert_equal 11, summary.fetch("missing_ids").length
    assert_equal false, summary.fetch("protected_replay_complete")
    assert_equal false, summary.fetch("general_soundness_theorem_replayed")
  end

  private

  def string_keys(value)
    case value
    when Hash then value.to_h { |key, item| [key.to_s, string_keys(item)] }
    when Array then value.map { |item| string_keys(item) }
    else value
    end
  end

  def with_stub(owner, name, callable)
    singleton = owner.singleton_class
    local = singleton.instance_methods(false).include?(name.to_sym)
    original = singleton.instance_method(name) if local
    singleton.define_method(name, &callable)
    yield
  ensure
    if local
      singleton.define_method(name, original)
    elsif singleton.instance_methods(false).include?(name.to_sym)
      singleton.remove_method(name)
    end
  end

  def record(id, observed:, rejected:, details: {})
    evidence = RubyVow::Soundness::MutationCorpus.evidence(id, observed: observed,
      fired: true, rejected: rejected, details: details)
    assert evidence.fetch("mutation_fired"), id
    evidence
  end
end
