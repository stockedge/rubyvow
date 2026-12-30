# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/core"
require_relative "suite_support"

class NamedProofClosureTest < Minitest::Test
  include NamedSuiteSupport

  def test_t48_release_proof_closure_controls
    run_conformance("T48_test.rb")
  end

  def test_chain_substitution_controls_reject_missing_and_cyclic_edges
    checker = RubyVow::DependencyClosure
    expected = [
      { "id" => "base", "dependency_ids" => [] },
      { "id" => "middle", "dependency_ids" => ["base"] },
      { "id" => "app", "dependency_ids" => ["middle"] }
    ]
    baseline = checker.dependency_graph(expected)
    assert_equal "VALID", baseline.fetch(:status)
    assert_equal %w[base middle app], baseline.fetch(:closure)

    missing_substitution = Marshal.load(Marshal.dump(expected))
    missing_substitution.find { |item| item.fetch("id") == "middle" }["dependency_ids"] = ["replacement"]
    missing = checker.dependency_graph(missing_substitution)
    assert_equal "REJECTED", missing.fetch(:status)
    assert_equal "DEPENDENCY_MISSING", missing.dig(:errors, 0, :code)

    cycle_substitution = Marshal.load(Marshal.dump(expected))
    cycle_substitution.find { |item| item.fetch("id") == "middle" }["dependency_ids"] = ["app"]
    cycle = checker.dependency_graph(cycle_substitution)
    assert_equal "REJECTED", cycle.fetch(:status)
    assert_equal "DEPENDENCY_CYCLE", cycle.dig(:errors, 0, :code)

    balanced_substitution = Marshal.load(Marshal.dump(expected))
    balanced_substitution.find { |item| item.fetch("id") == "app" }["dependency_ids"] = ["base"]
    changed = checker.dependency_graph(balanced_substitution)
    assert_equal "VALID", changed.fetch(:status)
    refute_equal baseline.fetch(:closure), changed.fetch(:closure)
  end

  def test_candidate_or_fabricated_proved_report_cannot_cross_protected_boundary
    source = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    source_digest = Digest::SHA256.file(source).hexdigest
    obligation_id = 'ProofClosure.case:ensures'
    obligation = { 'id' => obligation_id, 'claim' => 'result = result',
      'dependency_ids' => [], 'assumptions' => [], 'artifact_digest' => 'd' * 64,
      'scope' => 'ir', 'requested_scope' => 'ir', 'basis' => 'relative_to_tcb',
      'axioms' => [], 'trusted_components' => ['Lean'], 'backend' => 'lean',
      'assurance' => 'kernel_checked', 'source_digest' => source_digest, 'spec_digest' => 'e' * 64,
      'evidence' => { 'used_axioms' => [], 'approved_axiom_types' => {} } }
    report = {
      "schema" => 3, "run_id" => "scratch-run", "target" => ["ProofClosure.case"],
      "status" => "SMT_VALID", "complete" => false, "independent_checker" => false,
      "replay_result" => "not_applicable",
      "input_manifest" => [{ 'path' => source, 'digest' => source_digest }],
      "expected_keys" => [obligation_id], "checked_keys" => [obligation_id],
      "goal_digest" => RubyVow::DependencyClosure.goal_digest([obligation]),
      "policy_digest" => "a" * 64, "checker_digest" => "b" * 64, "environment_digest" => "c" * 64,
      "proof_ref" => [{ 'obligation_id' => obligation_id, 'artifact_digest' => 'd' * 64 }],
      "tcb" => ["Lean"], "obligations" => [obligation]
    }
    manifest = { "schema" => 1, "artifact_kind" => "release_source", "synthetic_fixture" => false,
      "targets" => ["ProofClosure.case"], "source_manifest" => [{ 'path' => source, 'digest' => source_digest }],
      "expected_keys" => [obligation_id], "allowed_axiom_types" => {} }
    candidate = RubyVow::DependencyClosure.check(report: report, manifest: manifest, trusted_checker_digest: nil)
    assert_equal "UNKNOWN", candidate.fetch(:status)
    assert_equal "REPORT_NOT_PROVED", candidate.dig(:errors, 0, :code)

    fabricated = report.merge("status" => "PROVED", "complete" => true,
      "independent_checker" => true, "replay_result" => "PROVED")
    rejected = RubyVow::DependencyClosure.check(report: fabricated, manifest: manifest, trusted_checker_digest: nil)
    assert_equal "UNKNOWN", rejected.fetch(:status)
    assert_equal "TRUSTED_CHECKER_APPROVAL_MISSING", rejected.dig(:errors, 0, :code)
    assert_equal false, rejected.fetch(:promotion_eligible)

    malformed = Marshal.load(Marshal.dump(fabricated))
    malformed.fetch('obligations').first['claim'] = ''
    malformed_result = RubyVow::DependencyClosure.check(report: malformed, manifest: manifest,
      trusted_checker_digest: nil)
    assert_equal 'REJECTED', malformed_result.fetch(:status)
    assert_equal 'OBLIGATION_FIELDS_INVALID', malformed_result.dig(:errors, 0, :code)
  end
end
