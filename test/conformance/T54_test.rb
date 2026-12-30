# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "../../lib/rubyvow"

class T54FaultControlsTest < Minitest::Test
  def test_f02_independent_prism_inventory_catches_deleted_early_return
    path = File.expand_path("../fixtures/t12_rails_policy/app/policies/document_policy.rb", __dir__)
    source = File.read(path)
    inventory = RubyVow::EvidenceChecker.expected_exit_inventory(source)
    return_key = inventory.find { |item| item.fetch("kind") == "return" }.fetch("key")
    complete = RubyVow::EvidenceChecker.verify_exit_inventory(source, inventory.map { |item| item.fetch("key") })
    assert complete.fetch("valid")

    mutant_source = source.sub("return false unless actor.tenant_id == document.tenant_id",
                               "actor.admin || actor.id == document.owner_id")
    refute_equal source, mutant_source, "tenant authorization mutation was not reached"
    producer_view = RubyVow::EvidenceChecker.expected_exit_inventory(mutant_source).map { |item| item.fetch("key") }
    check = RubyVow::EvidenceChecker.verify_exit_inventory(source, producer_view)
    refute check.fetch("valid")
    assert_equal [return_key], check.fetch("missing_keys")
    assert_equal ["EXIT_INVENTORY_MISMATCH"], check.fetch("reason_codes")
    runtime_source = <<~RUBY
      #{mutant_source}
      actor = Struct.new(:tenant_id, :admin, :id).new(20, true, 7)
      document = Struct.new(:tenant_id, :owner_id).new(10, 7)
      puts DocumentPolicy.allowed?(actor, document)
    RUBY
    stdout, stderr, process = Open3.capture3(RbConfig.ruby, "-e", runtime_source)
    assert process.success?, stderr
    assert_equal "true", stdout.strip
  end

  def test_f12_both_decision_mutants_are_killed_by_positive_and_negative_controls
    proof = obligation("PROVED").merge("assumptions" => [])
    positive = { "status" => "PROVED", "obligations" => [proof], "expected_keys" => [proof.fetch("id")],
      "checked_keys" => [proof.fetch("id")], "independent_checker" => true, "complete" => true }
    malformed_negative = { "status" => "REFUTED", "obligations" => [obligation("REFUTED")] }
    oracle = ->(report) { RubyVow::CLI.adjudicate(report) }
    assert_equal 0, oracle.call(positive)
    assert_equal 4, oracle.call(malformed_negative)
    replayed_refutation = obligation("REFUTED").merge(
      "assurance" => "independently_replayed_counterexample", "counterexample" => { "x" => 1 })
    negative = { "status" => "REFUTED", "obligations" => [replayed_refutation] }
    assert_equal 1, oracle.call(negative)

    decision_controls = [[positive, 0], [negative, 1]]
    mutation_detected = lambda do |mutant|
      decision_controls.any? { |report, expected| mutant.call(report) != expected }
    end
    always_true = ->(_report) { 0 }
    always_false = ->(_report) { 1 }
    assert mutation_detected.call(always_true), "always-true decision mutant survived negative control"
    assert mutation_detected.call(always_false), "always-false decision mutant survived positive control"
  end

  def test_general_k_acceptance_soundness_is_kernel_checked_and_mutation_sensitive
    path = File.expand_path("../../lean/RubyVow/KSemantics.lean", __dir__)
    source = File.read(path)
    checked = RubyVow::Verification::Lean.new.check(source, timeout_seconds: 180)
    assert checked[:valid], checked[:output]
    assert_includes checked[:output], "'accepted_post_soundness' depends on axioms:"
    assert_includes checked[:output], "'RubyVow.Soundness.accept_sound' depends on axioms:"
    assert_includes checked[:output], "'RubyVow.Soundness.fullK_accept_sound' depends on axioms:"
    assert_includes checked[:output], "'RubyVow.Soundness.withdraw_positive_accepted' does not depend on any axioms"
    assert_includes checked[:output], "'RubyVow.Soundness.withdraw_positive_is_sound' depends on axioms:"
    assert_equal [], checked[:used_axioms] - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys

    mutant = source.sub("  unfold accepts at haccepted\n  rw [eval_preserved, erased_preserved]\n  exact haccepted",
                        "  unfold accepts at haccepted\n  exact haccepted")
    refute_equal source, mutant
    rejected = RubyVow::Verification::Lean.new.check(mutant, timeout_seconds: 180)
    refute rejected[:valid], "K acceptance soundness theorem mutation unexpectedly compiled"

    contract_mutant = source.sub(
      "source = withdrawSource ∧\n    contract = .withdraw ∧",
      "source = withdrawSource ∨\n    contract = .withdraw ∧")
    refute_equal source, contract_mutant, "accept contract decision mutation did not reach its target"
    rejected_contract = RubyVow::Verification::Lean.new.check(contract_mutant, timeout_seconds: 180)
    refute rejected_contract[:valid], "accept_sound accepted an unchecked contract branch"

    translation_mutant = source.sub(
      "policy.requiredTargets ≠ [] ∧ body = lower source",
      "policy.requiredTargets ≠ [] ∨ body = lower source")
    refute_equal source, translation_mutant, "full-K translation guard mutation did not reach its target"
    rejected_translation = RubyVow::Verification::Lean.new.check(translation_mutant, timeout_seconds: 180)
    refute rejected_translation[:valid], "full-K accept dropped exact source/output binding"
  end

  private

  def obligation(status)
    { "id" => "Account#allowed?:ensures:1", "claim" => "result == true", "status" => status,
      "scope" => "ir", "backend" => "lean", "assurance" => "kernel_checked", "basis" => "independent_checker",
      "source_digest" => "a" * 64, "spec_digest" => "b" * 64 }
  end
end
