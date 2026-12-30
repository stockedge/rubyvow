# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "digest"
require "fileutils"
require "pathname"
require "tmpdir"
require_relative "../../lib/rubyvow"
require_relative "../../lib/rubyvow/soundness/mutation_corpus"

class T54FaultControlsTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)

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

  def test_recovery_invalidates_reverse_dependencies_then_replays_before_promotion
    source_fixture = File.expand_path("../soundness/fixtures/identity.rbv", __dir__)
    original = File.binread(source_fixture)
    Dir.mktmpdir("rubyvow-t54-recovery-", File.join(ROOT, "work")) do |directory|
      source = File.join(directory, "identity.rbv")
      File.binwrite(source, original)
      report = RubyVow::Core.check(source, replay_candidate: true)
      assert_equal "SMT_VALID", report.fetch(:status), report.inspect
      assert_equal "CANDIDATE_REPLAYED", report.dig(:candidate_replay, :status), report.dig(:candidate_replay).inspect
      keys = report.fetch(:expected_keys)
      refute_empty keys

      # Model the proof dependency graph recorded by this run. Invalidation
      # walks reverse edges so a changed base proof also stales every consumer.
      dependency_ids = keys.each_with_index.map do |id, index|
        { "id" => id, "dependency_ids" => index.zero? ? [] : [keys[index - 1]] }
      end
      graph = RubyVow::DependencyClosure.dependency_graph(dependency_ids)
      assert_equal "VALID", graph.fetch(:status)
      affected = RubyVow::DependencyClosure.reverse_dependency_closure(dependency_ids, [keys.first])
      assert_equal keys.sort, affected.sort

      corrupted_report = RubyVow::EvidenceChecker.stringify(report)
      corrupted_obligation = corrupted_report.fetch("obligations").first
      proof = corrupted_obligation.dig("evidence", "lean_source")
      refute_nil proof
      theorem = proof.lines.find { |line| line.include?("theorem rubyvow_post_") }
      refute_nil theorem, "proof theorem mutation was not reached"
      bad_line = theorem.chomp.sub(/: .* := by[^\r\n]*/, ": True := by trivial") + "\n"
      bad_proof = proof.sub(theorem, bad_line)
      refute_equal proof, bad_proof
      corrupted_obligation["status"] = "PROVED"
      corrupted_obligation.dig("evidence")["lean_source"] = bad_proof
      corrupted_obligation["artifact_digest"] = Digest::SHA256.hexdigest(bad_proof)
      corrupted_report.fetch("proof_ref").each do |reference|
        reference["artifact_digest"] = corrupted_obligation.fetch("artifact_digest") if reference["obligation_id"] == corrupted_obligation.fetch("id")
      end
      failed_replay = RubyVow::EvidenceChecker.verify_isolated(source, corrupted_report)
      refute failed_replay.fetch(:valid)
      assert_includes failed_replay.fetch(:errors), "PROOF_CLAIM_MISMATCH:#{corrupted_obligation.fetch('id')}"
      invalidated = { "run_id" => report.fetch(:run_id), "stale_keys" => affected.sort,
        "cause" => "checker rejected a substituted theorem after artifact digest recomputation" }
      assert_equal keys.sort, invalidated.fetch("stale_keys")

      # Recovery restores the input, replays every obligation, and rechecks
      # every generated Ruby byte. This yields a candidate only; promotion
      # still requires a protected checker approval that this test does not mint.
      replayed = RubyVow::EvidenceChecker.verify_isolated(source, RubyVow::EvidenceChecker.stringify(report))
      assert replayed.fetch(:valid), replayed.inspect
      generated = Array(report[:translation_checks]).flat_map do |check|
        Array(check[:obligations]).filter_map do |item|
          digest = item.dig(:evidence, :emitted_ruby_digest)
          next unless digest
          { "target" => check[:target], "path" => "generated/#{Digest::SHA256.hexdigest(check[:target])[0, 16]}.rb", "digest" => digest }
        end
      end
      manifest = { "schema" => 1, "artifact_kind" => "release_source", "synthetic_fixture" => false,
        "targets" => report[:target], "source_manifest" => report[:input_manifest],
        "expected_keys" => report[:expected_keys], "allowed_axiom_types" => RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES,
        "generated_artifacts" => generated }
      candidate = RubyVow::DependencyClosure.replay_candidate(report: report, manifest: manifest)
      assert_equal "CANDIDATE_REPLAYED", candidate.fetch(:status), candidate.inspect
      assert_equal false, candidate.fetch(:promotion_eligible)
      promotion = RubyVow::DependencyClosure.check(report: report, manifest: manifest,
        trusted_checker_digest: nil)
      assert_equal "UNKNOWN", promotion.fetch(:status)
      assert_equal "REPORT_NOT_PROVED", promotion.dig(:errors, 0, :code)
      untrusted_claim = RubyVow::EvidenceChecker.stringify(report).merge(
        "status" => "PROVED", "complete" => true, "independent_checker" => true, "replay_result" => "PROVED")
      approval_gate = RubyVow::DependencyClosure.check(report: untrusted_claim, manifest: manifest,
        trusted_checker_digest: nil)
      assert_equal "UNKNOWN", approval_gate.fetch(:status)
      assert_equal "TRUSTED_CHECKER_APPROVAL_MISSING", approval_gate.dig(:errors, 0, :code)
      refute File.exist?(File.join(directory, "published"))
    end
  end

  def test_general_k_acceptance_soundness_is_kernel_checked_and_mutation_sensitive
    path = File.expand_path("../../lean/RubyVow/KSemantics.lean", __dir__)
    source = File.read(path)
    checked = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: source, source_path: path)
    assert_equal "KERNEL_REPLAYED", checked.fetch("status"), checked.inspect
    assert_equal %w[functions policy source contract body certificate], checked.fetch("generalized_parameters")
    assert_equal true, checked.fetch("shape_checks").values.all?
    assert_includes checked.fetch("lean_output"), "'accepted_post_soundness' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.accept_sound' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.fullK_accept_sound' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.rubyvow_t54_expected_fullK_type' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.withdraw_positive_accepted' does not depend on any axioms"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.withdraw_positive_is_sound' depends on axioms:"
    assert_empty checked.fetch("unapproved_axioms")
    assert_match(/not a Ruby-to-K translation proof/, checked.fetch("assurance_scope"))
    assert_equal false, checked.fetch("protected_replay_complete")
    summary = RubyVow::Soundness::MutationCorpus.summarize([], replay_general_soundness: true)
    assert_equal true, summary.fetch("general_soundness_theorem_replayed"), summary.inspect
    assert_equal checked.fetch("source_digest"), summary.dig("general_soundness", "source_digest")
    assert_equal false, summary.fetch("protected_replay_complete")
    assert_equal "INCOMPLETE", summary.fetch("status")
    assert_raises(ArgumentError) do
      RubyVow::Soundness::MutationCorpus.summarize([], general_soundness: { "status" => "KERNEL_REPLAYED" })
    end
    checked_in_path = File.expand_path("../../lean/RubyVow/KSemantics.lean", __dir__)
    unreadable = with_file_read_failure(checked_in_path) do
      RubyVow::Soundness::MutationCorpus.summarize([], replay_general_soundness: true)
    end
    assert_equal false, unreadable.fetch("general_soundness_theorem_replayed")
    assert_equal "REJECTED", unreadable.dig("general_soundness", "status")

    mutant = source.sub("  unfold accepts at haccepted\n  rw [eval_preserved, erased_preserved]\n  exact haccepted",
                        "  unfold accepts at haccepted\n  exact haccepted")
    refute_equal source, mutant
    rejected = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: mutant, source_path: path)
    assert_equal "REJECTED", rejected.fetch("status"), "general theorem mutation unexpectedly replayed: #{rejected.inspect}"

    contract_mutant = source.sub(
      "source = withdrawSource ∧\n    contract = .withdraw ∧",
      "source = withdrawSource ∨\n    contract = .withdraw ∧")
    refute_equal source, contract_mutant, "accept contract decision mutation did not reach its target"
    rejected_contract = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: contract_mutant, source_path: path)
    assert_equal "REJECTED", rejected_contract.fetch("status"), "accept_sound accepted an unchecked contract branch"

    translation_mutant = source.sub(
      "policy.requiredTargets ≠ [] ∧ body = lower source",
      "policy.requiredTargets ≠ [] ∨ body = lower source")
    refute_equal source, translation_mutant, "full-K translation guard mutation did not reach its target"
    rejected_translation = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: translation_mutant, source_path: path)
    assert_equal "REJECTED", rejected_translation.fetch("status"), "full-K accept dropped exact source/output binding"

    weakened_theorem = <<~LEAN.chomp
      theorem fullK_accept_sound
          (functions : StaticCall) (policy : FullKPolicy) (source : KExpr)
          (contract : FullKContract) (body : IRExpr)
          (certificate : FullKCertificate functions policy source contract body)
          (haccepted : fullKAccept policy source contract body certificate = true) :
          /- ∀ environment, policy.admitted environment → contract.pre environment →
             observationsK functions environment source = observationsIR functions environment body ∧
             policy.requiresTotal = true → terminates functions environment body -/
          fullKCovers policy certificate := by
        have hcheck : certificate.targetKeys = policy.requiredTargets ∧
            policy.requiredTargets.Nodup ∧ policy.requiredTargets ≠ [] ∧ body = lower source := of_decide_eq_true haccepted
        exact ⟨hcheck.1, hcheck.2.1, hcheck.2.2.1⟩
    LEAN
    weakened_source = source.sub(/^theorem fullK_accept_sound\b.*?(?=^def withdrawPositiveEnvironment)/m, weakened_theorem + "\n\n")
    refute_equal source, weakened_source, "weaker proposition mutation did not reach its target"
    weakened = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: weakened_source, source_path: path)
    assert_equal true, weakened.fetch("shape_checks").values.all?, weakened.inspect
    assert_equal false, weakened.fetch("typed_witness_replayed"), weakened.inspect
    assert_equal "REJECTED", weakened.fetch("status"), "regex-compatible weaker theorem passed the typed witness"
  end

  private

  def with_file_read_failure(path)
    singleton = File.singleton_class
    original = singleton.instance_method(:read)
    singleton.define_method(:read) do |candidate, *args, **kwargs|
      raise Errno::EACCES, candidate if File.expand_path(candidate) == path
      original.bind_call(File, candidate, *args, **kwargs)
    end
    yield
  ensure
    singleton.define_method(:read, original) if original
  end

  def obligation(status)
    { "id" => "Account#allowed?:ensures:1", "claim" => "result == true", "status" => status,
      "scope" => "ir", "backend" => "lean", "assurance" => "kernel_checked", "basis" => "independent_checker",
      "source_digest" => "a" * 64, "spec_digest" => "b" * 64 }
  end
end
