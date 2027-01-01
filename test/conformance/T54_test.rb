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
require_relative "../../lib/rubyvow/ledger"
require_relative "../../lib/rubyvow/verification/recovery"

class T54FaultControlsTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)

  def test_unknown_checker_impact_invalidates_checker_version_and_reverse_consumers
    checker = "c" * 64
    obligations = [
      { "id" => "base", "dependency_ids" => [], "checker_digest" => checker },
      { "id" => "consumer", "dependency_ids" => ["base"], "checker_digest" => checker },
      { "id" => "unrelated", "dependency_ids" => [], "checker_digest" => checker },
      { "id" => "other-version", "dependency_ids" => [], "checker_digest" => "d" * 64 }
    ]
    known = RubyVow::Verification::Quarantine.plan_recovery(obligations: obligations,
      roots: ["base"], checker_digest: checker, impact_known: true)
    assert_equal ["base", "consumer"], known.fetch(:stale_ids)
    unknown = RubyVow::Verification::Quarantine.plan_recovery(obligations: obligations,
      roots: ["base"], checker_digest: checker, impact_known: false)
    assert_equal "CHECKER_WIDE", unknown.fetch(:impact)
    assert_equal %w[base consumer unrelated], unknown.fetch(:stale_ids)
    refute_includes unknown.fetch(:stale_ids), "other-version"
    incomplete_identity = obligations.map(&:dup)
    incomplete_identity.last.delete("checker_digest")
    conservative = RubyVow::Verification::Quarantine.plan_recovery(obligations: incomplete_identity,
      roots: ["base"], checker_digest: checker, impact_known: false)
    assert_equal %w[base consumer other-version unrelated], conservative.fetch(:stale_ids)
    empty_known = RubyVow::Verification::Quarantine.plan_recovery(obligations: obligations,
      roots: [], checker_digest: checker, impact_known: true)
    assert_equal "RECOVERY_IMPACT_ROOTS_EMPTY", empty_known.fetch(:reason_code)
    duplicate = RubyVow::Verification::Recovery.invalidation_set(obligations: obligations + [obligations.first],
      roots: ["base"], checker_digest: checker, impact_known: false)
    assert_equal "RECOVERY_DUPLICATE_ID", duplicate.fetch(:reason_code)
    malformed_edge = obligations.map(&:dup)
    malformed_edge[1] = malformed_edge[1].merge("dependency_ids" => ["absent"])
    assert_equal "RECOVERY_DEPENDENCY_EDGE_INVALID",
      RubyVow::Verification::Recovery.invalidation_set(obligations: malformed_edge,
        roots: ["base"], checker_digest: checker, impact_known: false).fetch(:reason_code)
  end

  def test_recovery_replays_old_witnesses_then_all_replacements_before_restore
    events = []
    items = [{ "id" => "base" }, { "id" => "consumer" }]
    plan = RubyVow::Verification::Quarantine.plan_recovery(obligations: [
      { "id" => "base", "dependency_ids" => [], "checker_digest" => "e" * 64 },
      { "id" => "consumer", "dependency_ids" => ["base"], "checker_digest" => "e" * 64 }
    ], roots: ["base"], checker_digest: "e" * 64, impact_known: true)
    result = RubyVow::Verification::Recovery.replay_before_restore(items: items,
      plan: plan, old_witnesses: [{ "id" => "old-counterexample" }],
      replay_old: ->(witness) { events << [:old, witness.fetch("id")]; true },
      replay_new: ->(item) { events << [:new, item.fetch("id")]; true })
    assert_equal "RECOVERY_REPLAYED", result.fetch(:status)
    assert_equal [[:old, "old-counterexample"], [:new, "base"], [:new, "consumer"]], events
    assert_equal %w[base consumer], result.fetch(:restored_ids)
    narrowed = plan.merge("stale_ids" => ["base"])
    rejected_narrow_plan = RubyVow::Verification::Recovery.replay_before_restore(items: items,
      plan: narrowed, old_witnesses: [{ "id" => "old-counterexample" }],
      replay_old: ->(_witness) { true }, replay_new: ->(_item) { true })
    assert_equal "RECOVERY_INPUT_INVALID", rejected_narrow_plan.fetch(:reason_code)
    assert_empty rejected_narrow_plan.fetch(:restored_ids)
  end

  def test_old_witness_failure_or_partial_replacement_replay_blocks_every_restore
    items = [{ "id" => "base" }, { "id" => "consumer" }]
    replacement_calls = 0
    plan = RubyVow::Verification::Quarantine.plan_recovery(obligations: [
      { "id" => "base", "dependency_ids" => [], "checker_digest" => "f" * 64 },
      { "id" => "consumer", "dependency_ids" => ["base"], "checker_digest" => "f" * 64 }
    ], roots: ["base"], checker_digest: "f" * 64, impact_known: true)
    failed_old = RubyVow::Verification::Recovery.replay_before_restore(items: items,
      plan: plan, old_witnesses: [{ "id" => "old" }],
      replay_old: ->(_witness) { false }, replay_new: ->(_item) { flunk "replacement replay ran before old witness replay" })
    assert_equal "RECOVERY_OLD_WITNESS_REPLAY_FAILED", failed_old.fetch(:reason_code)
    assert_empty failed_old.fetch(:restored_ids)

    missing_old = RubyVow::Verification::Recovery.replay_before_restore(items: items,
      plan: plan, old_witnesses: [], replay_old: ->(_witness) { true },
      replay_new: ->(_item) { flunk "replacement replay ran without the historical witness" })
    assert_equal "RECOVERY_OLD_WITNESS_MISSING", missing_old.fetch(:reason_code)
    assert_empty missing_old.fetch(:restored_ids)

    failed_new = RubyVow::Verification::Recovery.replay_before_restore(items: items,
      plan: plan, old_witnesses: [{ "id" => "old" }],
      replay_old: ->(_witness) { true },
      replay_new: ->(_item) { replacement_calls += 1; replacement_calls == 1 })
    assert_equal "RECOVERY_REPLACEMENT_REPLAY_FAILED", failed_new.fetch(:reason_code)
    assert_empty failed_new.fetch(:restored_ids)
    assert_equal 2, replacement_calls
  end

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
      report_path = File.join(directory, "identity-report.json")
      File.write(report_path, JSON.pretty_generate(RubyVow::EvidenceChecker.stringify(report)))
      source_relative = Pathname.new(source).relative_path_from(Pathname.new(ROOT)).to_s
      report_relative = Pathname.new(report_path).relative_path_from(Pathname.new(ROOT)).to_s
      ledger_items = [
        { "id" => "V23", "state" => "DONE", "depends_on" => [],
          "evidence" => { "path" => source_relative, "sha256" => Digest::SHA256.file(source).hexdigest } },
        { "id" => "V36", "state" => "DONE", "depends_on" => ["V23"],
          "evidence" => { "path" => report_relative, "sha256" => Digest::SHA256.file(report_path).hexdigest } }
      ]
      RubyVow::Ledger.refresh_stale!(ledger_items, root: ROOT)
      assert_equal %w[DONE DONE], ledger_items.map { |item| item.fetch("state") }

      # Model the proof dependency graph recorded by this run. Invalidation
      # walks reverse edges so a changed base proof also stales every consumer.
      dependency_ids = keys.each_with_index.map do |id, index|
        { "id" => id, "dependency_ids" => index.zero? ? [] : [keys[index - 1]],
          "checker_digest" => report.fetch(:checker_digest) }
      end
      graph = RubyVow::DependencyClosure.dependency_graph(dependency_ids)
      assert_equal "VALID", graph.fetch(:status)
      plan = RubyVow::Verification::Quarantine.plan_recovery(obligations: dependency_ids,
        roots: [keys.first], checker_digest: report.fetch(:checker_digest), impact_known: true)
      assert_equal "INVALIDATION_PLANNED", plan.fetch(:status)
      affected = plan.fetch(:stale_ids)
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
      kernel_replay_error = "PROOF_KERNEL_REPLAY_FAILED:#{corrupted_obligation.fetch('id')}"
      assert_includes failed_replay.fetch(:errors), kernel_replay_error
      invalidated = { "run_id" => report.fetch(:run_id), "stale_keys" => affected.sort,
        "cause" => "checker rejected a substituted theorem after artifact digest recomputation" }
      assert_equal keys.sort, invalidated.fetch("stale_keys")

      changed_source = original + "\n# T54 source mutation for stale recovery\n"
      File.binwrite(source, changed_source)
      RubyVow::Ledger.refresh_stale!(ledger_items, root: ROOT)
      assert_equal %w[STALE STALE], ledger_items.map { |item| item.fetch("state") }
      stale_report = RubyVow::EvidenceChecker.verify_isolated(source, RubyVow::EvidenceChecker.stringify(report))
      refute stale_report.fetch(:valid), stale_report.inspect

      # Restore the source, regenerate its proof report, replay every proof and
      # generated artifact, then refresh the dependent ledger hashes.
      File.binwrite(source, original)
      recovered_report = RubyVow::Core.check(source, replay_candidate: true)
      assert_equal "SMT_VALID", recovered_report.fetch(:status), recovered_report.inspect
      replayed = RubyVow::EvidenceChecker.verify_isolated(source, RubyVow::EvidenceChecker.stringify(recovered_report))
      assert replayed.fetch(:valid), replayed.inspect
      assert_equal recovered_report.fetch(:expected_keys).length, replayed.fetch(:expected_obligations).length
      generated = Array(recovered_report[:translation_checks]).flat_map do |check|
        Array(check[:obligations]).filter_map do |item|
          digest = item.dig(:evidence, :emitted_ruby_digest)
          next unless digest
          { "target" => check[:target], "path" => "generated/#{Digest::SHA256.hexdigest(check[:target])[0, 16]}.rb", "digest" => digest }
        end
      end
      manifest = { "schema" => 1, "artifact_kind" => "release_source", "synthetic_fixture" => false,
        "targets" => recovered_report[:target], "source_manifest" => recovered_report[:input_manifest],
        "expected_keys" => recovered_report[:expected_keys], "allowed_axiom_types" => RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES,
        "generated_artifacts" => generated }
      candidate = RubyVow::DependencyClosure.replay_candidate(report: recovered_report, manifest: manifest)
      assert_equal "CANDIDATE_REPLAYED", candidate.fetch(:status), candidate.inspect
      assert_equal false, candidate.fetch(:promotion_eligible)
      restoration = RubyVow::Verification::Recovery.replay_before_restore(items: dependency_ids,
        plan: plan, old_witnesses: [corrupted_report],
        replay_old: lambda do |witness|
          old_replay = RubyVow::EvidenceChecker.verify_isolated(source, witness)
          !old_replay.fetch(:valid) && old_replay.fetch(:errors).include?(kernel_replay_error)
        end,
        replay_new: ->(_item) { candidate.fetch(:status) == "CANDIDATE_REPLAYED" && candidate.fetch(:valid) == true })
      assert_equal "RECOVERY_REPLAYED", restoration.fetch(:status), restoration.inspect
      assert_equal affected, restoration.fetch(:restored_ids)
      File.write(report_path, JSON.pretty_generate({ "report" => RubyVow::EvidenceChecker.stringify(recovered_report),
        "candidate_replay" => RubyVow::EvidenceChecker.stringify(candidate) }))
      ledger_items[0].dig("evidence")["sha256"] = Digest::SHA256.file(source).hexdigest
      ledger_items[1].dig("evidence")["sha256"] = Digest::SHA256.file(report_path).hexdigest
      ledger_items.each { |item| item["state"] = "DONE" }
      RubyVow::Ledger.refresh_stale!(ledger_items, root: ROOT)
      assert_equal %w[DONE DONE], ledger_items.map { |item| item.fetch("state") }
      promotion = RubyVow::DependencyClosure.check(report: recovered_report, manifest: manifest,
        trusted_checker_digest: nil)
      assert_equal "UNKNOWN", promotion.fetch(:status)
      assert_equal "REPORT_NOT_PROVED", promotion.dig(:errors, 0, :code)
      untrusted_claim = RubyVow::EvidenceChecker.stringify(recovered_report).merge(
        "status" => "PROVED", "complete" => true, "independent_checker" => true, "replay_result" => "PROVED")
      approval_gate = RubyVow::DependencyClosure.check(report: untrusted_claim, manifest: manifest,
        trusted_checker_digest: nil)
      assert_equal "UNKNOWN", approval_gate.fetch(:status)
      assert_equal "OBLIGATIONS_NOT_PROVED", approval_gate.dig(:errors, 0, :code)
      refute File.exist?(File.join(directory, "published"))
    end
  end

  def test_general_k_acceptance_soundness_is_kernel_checked_and_mutation_sensitive
    path = File.expand_path("../../lean/RubyVow/KSemantics.lean", __dir__)
    source = File.read(path)
    checked = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: source, source_path: path)
    assert_equal "KERNEL_REPLAYED", checked.fetch("status"), checked.inspect
    assert_equal %w[functions policy source contract body certificate], checked.fetch("generalized_parameters")
    assert_equal true, checked.fetch("expected_type_witness_replayed")
    assert_equal true, checked.fetch("trusted_reference_matches")
    assert_includes checked.fetch("lean_output"), "'accepted_post_soundness' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.accept_sound' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.fullK_accept_sound' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.rubyvow_t54_expected_fullK_type' depends on axioms:"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.withdraw_positive_accepted' does not depend on any axioms"
    assert_includes checked.fetch("lean_output"), "'RubyVow.Soundness.withdraw_positive_is_sound' depends on axioms:"
    assert_empty checked.fetch("unapproved_axioms")
    assert_match(/no Prism\/source-to-K or CRuby correspondence is proved/, checked.fetch("assurance_scope"))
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
      "source = expectedSource ∧ contract = expectedContract ∧",
      "source = expectedSource ∧ contract ≠ expectedContract ∧")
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
          (expectedTargets : List String) (expectedSource : KExpr) (expectedContract : FullKContract)
          (expectedShapes : List (String × KShape)) (expectedTotal : Bool)
          (certificate : FullKCertificate functions policy source contract body)
          (haccepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal source contract body certificate = true) :
          /- ∀ environment, policy.admitted environment → contract.pre environment →
             observationsK functions environment source = observationsIR functions environment body ∧
             policy.requiresTotal = true → terminates functions environment body -/
          fullKCovers policy certificate := by
        have hcheck : certificate.targetKeys = policy.requiredTargets ∧
            policy.requiredTargets = expectedTargets ∧ policy.parameterShapes = expectedShapes ∧
            policy.requiresTotal = expectedTotal ∧ source = expectedSource ∧ contract = expectedContract ∧
            policy.requiredTargets.Nodup ∧ policy.requiredTargets ≠ [] ∧ body = lower source := of_decide_eq_true haccepted
        rcases hcheck with ⟨hkeys, _, _, _, _, _, hnodup, hnonempty, _⟩
        exact ⟨hkeys, hnodup, hnonempty⟩
    LEAN
    weakened_source = source.sub(/^theorem fullK_accept_sound\b.*?(?=^def withdrawPositiveEnvironment)/m, weakened_theorem + "\n\n")
    refute_equal source, weakened_source, "weaker proposition mutation did not reach its target"
    weakened = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: weakened_source, source_path: path)
    assert_equal false, weakened.fetch("typed_witness_replayed"), weakened.inspect
    assert_equal false, weakened.fetch("trusted_reference_matches"), weakened.inspect
    assert_equal ["TRUSTED_SOUNDNESS_SOURCE_MISMATCH"], weakened.fetch("reason_codes")
    refute weakened.key?("lean_output"), "untrusted mutated source must not be passed to Lean"
    assert_equal "REJECTED", weakened.fetch("status"), "regex-compatible weaker theorem passed the typed witness"

    model_mutant = source.sub("| .boolean false => false", "| .boolean false => true")
    refute_equal source, model_mutant, "modeled Ruby truthiness mutation did not reach its target"
    model_check = RubyVow::Soundness::MutationCorpus.replay_general_soundness(source: model_mutant, source_path: path)
    assert_equal false, model_check.fetch("expected_type_witness_replayed"), model_check.inspect
    assert_equal false, model_check.fetch("trusted_reference_matches"), model_check.inspect
    refute model_check.key?("lean_output"), "mutated model source must not be passed to Lean"
    assert_equal "REJECTED", model_check.fetch("status"), "mutated K semantics matched the protected trusted reference"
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
