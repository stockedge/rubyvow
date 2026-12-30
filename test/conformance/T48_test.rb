# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T48DependencyClosureTest < Minitest::Test
  def setup
    @checker = RubyVow::DependencyClosure
  end

  def test_transitive_local_dependency_closure_is_ordered_and_complete
    obligations = [
      { 'id' => 'base', 'dependency_ids' => [] },
      { 'id' => 'middle', 'dependency_ids' => ['base'] },
      { 'id' => 'app', 'dependency_ids' => ['middle'] }
    ]
    result = @checker.dependency_graph(obligations)
    assert_equal 'VALID', result[:status]
    assert_equal %w[base middle app], result[:closure]
  end

  def test_missing_duplicate_and_cyclic_dependencies_are_rejected
    missing = @checker.dependency_graph([{ 'id' => 'app', 'dependency_ids' => ['not-present'] }])
    assert_equal 'REJECTED', missing[:status]
    assert_equal 'DEPENDENCY_MISSING', missing.dig(:errors, 0, :code)

    cycle = @checker.dependency_graph([
      { 'id' => 'a', 'dependency_ids' => ['b'] }, { 'id' => 'b', 'dependency_ids' => ['a'] }
    ])
    assert_equal 'DEPENDENCY_CYCLE', cycle.dig(:errors, 0, :code)

    duplicate = @checker.dependency_graph([
      { 'id' => 'same', 'dependency_ids' => [] }, { 'id' => 'same', 'dependency_ids' => [] }
    ])
    assert_equal 'DEPENDENCY_ID_INVALID', duplicate.dig(:errors, 0, :code)
  end

  def test_only_independently_proved_and_nonsynthetic_reports_can_reach_replay
    report = { schema: 3, status: 'SMT_VALID', complete: false, independent_checker: false,
               target: ['T48Fixture.method'], input_manifest: [], expected_keys: [], checked_keys: [],
               goal_digest: 'a' * 64, checker_digest: 'b' * 64, environment_digest: 'c' * 64,
               proof_ref: [], tcb: ['Lean'], obligations: [] }
    manifest = { schema: 1, artifact_kind: 'release_source', targets: ['T48Fixture.method'],
                 source_manifest: [], expected_keys: [], allowed_axiom_types: {} }
    result = @checker.check(report: report, manifest: manifest)
    assert_equal 'UNKNOWN', result[:status]
    assert_equal 'REPORT_NOT_PROVED', result.dig(:errors, 0, :code)

    manifest[:artifact_kind] = 'synthetic_fixture'
    rejected = @checker.check(report: report, manifest: manifest)
    assert_equal 'REJECTED', rejected[:status]
    assert_equal 'SYNTHETIC_INPUT_FORBIDDEN', rejected.dig(:errors, 0, :code)

    manifest[:artifact_kind] = 'release_source'
    report[:schema] = 2
    old_schema = @checker.check(report: report, manifest: manifest)
    assert_equal 'REPORT_SCHEMA_UNSUPPORTED', old_schema.dig(:errors, 0, :code)
  end

  def test_real_source_proof_candidate_replays_without_public_promotion
    source = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    report = RubyVow::Core.check(source, replay_candidate: true)
    assert_equal 'SMT_VALID', report[:status], report[:errors].inspect
    assert_equal false, report[:independent_checker]
    assert_equal 'CANDIDATE_REPLAYED', report.dig(:candidate_replay, :status)
    assert_equal true, report.dig(:candidate_replay, :valid)

    manifest = {
      schema: 1, artifact_kind: 'release_source', synthetic_fixture: false,
      targets: report[:target], source_manifest: report[:input_manifest],
      expected_keys: report[:expected_keys],
      allowed_axiom_types: RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES
    }
    result = @checker.check(report: report, manifest: manifest)
    assert_equal 'UNKNOWN', result[:status], result.inspect
    assert_equal 'REPORT_NOT_PROVED', result.dig(:errors, 0, :code)
    candidate_obligations = JSON.parse(JSON.generate(report[:obligations]))
    assert_nil @checker.replay_evidence(candidate_obligations, manifest)

    untrusted_claim = Marshal.load(Marshal.dump(report))
    untrusted_claim[:status] = 'PROVED'
    untrusted_claim[:complete] = true
    untrusted_claim[:independent_checker] = true
    untrusted_claim[:replay_result] = 'PROVED'
    no_approval = @checker.check(report: untrusted_claim, manifest: manifest, trusted_checker_digest: nil)
    assert_equal 'TRUSTED_CHECKER_APPROVAL_MISSING', no_approval.dig(:errors, 0, :code)

    omitted_target = @checker.check(report: report, manifest: manifest.merge(targets: []))
    assert_equal 'REPORT_NOT_PROVED', omitted_target.dig(:errors, 0, :code)

    changed_type = manifest[:allowed_axiom_types].dup
    changed_type[changed_type.keys.first] = 'unapproved changed axiom type'
    type_swap = @checker.check(report: report, manifest: manifest.merge(allowed_axiom_types: changed_type))
    assert_equal 'REPORT_NOT_PROVED', type_swap.dig(:errors, 0, :code)
  end

  def test_replayed_proof_cannot_be_replaced_with_a_different_claim
    source = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    report = RubyVow::Core.check(source, replay_candidate: true)
    assert_equal 'SMT_VALID', report[:status], report[:errors].inspect
    item = report[:obligations].first
    item[:status] = 'PROVED'
    item[:evidence][:lean_source] = item[:evidence][:lean_source].sub(
      'theorem rubyvow_post_1 (balance : Int) (amount : Int) (hpre : (((balance ≥ 0) ∧ (amount > 0)) ∧ (amount ≤ balance))) : ((balance - amount) = (balance - amount)) := by simp_all <;> omega',
      'theorem rubyvow_post_1 (balance : Int) (amount : Int) (hpre : (((balance ≥ 0) ∧ (amount > 0)) ∧ (amount ≤ balance))) : True := by trivial')
    item[:artifact_digest] = Digest::SHA256.hexdigest(item[:evidence][:lean_source])
    report[:proof_ref].each { |ref| ref[:artifact_digest] = item[:artifact_digest] }
    replay = RubyVow::EvidenceChecker.verify_isolated(source, report)
    refute replay[:valid]
    assert replay[:errors].any?
    manifest = {
      schema: 1, artifact_kind: 'release_source', synthetic_fixture: false,
      targets: report[:target], source_manifest: report[:input_manifest],
      expected_keys: report[:expected_keys],
      allowed_axiom_types: RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES
    }
    rejected = @checker.check(report: report, manifest: manifest)
    assert_equal 'UNKNOWN', rejected[:status]
    assert_equal 'REPORT_NOT_PROVED', rejected.dig(:errors, 0, :code)
  end
end
