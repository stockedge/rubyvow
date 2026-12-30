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
  end
end
