# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/analysis/yield_counts'

class YieldCountsTest < Minitest::Test
  def analyze(body, bound: 'once', contract: nil)
    source = "class Worker\n def run(x)\n #{body}\n end\nend"
    RubyVow::Analysis::YieldCounts.analyze(source, target: 'Worker#run', bound: bound, contract: contract)
  end

  def test_once_yield_reports_normal_and_exceptional_exits
    report = analyze('yield x')
    assert_equal 'TESTED', report['status']
    assert_equal [1], report['normal_counts']
    assert_equal %w[block_exception nonlocal_exit yield_missing_block], report['exit_traces'].map { |e| e['kind'] }.sort
    refute report['complete']
  end

  def test_feasible_zero_path_refutes_once
    report = analyze('yield x if x', bound: 'once')
    assert_equal 'REFUTED', report['status']
    assert_equal [0, 1], report['normal_counts']
  end

  def test_correlated_complementary_guards
    report = analyze("if x\n yield x\nend\nunless x\n yield x\nend")
    assert_equal 'TESTED', report['status']
    assert_equal [1], report['normal_counts']
  end

  def test_integer_type_contract_excludes_false_branch
    report = analyze('yield x if x', contract: { params: 'x: Integer', clauses: [] })
    assert_equal 'TESTED', report['status']
    assert_equal [1], report['normal_counts']
  end

  def test_nested_yields_count_each_yield_invocation
    report = analyze('yield(yield(x))')
    assert_equal 'REFUTED', report['status']
    assert_equal [2], report['normal_counts']
  end

  def test_receiver_yield_call_is_unknown_and_is_not_counted_as_yield
    source = "class Y\n def f(x)\n obj.yield(x)\n end\nend"
    report = RubyVow::Analysis::YieldCounts.analyze(source, target: 'Y#f', bound: 'once')
    assert_equal 'UNKNOWN', report['status']
    assert_equal [0], report['normal_counts']
  end

  def test_requires_truthy_local_and_unsatisfiable_precondition_are_conservative
    contract = { params: [{ name: 'x', type: 'Bool' }], clauses: [{ kind: 'requires', text: 'x' }] }
    report = analyze('yield if x', contract: contract)
    assert_equal 'TESTED', report['status']
    assert_equal [1], report['normal_counts']
    impossible = { params: [{ name: 'x', type: 'Bool' }], clauses: [{ kind: 'requires', text: 'false' }] }
    assert_equal 'UNKNOWN', analyze('yield if x', contract: impossible)['status']
  end

  def test_return_yield_is_counted_and_prior_return_skips_later_ensure
    returned_yield = analyze('return yield(x)')
    assert_equal 'TESTED', returned_yield['status']
    assert_equal [1], returned_yield['normal_counts']
    unreachable_ensure = analyze("return\nbegin\n yield x\nensure\n yield x\nend", bound: 'once')
    assert_equal 'REFUTED', unreachable_ensure['status']
    assert_equal [0], unreachable_ensure['normal_counts']
  end

  def test_literal_assignment_preserves_guard_truth
    truthy = analyze("x = true\nyield if x")
    assert_equal 'TESTED', truthy['status']
    assert_equal [1], truthy['normal_counts']
    falsey = analyze("x = false\nyield if x")
    assert_equal 'REFUTED', falsey['status']
    assert_equal [0], falsey['normal_counts']
  end

  def test_only_first_yield_can_fail_for_missing_block
    report = analyze("yield x\nyield x", bound: 'many')
    missing = report['exit_traces'].select { |entry| entry['kind'] == 'yield_missing_block' }
    assert_equal 1, missing.length
    assert_equal 0, missing.first['yield_count']
  end

  def test_ensure_return_keeps_missing_block_count_at_zero
    report = analyze("begin\n yield x\nensure\n return 0\nend")
    assert_equal 'REFUTED', report['status']
    assert_equal [0, 1], report['normal_counts']
    assert_equal ['return'], report['exit_traces'].map { |entry| entry['kind'] }.uniq
  end

  def test_present_block_stays_present_after_earlier_yield_exit
    report = analyze("begin\n yield x\nensure\n yield x\nend", bound: 'many')
    missing = report['exit_traces'].select { |entry| entry['kind'] == 'yield_missing_block' }
    assert_equal 1, missing.length
    assert_equal 0, missing.first['yield_count']
  end

  def test_unknown_assignment_cannot_create_a_refutation
    report = analyze("x = y\nyield if x\nyield unless y", bound: 'once')
    assert_equal 'UNKNOWN', report['status']
  end

  def test_path_budget_is_enforced_during_expansion
    body = Array.new(12) { "if predicate; yield; end" }.join("\n")
    report = analyze(body, bound: 'many')
    assert_equal 'UNKNOWN', report['status']
    assert_equal false, report['complete']
  end

  def test_default_parameter_yield_is_unknown
    source = "class Worker\n def run(x = yield)\n x\n end\nend"
    report = RubyVow::Analysis::YieldCounts.analyze(source, target: 'Worker#run', bound: 'once')
    assert_equal 'UNKNOWN', report['status']
  end

  def test_return_raise_and_short_circuit
    report = analyze("return 1 unless x\nyield x", bound: 'once')
    assert_equal 'REFUTED', report['status']
    assert_equal [0, 1], report['normal_counts']
    assert_includes report['exit_traces'].map { |e| e['kind'] }, 'return'
    raised = analyze("raise 'bad' if x\nyield x")
    assert_includes raised['exit_traces'].map { |e| e['kind'] }, 'explicit_raise'
    short = analyze('x && yield(x)', bound: 'at_most_once')
    assert_equal [0, 1], short['normal_counts']
  end

  def test_loops_rescue_ensure_and_unknown_preconditions_fail_closed
    ["begin\n yield x\nrescue\n yield x\nend", "while x\n yield x\nend"].each do |body|
      assert_equal 'UNKNOWN', analyze(body)['status']
    end
    assert_equal 'TESTED', analyze("begin\n yield x\nensure\n x\nend")['status']
    contract = { params: 'x: Integer', clauses: [{ kind: 'requires', text: 'x > 0' }] }
    assert_equal 'UNKNOWN', analyze('yield x if x', contract: contract)['status']
  end

  def test_ambiguous_target_is_unknown
    source = "def run; yield; end\ndef run; yield; end"
    report = RubyVow::Analysis::YieldCounts.analyze(source, target: 'run', bound: 'once')
    assert_equal 'UNKNOWN', report['status']
    assert_equal ['YIELD_TARGET_AMBIGUOUS'], report['reasons']
  end
end
