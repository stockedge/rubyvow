# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T33EffectfulEquivalenceTest < Minitest::Test
  EQUIV = RubyVow::Analysis::EffectfulEquivalence

  def setup
    flunk 'T33 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def compare(left, right, inputs: [{ 'x' => 1 }])
    EQUIV.compare(left, right, target_a: 'Rule.left', target_b: 'Rule.right', inputs: inputs)
  end

  def test_same_return_with_different_external_call_is_refuted
    left = "class Rule\n def self.left(x)\n mailer.deliver(x)\n x\n end\nend"
    right = "class Rule\n def self.right(x)\n x\n end\nend"
    result = compare(left, right)
    assert_equal 'REFUTED', result[:status]
    assert_equal ['call', 'mailer', 'deliver', [1]], result.dig(:obligations, 0, :counterexample, :left, :events, 0)
  end

  def test_call_order_and_double_yield_are_observable
    left = "class Rule\n def self.left(x)\n mailer.first(x)\n store.second(x)\n x\n end\nend"
    reversed = "class Rule\n def self.right(x)\n store.second(x)\n mailer.first(x)\n x\n end\nend"
    assert_equal 'REFUTED', compare(left, reversed)[:status]

    one_yield = "class Rule\n def self.left(x)\n yield x\n x\n end\nend"
    two_yields = "class Rule\n def self.right(x)\n yield x\n yield x\n x\n end\nend"
    result = compare(one_yield, two_yields)
    assert_equal 'REFUTED', result[:status]
    assert_equal 1, result.dig(:obligations, 0, :counterexample, :left, :events).length
    assert_equal 2, result.dig(:obligations, 0, :counterexample, :right, :events).length
  end

  def test_exception_type_and_one_sided_possible_history_are_refuted
    left = "class Rule\n def self.left(x)\n raise TypeError\n end\nend"
    right = "class Rule\n def self.right(x)\n raise ArgumentError\n end\nend"
    assert_equal 'REFUTED', compare(left, right)[:status]

    left = "class Rule\n def self.left(x)\n if x > 0\n mailer.send(x)\n else\n store.save(x)\n end\n x\n end\nend"
    right = "class Rule\n def self.right(x)\n if x > 0\n mailer.send(x)\n end\n x\n end\nend"
    result = compare(left, right, inputs: [{ 'x' => -1 }, { 'x' => 1 }])
    assert_equal 'REFUTED', result[:status]
    assert_equal({ 'x' => -1 }, result.dig(:obligations, 0, :counterexample, :input))

    # The missing history is found from the satisfiable source path even when
    # the caller supplies no examples; a concrete Prism replay is still kept.
    result = compare(left, right, inputs: [])
    assert_equal 'REFUTED', result[:status], result.inspect
    assert_equal true, result.dig(:obligations, 0, :counterexample, :mismatch)
    assert_equal 'independent Prism replay', result.dig(:obligations, 0, :counterexample, :witness_source)
  end

  def test_equivalent_branch_rewrite_is_proved_for_all_integer_inputs
    left = "class Rule\n def self.left(x)\n if x > 0\n mailer.ping(x)\n else\n mailer.ping(x)\n end\n x\n end\nend"
    right = "class Rule\n def self.right(x)\n mailer.ping(x)\n x\n end\nend"
    result = compare(left, right, inputs: (-2..2).map { |x| { 'x' => x } })
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result.dig(:obligations, 0, :evidence, :lean_valid)

    result = compare(left, right, inputs: [])
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 2, result.dig(:obligations, 0, :evidence, :path_pairs)
  end

  def test_empty_fallback_and_unobserved_external_result_remain_unknown
    left = "class Rule\n def self.left(x)\n y = x + 1\n y\n end\nend"
    right = "class Rule\n def self.right(x)\n y = x + 1\n y\n end\nend"
    empty = compare(left, right, inputs: [])
    assert_equal 'UNKNOWN', empty[:status], empty.inspect
    assert_includes empty[:reason_codes], 'NO_REPLAY_INPUTS'

    lookup = "class Rule\n def self.left(x)\n mailer.lookup(x)\n end\nend"
    lookup_right = "class Rule\n def self.right(x)\n mailer.lookup(x)\n end\nend"
    missing = compare(lookup, lookup_right, inputs: [{ 'x' => 7 }])
    assert_equal 'UNKNOWN', missing[:status], missing.inspect
    assert_includes missing[:reason_codes], 'MISSING_EXTERNAL_OBSERVATION'

    unsupported = compare("class Rule\n def self.left(x)\n helper(x)\n end\nend",
                          "class Rule\n def self.right(x)\n helper(x)\n end\nend")
    assert_equal 'UNKNOWN', unsupported[:status], unsupported.inspect
  end
end
