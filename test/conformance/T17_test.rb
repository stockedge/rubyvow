# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T17SourceEquivalenceTest < Minitest::Test
  def setup
    flunk 'T17 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def paths(name)
    File.expand_path("T17_#{name}.rb", __dir__)
  end

  def test_early_return_rewrite_is_equivalent
    report = RubyVow::Core.equivalent(paths('original'), paths('rewritten'), target_a: 'T17Rule.original', target_b: 'T17Rule.rewritten')
    assert_equal 'SMT_VALID', report[:status], report.inspect
    obligation = report[:obligations].first
    assert_equal 'SMT_VALID', obligation[:status]
    assert_equal 'unsat', obligation.dig(:evidence, :z3).lines.last.strip
    assert_equal :unsat, RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)\n(declare-const x Int)\n(assert (not (= #{obligation.dig(:evidence, :left_smt)} #{obligation.dig(:evidence, :right_smt)})))")[:status]
    assert_includes obligation.dig(:evidence, :left_smt), 'ite'
    assert_includes obligation.dig(:evidence, :right_smt), 'ite'
  end

  def test_inverted_condition_has_a_source_replayed_counterexample
    report = RubyVow::Core.equivalent(paths('original'), paths('inverted'), target_a: 'T17Rule.original', target_b: 'T17Rule.inverted')
    assert_equal 'REFUTED', report[:status]
    cex = report.dig(:obligations, 0, :counterexample)
    refute_nil cex
    left = RubyVow::IR::RubyFlow.from_file(paths('original'), 'T17Rule.original')
    right = RubyVow::IR::RubyFlow.from_file(paths('inverted'), 'T17Rule.inverted')
    assert_equal cex['left_result'], left.evaluate('x' => cex['x'])
    assert_equal cex['right_result'], right.evaluate('x' => cex['x'])
    refute_equal cex['left_result'], cex['right_result']
    load paths('original')
    load paths('rewritten')
    load paths('inverted')
    assert_equal cex['left_result'], T17Rule.original(cex['x'])
    assert_equal cex['right_result'], T17Rule.inverted(cex['x'])
  end
end
