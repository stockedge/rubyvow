# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T27LoopInvariantTest < Minitest::Test
  def test_canonical_sum_loop_is_proved_for_arbitrary_finite_integer_sequences
    result = RubyVow::Verification::LoopChecker.new.check(loop_source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)
    assert_includes result[:obligations].first.dig(:evidence, :lean_source), 'theorem rubyvow_loop_sum'
    refute_includes result[:obligations].first.dig(:evidence, :used_axioms), 'sorryAx'
  end

  def test_initial_accumulator_shift_has_a_replayed_counterexample
    mutant = loop_source.sub('acc = 0', 'acc = 1')
    result = RubyVow::Verification::LoopChecker.new.check(mutant)
    assert_equal 'REFUTED', result[:status]
    assert_equal({ sequence: [0], actual_result: 1, expected_result: 0 }, result.dig(:obligations, 0, :counterexample))
  end

  def test_each_with_index_lowering_proves_the_same_arbitrary_length_sum
    source = loop_source.sub("        i = 0\n", '').sub("        while i < xs.size\n", "        xs.each_with_index do |x, i|\n").sub("          invariant 0 <= i && i <= original.size\n", "          invariant 0 <= i && i < original.size\n").sub('          acc = acc + xs[i]', '          acc = acc + x').sub("          i = i + 1\n", '')
    result = RubyVow::Verification::LoopChecker.new.check(source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert result[:obligations].first.dig(:evidence, :lean_valid)
  end

  def test_missing_decrease_bad_invariant_and_out_of_bounds_mutants_are_rejected
    missing_decrease = loop_source.lines.reject { |line| line.strip.start_with?('decreases ') }.join
    assert_includes RubyVow::Verification::LoopChecker.new.check(missing_decrease).dig(:errors).map { |e| e[:code] }, 'MISSING_DECREASES'

    bad_invariant = loop_source.sub('0 <= i && i <= original.size', '0 <= i')
    assert_includes RubyVow::Verification::LoopChecker.new.check(bad_invariant).dig(:errors).map { |e| e[:code] }, 'MISSING_INVARIANT'

    out_of_bounds = loop_source.sub('xs[i]', 'xs[i + 1]')
    assert_includes RubyVow::Verification::LoopChecker.new.check(out_of_bounds).dig(:errors).map { |e| e[:code] }, 'UNSUPPORTED_LOOP'
  end

  def test_ghost_escape_cyclic_lemma_and_axiom_are_rejected
    ghost_escape = loop_source.sub("  acc\nend", "  original\nend")
    assert_includes RubyVow::Verification::LoopChecker.new.check(ghost_escape).dig(:errors).map { |e| e[:code] }, 'GHOST_ESCAPE'
    assert_includes RubyVow::Verification::LoopChecker.new.check("lemma loop_lemma\n  loop_lemma\nend\n#{loop_source}").dig(:errors).map { |e| e[:code] }, 'CYCLIC_LEMMA'
    assert_includes RubyVow::Verification::LoopChecker.new.check("axiom unsafe : True\n#{loop_source}").dig(:errors).map { |e| e[:code] }, 'UNAPPROVED_AXIOM'
  end

  private

  def loop_source
    <<~RBV
      total def sum(xs: Seq[Integer]) -> Integer
        pure
        ensures result == xs.sum
        ghost original = xs
        i = 0
        acc = 0
        while i < xs.size
          invariant 0 <= i && i <= original.size
          invariant acc == original.take(i).sum
          decreases original.size - i
          acc = acc + xs[i]
          i = i + 1
        end
        acc
      end
    RBV
  end
end
