# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/core'

class T26FiniteCollectionsTest < Minitest::Test
  FC = RubyVow::Analysis::FiniteCollections

  def test_sequence_order_duplicates_empty_sum_and_take_bounds
    empty = FC::Sequence.new([])
    repeated = FC::Sequence.new([2, 2, 5])
    assert_equal 0, empty.sum
    assert_equal [2, 2, 5], repeated.values
    assert_equal [2, 2], repeated.take(2).values
    assert_equal [], repeated.take(0).values
    assert_equal [2, 5], repeated.to_set
    assert FC::Sequence.new([2, 5]).subset_of?(repeated)
    assert FC::Sequence.new([9]).disjoint?(repeated)
    assert_raises(RangeError) { repeated.take(-1) }
    assert_raises(RangeError) { repeated.take(4) }
  end

  def test_finite_map_distinguishes_absent_keys_and_fetches_present_values
    map = FC::FiniteMap.new('a' => 7, 'b' => 8)
    assert map.key?('a')
    refute map.key?('missing')
    assert_equal 7, map.fetch('a')
    assert_equal %w[a b], map.keys.values
    assert_raises(KeyError) { map.fetch('missing') }
  end

  def test_prism_lowered_collection_and_quantifier_syntax
    xs = FC::Sequence.new([1, 2, 3])
    assert_equal 6, FC::Expression.new('xs.sum').evaluate('xs' => xs)
    assert_equal 3, FC::Expression.new('xs.take(2).sum').evaluate('xs' => xs)
    assert FC::Expression.new('forall(xs) { |x| x > 0 }').evaluate('xs' => xs)
    refute FC::Expression.new('exists([]) { |x| x > 0 }').evaluate
    assert FC::Expression.new('implies(false, false)').evaluate
    assert FC::Expression.new('iff(true, true)').evaluate
    assert_raises(TypeError) { xs.forall { |_x| 1 } }
  end

  def test_lean_proves_sum_concatenation_and_duplicate_removal_mutation_is_refuted
    source = FC.lean_sum_append_source
    lean = RubyVow::Verification::Lean.new.check(source)
    assert lean[:valid], lean[:output]
    values = [3, 3, 4]
    original_sum = FC::Sequence.new(values).sum
    mutated_sum = FC.deduplicating_sum(values)
    assert_equal 10, original_sum
    assert_equal 7, mutated_sum
    refute_equal original_sum, mutated_sum
  end
end
