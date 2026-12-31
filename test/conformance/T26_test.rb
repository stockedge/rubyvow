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
    assert_equal [2, 5], repeated.to_set.values
    assert_equal [], FC::Sequence.new([]).to_set.values
    assert_equal 2, repeated.to_set.size
    assert repeated.to_set.include?(5)
    assert FC::Sequence.new([2, 5]).subset_of?(repeated.to_set)
    assert FC::FiniteSet.new([2, 5]).subset_of?(repeated)
    assert FC::Sequence.new([9]).disjoint?(repeated)
    assert FC::FiniteSet.new([9]).disjoint?(repeated.to_set)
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

    source_key = +'mutable-key'
    source_value = +'mutable-value'
    immutable = FC::FiniteMap.new(source_key => source_value)
    source_key.replace('changed-key')
    source_value.replace('changed-value')
    assert_equal 'mutable-value', immutable.fetch('mutable-key')
    assert_equal ['mutable-key'], immutable.keys.values
    assert immutable.fetch('mutable-key').frozen?
  end

  def test_prism_lowered_collection_and_quantifier_syntax
    xs = FC::Sequence.new([1, 2, 3])
    assert_equal 6, FC::Expression.new('xs.sum').evaluate('xs' => xs)
    assert_equal 3, FC::Expression.new('xs.take(2).sum').evaluate('xs' => xs)
    assert FC::Expression.new('forall(xs) { |x| x > 0 }').evaluate('xs' => xs)
    assert FC::Expression.new('forall([]) { |x| x > 0 }').evaluate
    assert FC::Expression.new('exists([1, 2]) { |x| x == 2 }').evaluate
    refute FC::Expression.new('exists([1, 2]) { |x| x > 2 }').evaluate
    refute FC::Expression.new('exists([]) { |x| x > 0 }').evaluate
    assert FC::Expression.new('forall(xs.to_set) { |x| x > 0 }').evaluate('xs' => xs)
    assert_raises(ArgumentError) do
      FC::Expression.new('forall([1, 2, 3]) { |x, y| x > 0 }').evaluate
    end
    map = FC::Expression.new('{"a" => 7, "b" => 8}').evaluate
    assert_equal %w[a b], map.keys.values
    assert_equal 8, map.fetch('b')
    assert map.key?('a')
    refute map.key?('missing')
    assert FC::Expression.new('implies(false, false)').evaluate
    assert FC::Expression.new('iff(true, true)').evaluate
    assert_raises(TypeError) { xs.forall { |_x| 1 } }
    assert_raises(TypeError) { FC::Expression.new('forall([1]) { |x| x && true }').evaluate }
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

  def test_source_derived_quantifier_proofs_cover_arbitrary_lists_and_reject_mutations
    source = FC::Expression.new('forall([1, 2, 3]) { |value| value > 0 && value < 4 }').lean_quantifier_source(expected: true)
    lean = RubyVow::Verification::Lean.new.check(source, timeout_seconds: 180)
    assert lean[:valid], lean[:output]
    assert_includes lean[:output], 'rubyvow_forall_spec'
    assert_includes lean[:output], 'rubyvow_exists_spec'
    assert_includes lean[:output], 'rubyvow_forall_empty'
    assert_includes lean[:output], 'rubyvow_exists_empty'
    assert_equal [], lean[:used_axioms] - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys

    mutated = FC::Expression.new('forall([0, 1, 2]) { |value| value > 0 }').lean_quantifier_source(expected: true)
    rejected = RubyVow::Verification::Lean.new.check(mutated, timeout_seconds: 180)
    refute rejected[:valid]
    assert_match(/false|failed|unsolved/i, rejected[:output])
  end
end
