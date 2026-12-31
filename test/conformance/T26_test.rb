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

  def test_collection_snapshots_recursively_copy_nested_aliases_and_map_keys
    nested = +'before'
    source = [nested]
    sequence = FC::Sequence.new([source])
    set = FC::FiniteSet.new([source])

    key_child = [+'key-before']
    key = [:nested, key_child]
    value_child = [+'value-before']
    map = FC::FiniteMap.new(key => value_child)

    nested.replace('after')
    key_child.first.replace('key-after')
    value_child.first.replace('value-after')

    assert_equal [['before']], sequence.values
    assert_equal [['before']], set.values
    assert_equal ['value-before'], map.fetch([:nested, ['key-before']])
    assert_equal [:nested, ['key-before']], map.keys.values.first
    refute nested.frozen?
    refute key_child.first.frozen?
    refute value_child.first.frozen?
  end

  def test_collection_constructors_reject_custom_objects_without_freezing_them
    item_type = Struct.new(:children)
    item = item_type.new([1])

    assert_raises(TypeError) { FC::Sequence.new([item]) }
    assert_raises(TypeError) { FC::FiniteSet.new([item]) }
    assert_raises(TypeError) { FC::FiniteMap.new('item' => item) }
    assert_raises(TypeError) { FC::FiniteMap.new(item => 1) }
    refute item.frozen?
    item.children << 2
    assert_equal [1, 2], item.children
  end

  def test_collection_constructors_reject_cycles_in_values_and_keys
    array_cycle = []
    array_cycle << array_cycle
    hash_cycle = {}
    hash_cycle['self'] = hash_cycle

    assert_raises(TypeError) { FC::Sequence.new([array_cycle]) }
    assert_raises(TypeError) { FC::FiniteSet.new([hash_cycle]) }
    assert_raises(TypeError) { FC::FiniteMap.new('cycle' => array_cycle) }

    cyclic_key = []
    cyclic_key << cyclic_key
    # Ruby duplicates and freezes Array hash keys, but leaves this nested cycle
    # reachable through the original array object.
    source = {}
    source[cyclic_key] = :value
    assert_raises(TypeError) { FC::FiniteMap.new(source) }
  end

  def test_identity_hashes_fail_closed
    source = {}.compare_by_identity
    source[+'same'] = 1
    source[+'same'] = 2

    assert_raises(TypeError) { FC::FiniteMap.new(source) }
    assert_raises(TypeError) { FC::Sequence.new([source]) }
  end

  def test_nested_rubyvow_collections_are_snapshotted_and_structurally_hashable
    first_sequence = FC::Sequence.new([1, FC::Sequence.new([2, 'x'])])
    equal_sequence = FC::Sequence.new([1, FC::Sequence.new([2, 'x'])])
    refute_same first_sequence, FC::Sequence.new([1, FC::Sequence.new([2, 'x'])])
    assert_equal first_sequence, equal_sequence
    assert_equal first_sequence.hash, equal_sequence.hash

    first_set = FC::FiniteSet.new([:a, :b])
    equal_set = FC::FiniteSet.new([:b, :a, :a])
    assert_equal first_set, equal_set
    assert_equal first_set.hash, equal_set.hash

    nested_map = FC::FiniteMap.new(FC::Sequence.new([1, 2]) => first_set)
    assert_equal first_set, nested_map.fetch(FC::Sequence.new([1, 2]))
    assert_equal nested_map, FC::FiniteMap.new(FC::Sequence.new([1, 2]) => equal_set)
    assert_equal nested_map.hash, FC::FiniteMap.new(FC::Sequence.new([1, 2]) => equal_set).hash

    deduplicated = FC::FiniteSet.new([first_sequence, equal_sequence])
    assert_equal 1, deduplicated.size
    nested_key_map = FC::FiniteMap.new(first_sequence => :kept)
    assert_equal :kept, nested_key_map.fetch(equal_sequence)
  end

  def test_unregistered_or_mutable_rubyvow_collection_instances_are_rejected
    forged = FC::Sequence.allocate
    forged.instance_variable_set(:@values, [].freeze)
    forged.freeze
    assert_raises(TypeError) { FC::Sequence.new([forged]) }

    mutable = FC::FiniteSet.allocate
    mutable.instance_variable_set(:@values, [].freeze)
    assert_raises(TypeError) { FC::Sequence.new([mutable]) }
  end

  def test_singleton_methods_and_hash_defaults_fail_closed_without_invocation
    calls = 0
    custom_array = []
    custom_array.define_singleton_method(:map) do |&block|
      calls += 1
      super(&block)
    end
    assert_raises(TypeError) { FC::Sequence.new(custom_array) }
    assert_equal 0, calls

    default_hash = Hash.new { calls += 1; raise 'default proc ran' }
    default_hash['present'] = 1
    assert_raises(TypeError) { FC::FiniteMap.new(default_hash) }
    assert_equal 0, calls

    default_value_hash = Hash.new([])
    default_value_hash['present'] = 1
    assert_raises(TypeError) { FC::FiniteMap.new(default_value_hash) }

    key = Object.new
    source = { key => 1 }
    key.define_singleton_method(:hash) { raise 'custom hash ran' }
    assert_raises(TypeError) { FC::FiniteMap.new(source) }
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
