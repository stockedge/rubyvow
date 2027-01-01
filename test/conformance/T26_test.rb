# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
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

  def test_typed_quantifier_proofs_support_bool_string_and_set_domains
    checker = RubyVow::Verification::Lean.new
    cases = [
      ['forall([true, false]) { |value| value == true || value == false }', true],
      ['exists(["red", "blue"]) { |value| value == "blue" }', true],
      ['exists([:red, :blue]) { |value| value == :blue }', true],
      ['forall(["red", "blue"].to_set) { |value| value != "" }', true]
    ]
    cases.each do |source, expected|
      expression = FC::Expression.new(source)
      assert expression.evaluate, source
      result = checker.check(expression.lean_quantifier_source(expected: expected), timeout_seconds: 180)
      assert result[:valid], "#{source}: #{result[:output]}"
      assert_empty result[:used_axioms] - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys
    end
  end

  def test_quantifier_type_mismatch_and_heterogeneous_domains_fail_closed
    assert_raises(ArgumentError) do
      FC::Expression.new('forall([1, true]) { |value| value == 1 }').lean_quantifier_source(expected: true)
    end
    assert_raises(ArgumentError) do
      FC::Expression.new('forall(["red"]) { |value| value > 1 }').lean_quantifier_source(expected: true)
    end
  end

  def test_map_fetch_domain_proof_is_bound_to_literal_source_and_lean
    source = '{"a" => 7, "b" => 8}.fetch("a")'
    expression = FC::Expression.new(source)
    checker = RubyVow::Verification::Lean.new
    report = expression.fetch_domain_report(lean_checker: checker)

    assert_equal 'PROVED', report.fetch('status'), report.inspect
    assert_equal 's:61', report.fetch('fetch_key')
    assert_equal %w[s:61 s:62], report.fetch('domain_keys')
    assert_equal Digest::SHA256.hexdigest(source.b), report.fetch('source_digest')
    assert_equal 'kernel_checked', report.fetch('assurance')
    assert_empty report.fetch('used_axioms') - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys
    assert_equal 'PROVED', expression.replay_fetch_domain_report(source, report, lean_checker: checker).fetch('status')
  end

  def test_map_fetch_domain_absence_and_unsupported_domains_fail_closed
    checker = RubyVow::Verification::Lean.new
    absent = FC::Expression.new('{"a" => 7}.fetch("missing")').fetch_domain_report(lean_checker: checker)
    assert_equal 'REFUTED', absent.fetch('status')
    assert_equal 'FETCH_KEY_ABSENT', absent.fetch('reason_codes').first
    assert_equal 's:6d697373696e67', absent.dig('counterexample', 'fetch_key')

    empty_absent = FC::Expression.new('{}.fetch(1)').fetch_domain_report(lean_checker: checker)
    assert_equal 'REFUTED', empty_absent.fetch('status')
    assert_empty empty_absent.dig('counterexample', 'domain_keys')

    dynamic_map = FC::Expression.new('mapping.fetch("a")').fetch_domain_report(lean_checker: checker)
    computed_key = FC::Expression.new('{"a" => 7}.fetch(key)').fetch_domain_report(lean_checker: checker)
    unsupported_key = FC::Expression.new('{Object.new => 7}.fetch(1.5)').fetch_domain_report(lean_checker: checker)
    [dynamic_map, computed_key, unsupported_key].each do |report|
      assert_equal 'UNKNOWN', report.fetch('status')
      refute report.fetch('complete')
    end
  end

  def test_map_fetch_domain_supports_structured_immutable_literal_keys
    checker = RubyVow::Verification::Lean.new
    float_key = FC::Expression.new('{1.5 => 7}.fetch(1.5)').fetch_domain_report(lean_checker: checker)
    assert_equal 'PROVED', float_key.fetch('status'), float_key.inspect
    symbol_key = FC::Expression.new('{:ready => 7}.fetch(:ready)').fetch_domain_report(lean_checker: checker)
    assert_equal 'PROVED', symbol_key.fetch('status'), symbol_key.inspect

    source = '{["a", 1] => 7, ["b", 2] => 8}.fetch(["b", 2])'
    report = FC::Expression.new(source).fetch_domain_report(lean_checker: checker)
    assert_equal 'PROVED', report.fetch('status'), report.inspect
    assert_equal 'q:[4:s:623:i:2]', report.fetch('fetch_key')

    absent = FC::Expression.new('{["a", 1] => 7}.fetch(["b", 2])').fetch_domain_report(lean_checker: checker)
    assert_equal 'REFUTED', absent.fetch('status')
    assert_equal 'FETCH_KEY_ABSENT', absent.fetch('reason_codes').first

    unsupported = FC::Expression.new('{[Object.new] => 7}.fetch(["b"])').fetch_domain_report(lean_checker: checker)
    assert_equal 'UNKNOWN', unsupported.fetch('status')
  end

  def test_map_fetch_domain_replay_rejects_stale_source_and_tampered_domain
    checker = RubyVow::Verification::Lean.new
    source = '{"a" => 7}.fetch("a")'
    expression = FC::Expression.new(source)
    report = expression.fetch_domain_report(lean_checker: checker)

    stale = expression.replay_fetch_domain_report('{"b" => 7}.fetch("a")', report, lean_checker: checker)
    assert_equal 'STALE', stale.fetch('status')

    tampered = report.merge('domain_keys' => ['s:62'])
    replayed = expression.replay_fetch_domain_report(source, tampered, lean_checker: checker)
    assert_equal 'STALE', replayed.fetch('status')

    digest_mismatch = expression.fetch_domain_report(lean_checker: checker, expected_source_digest: '0' * 64)
    assert_equal 'STALE', digest_mismatch.fetch('status')

    invoked = false
    malicious_report = Hash.new { invoked = true; raise 'report default proc ran' }
    assert_equal 'STALE', expression.replay_fetch_domain_report(source, malicious_report, lean_checker: checker).fetch('status')
    refute invoked
  end

  def test_map_fetch_domain_does_not_trust_a_checker_double
    fake_checker = Object.new
    fake_checker.define_singleton_method(:check) { |_source| { valid: true, used_axioms: [] } }
    report = FC::Expression.new('{"a" => 7}.fetch("a")').fetch_domain_report(lean_checker: fake_checker)
    assert_equal 'UNKNOWN', report.fetch('status')
    assert_equal 'FETCH_DOMAIN_CHECKER_UNTRUSTED', report.fetch('reason_codes').first
  end

  def test_core_reports_fetch_domain_separately_without_promoting_contract_proof
    source = <<~RBV
      # rubyvow: 1.1
      verified def fetch_value() -> Integer
        ensures result == 7
        {"a" => 7}.fetch("a")
      end
    RBV
    report = core_check_source(source)

    check = report.fetch(:finite_collection_checks).fetch(0)
    assert_equal 'PROVED', check.fetch(:status)
    assert_equal 'source-derived literal Map key-domain membership', check.fetch(:scope)
    assert_equal false, check.fetch(:whole_contract_proved)
    assert_equal false, check.fetch(:promotion_eligible)
    assert_equal report.fetch(:policy_digest), check.fetch(:source_digest)
    refute_equal 'PROVED', report.fetch(:status)
  end

  def test_fetch_domain_status_blocks_overall_proved_and_smt_results
    unknown = [{ status: 'UNKNOWN' }]
    refuted = [{ status: 'REFUTED' }]
    proved = [{ status: 'PROVED' }]

    assert_equal 'UNKNOWN', RubyVow::Core.apply_fetch_domain_status('PROVED', unknown)
    assert_equal 'UNKNOWN', RubyVow::Core.apply_fetch_domain_status('SMT_VALID', unknown)
    assert_equal 'REFUTED', RubyVow::Core.apply_fetch_domain_status('PROVED', refuted)
    assert_equal 'REFUTED', RubyVow::Core.apply_fetch_domain_status('SMT_VALID', refuted)
    assert_equal 'PROVED', RubyVow::Core.apply_fetch_domain_status('PROVED', proved)
    assert_equal 'UNKNOWN', RubyVow::Core.apply_fetch_domain_status('UNKNOWN', unknown)
  end

  def test_core_keeps_absent_and_unsupported_source_fetches_unproved
    absent_source = <<~RBV
      # rubyvow: 1.1
      verified def absent() -> Integer
        ensures result == 7
        {"a" => 7}.fetch("missing")
      end
    RBV
    absent = core_check_source(absent_source)
    assert_equal 'REFUTED', absent.dig(:finite_collection_checks, 0, :status)
    refute_equal 'PROVED', absent.fetch(:status)

    dynamic_source = <<~RBV
      # rubyvow: 1.1
      verified def dynamic(key: String) -> Integer
        ensures result == 7
        {"a" => 7}.fetch(key)
      end
    RBV
    dynamic = core_check_source(dynamic_source)
    assert_equal 'UNKNOWN', dynamic.dig(:finite_collection_checks, 0, :status)
    assert_equal false, dynamic.dig(:finite_collection_checks, 0, :promotion_eligible)
    refute_equal 'PROVED', dynamic.fetch(:status)
  end

  def core_check_source(source)
    Dir.mktmpdir('rubyvow-fetch-domain-') do |root|
      path = File.join(root, 'fetch.rbv')
      File.write(path, source)
      RubyVow::Core.check(path)
    end
  end
end
