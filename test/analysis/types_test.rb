# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/analysis/types'
require_relative '../../lib/rubyvow/analysis/rbs_types'
require_relative '../../lib/rubyvow/analysis/override_checker'
require_relative '../../lib/rubyvow/frontend/source'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/evidence_checker'
require_relative '../../lib/rubyvow/runtime/boundary'
require_relative 'rbs_input_replay_test'

class RubyVowTypesTest < Minitest::Test
  TYPES = {
    'Natural' => { kind: 'type', base: 'Integer', refinement: 'self >= 0' },
    'Positive' => { kind: 'type', base: 'Natural', refinement: 'self > 0' },
    'TenantId' => { kind: 'newtype', base: 'Positive', refinement: nil }
  }.freeze

  def test_nullable_assignability_and_mutable_generic_invariance
    types = RubyVow::Analysis::Types
    assert types.subtype?('Integer', 'Integer?', TYPES)
    assert types.subtype?('nil', 'Integer?', TYPES)
    refute types.subtype?('Integer?', 'Integer', TYPES)
    refute types.subtype?('Array[Positive]', 'Array[Integer]', TYPES)
    refute types.subtype?('Hash[String, Positive]', 'Hash[String, Integer]', TYPES)
    assert types.subtype?('Array[Positive]', 'Array[Positive]', TYPES)
    assert types.subtype?('Positive', 'Integer', TYPES)
    refute types.subtype?('TenantId', 'Integer', TYPES)
  end

  def test_rbs_is_type_input_only_and_maps_bool_to_bool
    source = <<~RBS
      class RbsTarget
        def allowed?: (Integer) -> bool
      end
    RBS
    method = { target: 'RbsTarget#allowed?', params: [{ name: 'id', type: 'Integer' }], return_type: 'Bool', clauses: [] }
    result = RubyVow::Analysis::RBSTypes.check(source, [method])
    assert_empty result.fetch(:errors)
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch(:digest))

    mismatch = source.sub('Integer) -> bool', 'String) -> bool')
    errors = RubyVow::Analysis::RBSTypes.check(mismatch, [method]).fetch(:errors)
    assert_equal ['RBS_PARAMETER_TYPE_MISMATCH'], errors.map { |item| item.fetch(:code) }
    assert_empty method.fetch(:clauses), 'RBS must not create contracts or prove correctness'
    assert_nil RubyVow::Analysis::RBSTypes.sidecar_path('source.unknown')
  end

  def test_rbs_qualified_names_and_duplicate_method_inputs_are_rejected
    qualified = <<~RBS
      class RbsTarget::Nested
        def allowed?: () -> bool
      end
    RBS
    method = { target: 'RbsTarget::Nested#allowed?', params: [], return_type: 'Bool', clauses: [] }
    assert_empty RubyVow::Analysis::RBSTypes.check(qualified, [method]).fetch(:errors)

    duplicated = qualified + "\nclass RbsTarget::Nested\n  def allowed?: () -> bool\nend\n"
    errors = RubyVow::Analysis::RBSTypes.check(duplicated, [method]).fetch(:errors)
    assert_equal ['RBS_DUPLICATE_METHOD'], errors.map { |item| item.fetch(:code) }
  end

  def test_core_binds_rbs_bytes_into_the_input_manifest
    Dir.mktmpdir('rubyvow-rbs-input-') do |directory|
      source_path = File.join(directory, 'target.rbv')
      rbs_path = File.join(directory, 'target.rbs')
      File.write(source_path, <<~RBV)
        # rubyvow: 2.0
        class RbsTarget
          verified def self.allowed?(id: Integer) -> Bool
            pure
            ensures result == (id >= 0)
            id >= 0
          end
        end
      RBV
      File.write(rbs_path, "class RbsTarget\n  def self.allowed?: (Integer) -> bool\nend\n")

      report = RubyVow::Core.check(source_path, rbs_path: rbs_path)
      rbs_entry = report.fetch(:input_manifest).find { |item| item[:path] == File.expand_path(rbs_path) }
      assert_equal Digest::SHA256.file(rbs_path).hexdigest, rbs_entry.fetch(:digest)
      refute report.fetch(:errors).any? { |item| item[:code].to_s.start_with?('RBS_') }, report.fetch(:errors).inspect

      original_report = JSON.parse(JSON.generate(report))
      missing = Marshal.load(Marshal.dump(original_report))
      missing.fetch('input_manifest').reject! { |item| item['path'] == File.expand_path(rbs_path) }
      assert_includes RubyVow::EvidenceChecker.verify(source_path, missing).fetch(:errors), 'RBS_INPUT_MANIFEST_MISMATCH'
      duplicated = Marshal.load(Marshal.dump(original_report))
      duplicated.fetch('input_manifest') << Marshal.load(Marshal.dump(rbs_entry.transform_keys(&:to_s)))
      assert_includes RubyVow::EvidenceChecker.verify(source_path, duplicated).fetch(:errors), 'RBS_INPUT_MANIFEST_MISMATCH'
      reordered = Marshal.load(Marshal.dump(original_report))
      reordered.fetch('input_manifest').reverse!
      assert_includes RubyVow::EvidenceChecker.verify(source_path, reordered).fetch(:errors), 'RBS_INPUT_MANIFEST_MISMATCH'

      File.write(rbs_path, "class RbsTarget\n  def self.allowed?: (String) -> bool\nend\n")
      replay = RubyVow::EvidenceChecker.verify(source_path, original_report)
      refute replay.fetch(:valid)
      assert_includes replay.fetch(:errors), 'INPUT_MANIFEST_MISMATCH'
      assert_includes replay.fetch(:errors), 'RBS_REPLAY_RBS_PARAMETER_TYPE_MISMATCH'
    end
  end

  def test_nullable_control_flow_narrowing_requires_a_definite_nil_predicate
    types = RubyVow::Analysis::Types
    environment = { 'value' => 'Integer?', 'other' => 'String?' }
    assert_equal({ 'value' => 'nil', 'other' => 'String?' },
      types.narrow_branch(environment, condition: 'value.nil?', branch: :then))
    assert_equal({ 'value' => 'Integer', 'other' => 'String?' },
      types.narrow_branch(environment, condition: 'value.nil?', branch: :else))
    assert_equal({ 'value' => 'Integer', 'other' => 'String?' },
      types.narrow_branch(environment, condition: '!value.nil?', branch: :then))
    assert_equal({ 'value' => 'nil', 'other' => 'String?' },
      types.narrow_branch(environment, condition: 'value != nil', branch: :else))
    assert_equal({ 'value' => 'Integer', 'other' => 'nil' },
      types.narrow_branch(environment, condition: 'value != nil && other.nil?', branch: :then))
    assert_equal environment,
      types.narrow_branch(environment, condition: 'value.nil? || other.nil?', branch: :then)
    assert_equal environment,
      types.narrow_branch(environment, condition: 'value == other', branch: :then)
    assert_equal environment,
      types.narrow_branch(environment, condition: '!value.nil?; true', branch: :then)
    assert_equal environment,
      types.narrow_branch(environment, condition: 'value.nil? && (value = nil; true)', branch: :then)
    assert types.branch_assignable?(environment, condition: '!value.nil?', branch: :then,
      variable: 'value', actual: 'Integer')
    refute types.branch_assignable?(environment, condition: '!value.nil?', branch: :then,
      variable: 'value', actual: 'nil')
  end

  def test_refinement_and_nominal_assignability_remains_strict
    types = RubyVow::Analysis::Types
    assert types.subtype?('Positive', 'Natural', TYPES)
    assert types.subtype?('Positive', 'Integer', TYPES)
    refute types.subtype?('Integer', 'Positive', TYPES)
    refute types.subtype?('Integer?', 'Integer', TYPES)
    refute types.subtype?('nil', 'Integer', TYPES)
    refute types.subtype?('Unknown', 'Integer', TYPES)
    refute types.subtype?('Array[Positive]', 'Array[Integer]', TYPES)
    refute types.subtype?('Hash[String, Positive]', 'Hash[String, Integer]', TYPES)
    refute types.subtype?('Array[TenantId]', 'Array[Positive]', TYPES)
  end

  def test_expression_type_inference_joins_nullable_branches_without_weakening_equality
    types = RubyVow::Analysis::Types
    guarded = types.infer_expression_type('if value.nil?; 0; else; value; end', { 'value' => 'Integer?' })
    assert_equal({ status: :known, type: 'Integer' }, guarded)
    optional = types.infer_expression_type('if value.nil?; nil; else; value; end', { 'value' => 'Integer?' })
    assert_equal({ status: :known, type: 'Integer?' }, optional)
    comparison = types.infer_expression_type('value == 1', { 'value' => 'Integer?' })
    assert_equal({ status: :known, type: 'Bool' }, comparison)
    unsafe = types.infer_expression_type('value + 1', { 'value' => 'Integer?' })
    assert_equal :invalid, unsafe.fetch(:status)
  end

  def test_frontend_accepts_well_formed_array_hash_types_and_rejects_unknown_nested_types
    source = <<~RBV
      # rubyvow: 2.0
      class Collections
        verified def self.copy(values: Array[Integer], table: Hash[String, Integer]) -> Array[Integer]
          pure
          ensures result == values
          values
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('generic-types.rbv', source).parse
    assert_empty parsed.errors
    assert_equal ['Array[Integer]', 'Hash[String, Integer]'], parsed.methods.first[:params].map { |item| item[:type] }

    invalid = source.sub('Array[Integer]', 'Array[MissingType]')
    rejected = RubyVow::Frontend::Source.new('unknown-generic-type.rbv', invalid).parse
    assert rejected.errors.any? { |item| item[:code] == 'UNKNOWN_TYPE' }
  end

  def test_override_parameters_are_contravariant_and_results_covariant
    base = method_signature(['Integer'], 'Integer?')
    valid = method_signature(['Integer?'], 'Integer')
    assert_empty RubyVow::Analysis::Types.override_errors(base, valid, TYPES)

    nullable_base = method_signature(['Integer?'], 'Integer?')
    narrow_parameter = method_signature(['Integer'], 'Integer')
    assert_includes RubyVow::Analysis::Types.override_errors(nullable_base, narrow_parameter, TYPES),
      'OVERRIDE_PARAMETER_NOT_CONTRAVARIANT:x'
    wide_result = method_signature(['Integer?'], 'Integer?')
    refute_includes RubyVow::Analysis::Types.override_errors(base, wide_result, TYPES),
      'OVERRIDE_RETURN_NOT_COVARIANT'
  end

  def test_override_rejects_stronger_preconditions_weaker_posts_and_effect_expansion
    base = method_signature(['Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'x > 0' },
      { kind: 'ensures', text: 'result > 0' }
    ])
    valid = method_signature(['Integer?'], 'Positive', [
      { kind: 'pure', text: '' }, { kind: 'ensures', text: 'result > 0' },
      { kind: 'ensures', text: 'result < 10' }
    ])
    assert_empty RubyVow::Analysis::Types.override_errors(base, valid, TYPES)

    stronger = method_signature(['Integer'], 'Integer?', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'x > 0' },
      { kind: 'requires', text: 'x < 10' }, { kind: 'ensures', text: 'result > 0' }
    ])
    errors = RubyVow::Analysis::Types.override_errors(base, stronger, TYPES)
    assert_includes errors, 'OVERRIDE_PRECONDITION_STRENGTHENED'
    assert_includes errors, 'OVERRIDE_RETURN_NOT_COVARIANT'

    weakened = method_signature(['Integer?'], 'Integer', [{ kind: 'pure', text: '' }])
    errors = RubyVow::Analysis::Types.override_errors(base, weakened, TYPES)
    assert_includes errors, 'OVERRIDE_POSTCONDITION_WEAKENED'

    effectful = method_signature(['Integer?'], 'Integer', [
      { kind: 'requires', text: 'x > 0' }, { kind: 'ensures', text: 'result > 0' }
    ])
    assert_includes RubyVow::Analysis::Types.override_errors(base, effectful, TYPES),
      'OVERRIDE_EFFECT_EXPANSION'
  end

  def test_override_contract_comparison_binds_parameters_by_position_and_preserves_literals
    base = method_signature(['Integer', 'Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'left == 1 && right == 2' },
      { kind: 'ensures', text: 'result == left' }
    ])
    base[:params][0][:name] = 'left'
    base[:params][1][:name] = 'right'
    renamed = method_signature(['Integer', 'Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'first == 1 && second == 2' },
      { kind: 'ensures', text: 'result == first' }
    ])
    renamed[:params][0][:name] = 'first'
    renamed[:params][1][:name] = 'second'
    assert_empty RubyVow::Analysis::Types.override_errors(base, renamed, TYPES)

    swapped = Marshal.load(Marshal.dump(renamed))
    swapped[:clauses][1][:text] = 'second == 1 && first == 2'
    errors = RubyVow::Analysis::Types.override_errors(base, swapped, TYPES)
    assert_includes errors, 'OVERRIDE_PRECONDITION_STRENGTHENED'

    literal_base = method_signature(['String'], 'String', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'value == "a  b"' },
      { kind: 'ensures', text: 'result == value' }
    ])
    literal_base[:params][0][:name] = 'value'
    literal_child = method_signature(['String'], 'String', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'item == "a b"' },
      { kind: 'ensures', text: 'result == item' }
    ])
    literal_child[:params][0][:name] = 'item'
    assert_includes RubyVow::Analysis::Types.override_errors(literal_base, literal_child, TYPES),
      'OVERRIDE_PRECONDITION_STRENGTHENED'

    # A child-side free call named like the base parameter must not be
    # mistaken for a renamed reference to the child parameter.
    free_call_base = method_signature(['Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'x > 0' },
      { kind: 'ensures', text: 'result == x' }
    ])
    free_call_child = method_signature(['Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'x > 0' },
      { kind: 'ensures', text: 'result == x' }
    ])
    free_call_child[:params][0][:name] = 'y'
    assert_includes RubyVow::Analysis::Types.override_errors(free_call_base, free_call_child, TYPES),
      'OVERRIDE_POSTCONDITION_WEAKENED'

    unicode_base = method_signature(['String', 'Integer'], 'String', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'x == "雪" && second > 0' },
      { kind: 'ensures', text: 'result == x' }
    ])
    unicode_base[:params][1][:name] = 'second'
    unicode_child = method_signature(['String', 'Integer'], 'String', [
      { kind: 'pure', text: '' }, { kind: 'requires', text: 'first == "雪" && rhs > 0' },
      { kind: 'ensures', text: 'result == first' }
    ])
    unicode_child[:params][0][:name] = 'first'
    unicode_child[:params][1][:name] = 'rhs'
    assert_empty RubyVow::Analysis::Types.override_errors(unicode_base, unicode_child, TYPES)

    malformed_base = method_signature(['Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'ensures', text: 'result == x && (' }
    ])
    malformed_child = method_signature(['Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'ensures', text: 'result == x && (' }
    ])
    malformed_child[:params][0][:name] = 'y'
    assert_includes RubyVow::Analysis::Types.override_errors(malformed_base, malformed_child, TYPES),
      'OVERRIDE_POSTCONDITION_WEAKENED'

    opaque = 'record.item == :item && /item  value/.match?(input)'
    assert_equal RubyVow::Analysis::Types.canonical_contract_text(opaque),
      RubyVow::Analysis::Types.canonical_contract_text(opaque, 'item' => 'renamed')
    assert_includes RubyVow::Analysis::Types.override_errors(
      method_signature(['String'], 'Bool', [{ kind: 'pure', text: '' }, { kind: 'ensures', text: 'result == /a  b/' }]),
      method_signature(['String'], 'Bool', [{ kind: 'pure', text: '' }, { kind: 'ensures', text: 'result == /a b/' }]), TYPES),
      'OVERRIDE_POSTCONDITION_WEAKENED'
    assert_includes RubyVow::Analysis::Types.override_errors(
      method_signature(['String'], 'Bool', [{ kind: 'pure', text: '' }, { kind: 'ensures', text: 'result == %q{a  b}' }]),
      method_signature(['String'], 'Bool', [{ kind: 'pure', text: '' }, { kind: 'ensures', text: 'result == %q{a b}' }]), TYPES),
      'OVERRIDE_POSTCONDITION_WEAKENED'
  end

  def test_override_effect_rows_and_exception_contracts_cannot_expand
    base = method_signature(['Integer'], 'Integer', [
      { kind: 'pure', text: '' }, { kind: 'reads', text: 'cache' },
      { kind: 'writes', text: 'counter' }, { kind: 'fails', text: 'Missing' },
      { kind: 'ensures', text: 'result == value' }
    ])
    child = method_signature(['Integer'], 'Integer', [
      { kind: 'reads', text: 'cache, clock' }, { kind: 'writes', text: 'counter, log' },
      { kind: 'fails', text: 'Missing, Invalid' }, { kind: 'ensures', text: 'result == value' }
    ])
    errors = RubyVow::Analysis::Types.override_errors(base, child, TYPES)
    assert_includes errors, 'OVERRIDE_EFFECT_EXPANSION'
    assert_includes errors, 'OVERRIDE_EXCEPTION_SET_EXPANDED'
  end

  def test_nonpure_override_effect_rows_require_complete_body_evidence
    base = method_signature(['Integer'], 'Integer', [
      { kind: 'reads', text: 'cache, config' }, { kind: 'writes', text: 'counter' },
      { kind: 'fails', text: 'Missing' }, { kind: 'ensures', text: 'result == value' }
    ])
    child = method_signature(['Integer'], 'Integer', [
      { kind: 'reads', text: 'cache' }, { kind: 'fails', text: 'Missing' },
      { kind: 'ensures', text: 'result == value' }
    ])
    base[:effects] = { needs: [], reads: ['cache'], writes: [], fails: [], unknown: false, nondeterminism: false }
    child[:effects] = { needs: [], reads: ['cache'], writes: [], fails: [], unknown: false, nondeterminism: false }
    refute_includes RubyVow::Analysis::Types.override_errors(base, child, TYPES),
      'OVERRIDE_EFFECTS_UNVERIFIABLE'

    child[:effects][:unknown] = true
    assert_includes RubyVow::Analysis::Types.override_errors(base, child, TYPES),
      'OVERRIDE_EFFECTS_UNVERIFIABLE'
    child[:effects][:unknown] = false
    child[:effects][:nondeterminism] = true
    assert_includes RubyVow::Analysis::Types.override_errors(base, child, TYPES),
      'OVERRIDE_EFFECTS_UNVERIFIABLE'
  end

  def test_nondeterministic_override_rows_narrow_and_require_matching_evidence
    base = method_signature([], 'Integer', [{ kind: 'nondeterministic', text: '' }])
    child = method_signature([], 'Integer', [])
    base[:effects] = { needs: [], reads: [], writes: [], fails: [], unknown: false, nondeterminism: true }
    child[:effects] = { needs: [], reads: [], writes: [], fails: [], unknown: false, nondeterminism: false }
    refute_includes RubyVow::Analysis::Types.override_errors(base, child, TYPES), 'OVERRIDE_EFFECTS_UNVERIFIABLE'

    widened = method_signature([], 'Integer', [{ kind: 'nondeterministic', text: '' }])
    widened[:effects] = { needs: [], reads: [], writes: [], fails: [], unknown: false, nondeterminism: true }
    deterministic_base = method_signature([], 'Integer', [])
    deterministic_base[:effects] = { needs: [], reads: [], writes: [], fails: [], unknown: false, nondeterminism: false }
    assert_includes RubyVow::Analysis::Types.override_errors(deterministic_base, widened, TYPES), 'OVERRIDE_EFFECT_EXPANSION'

    service_named = method_signature([], 'Integer', [{ kind: 'nondeterministic', text: '' }])
    service_named[:effects] = { 'needs' => [], 'reads' => [], 'writes' => [], 'fails' => [],
      'unknown' => false, 'nondeterministic' => true }
    refute_includes RubyVow::Analysis::Types.override_errors(service_named, child, TYPES), 'OVERRIDE_EFFECTS_UNVERIFIABLE'

    [
      { needs: [], reads: [], writes: [], fails: [], unknown: nil, nondeterminism: false },
      { needs: [], reads: [], writes: [], fails: [], unknown: false, nondeterminism: true, nondeterministic: true },
      { needs: [], reads: [], writes: [], fails: [], unknown: false, nondeterminism: false, 'nondeterminism' => false }
    ].each do |invalid_effects|
      broken = method_signature([], 'Integer', [{ kind: 'nondeterministic', text: '' }])
      broken[:effects] = invalid_effects
      assert_includes RubyVow::Analysis::Types.override_errors(broken, child, TYPES), 'OVERRIDE_EFFECTS_UNVERIFIABLE'
    end
  end

  def test_yield_override_bounds_must_narrow_without_dropping_parent_bound
    base = method_signature([], 'Integer', [{ kind: 'yields', text: 'many' }])
    child = method_signature([], 'Integer', [{ kind: 'yields', text: 'at_most_once' }])
    refute_includes RubyVow::Analysis::Types.override_errors(base, child, TYPES), 'OVERRIDE_EFFECT_EXPANSION'

    once = method_signature([], 'Integer', [{ kind: 'yields', text: 'once' }])
    refute_includes RubyVow::Analysis::Types.override_errors(base, once, TYPES), 'OVERRIDE_EFFECT_EXPANSION'
    assert_includes RubyVow::Analysis::Types.override_errors(once, base, TYPES), 'OVERRIDE_EFFECT_EXPANSION'
    assert_includes RubyVow::Analysis::Types.override_errors(once, method_signature([], 'Integer', []), TYPES), 'OVERRIDE_EFFECT_EXPANSION'
  end

  def test_boundary_revalidates_refinement_and_mutable_collection_after_call
    positive = RubyVow::Runtime::BoundaryMonitor.new(name: 'positive',
      parameters: { value: 'Positive' }, requires: [], ensures: [], return_type: 'Positive', types: TYPES)
    assert_equal 4, positive.call('value' => 4) { |env| env.fetch('value') }
    assert_raises(RubyVow::Runtime::PreconditionViolation) do
      positive.call('value' => 0) { |env| env.fetch('value') }
    end
    assert_raises(RubyVow::Runtime::PostconditionViolation) do
      positive.call('value' => 4) { -1 }
    end

    collection = RubyVow::Runtime::BoundaryMonitor.new(name: 'mutate',
      parameters: { values: 'Array[Positive]' }, requires: [], ensures: [], return_type: 'Bool', types: TYPES)
    assert_raises(RubyVow::Runtime::PostconditionViolation) do
      collection.call('values' => [1, 2]) do |env|
        env.fetch('values') << 0
        true
      end
    end
  end

  def test_boundary_monitor_can_revalidate_types_derived_from_source
    source = <<~RBV
      # rubyvow: 1.2
      type Positive = Integer where self > 0
      class SourceBoundary
        verified def self.keep(value: Positive) -> Positive
          pure
          requires value > 0
          ensures result > 0
          value
        end
      end
    RBV
    monitor = RubyVow::Runtime::BoundaryMonitor.from_source(source, target: 'SourceBoundary.keep')
    assert_equal 3, monitor.call('value' => 3) { |env| env.fetch('value') }
    assert_raises(RubyVow::Runtime::PreconditionViolation) do
      monitor.call('value' => 0) { |env| env.fetch('value') }
    end
  end

  def test_source_derived_overrides_follow_inheritance_and_reject_incompatible_signatures
    compatible = <<~RBV
      # rubyvow: 1.2
      class Parent
        verified def self.read(value: Integer) -> Integer
          pure
          requires value >= 0
          ensures result == value
          value
        end
      end
      class Child < Parent
        verified def self.read(value: Integer?) -> Integer
          pure
          ensures result == value
          value || 0
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('compatible-override.rbv', compatible).parse
    assert_empty parsed.errors
    assert_equal %w[Parent.read Child.read], parsed.methods.map { |method| method[:target] }
    assert_empty RubyVow::Analysis::OverrideChecker.check(compatible, parsed.methods)

    incompatible = compatible.sub('value: Integer) -> Integer', 'value: Integer?) -> Integer')
    incompatible = incompatible.sub("class Child < Parent\n  verified def self.read(value: Integer?) -> Integer",
      "class Child < Parent\n  verified def self.read(value: Integer) -> Integer?")
    incompatible = incompatible.sub("pure\n    ensures result == value\n    value || 0",
      "pure\n    requires value < 100\n    ensures result == value\n    value")
    parsed_bad = RubyVow::Frontend::Source.new('incompatible-override.rbv', incompatible).parse
    assert_empty parsed_bad.errors
    errors = RubyVow::Analysis::OverrideChecker.check(incompatible, parsed_bad.methods).map { |item| item[:code] }
    assert_includes errors, 'OVERRIDE_PARAMETER_NOT_CONTRAVARIANT:value'
    assert_includes errors, 'OVERRIDE_RETURN_NOT_COVARIANT'
    assert_includes errors, 'OVERRIDE_PRECONDITION_STRENGTHENED'

    Dir.mktmpdir('rubyvow-override-source-') do |directory|
      path = File.join(directory, 'override.rbv')
      File.binwrite(path, incompatible)
      report = RubyVow::Core.check(path)
      assert_equal 'ERROR', report.fetch(:status), report.fetch(:errors).inspect
      assert report.fetch(:errors).any? { |item| item[:code] == 'OVERRIDE_RETURN_NOT_COVARIANT' }
    end
  end

  private

  def method_signature(parameter_types, return_type, clauses = [])
    clauses = [{ kind: 'pure', text: '' }] if clauses.empty?
    { params: parameter_types.map.with_index { |type, i| { name: i.zero? ? 'x' : "x#{i}", type: type } },
      return_type: return_type, clauses: clauses }
  end
end
