# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'fileutils'
require_relative '../../lib/rubyvow/verification/full_k_proof'
require_relative '../../lib/rubyvow/evidence_checker'
require_relative '../../lib/rubyvow/consumers'

class FullKProofTest < Minitest::Test
  SOURCE = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)

  def test_proves_the_real_withdraw_contract_through_full_k_accept_sound
    proof = RubyVow::Verification::FullKProof.prove(SOURCE)

    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    assert_equal true, proof[:complete]
    assert_equal true, proof[:independent_checker]
    assert_equal 'PROVED', proof[:replay_result]
    assert_equal false, proof[:promotion_eligible]
    assert_equal ['AccountMath.withdraw'], proof[:targets]
    assert_includes proof[:tcb], 'RubyVow.FullKProof.contract_encoder'
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:proof_digest])
    refute_includes method[:used_axioms], 'sorryAx'
    assert_includes method.fetch(:proof), 'def expectedContract : FullKContract'
    assert_includes method.fetch(:proof), 'have hthreeWay := fullK_accept_three_way_observation_correspondence'
    assert_includes method.fetch(:proof), 'have hbase := fullK_accept_sound'
    assert_includes method.fetch(:proof), 'translation_certificate_source_generated_ast_observations'
    assert_includes method.fetch(:proof), 'fullK_accept_with_source_generated_ast_correspondence'
    assert_includes method.fetch(:proof), 'observationsK functions environment sourceTerm ='
    assert_includes method.fetch(:proof), 'theorem typedTranslationAcceptance : typedCovers typedPolicy typedEvidence'
    assert_includes method.fetch(:proof), 'typed_accept_translation_sound rubyvowTranslation rubyvowTranslationValid'
    refute_includes method.fetch(:proof), 'allowed :=', 'accepted contract is represented as data, not a caller predicate'

    substituted_contract = method.fetch(:proof).sub(
      /def expectedContract : FullKContract := \{[^\n]+\}/,
      'def expectedContract : FullKContract := { preconditions := [], ensures := [], fails := [], ensuresOn := [] }')
    refute_equal method.fetch(:proof), substituted_contract, 'contract substitution did not reach expected data'
    rejected = RubyVow::Verification::Lean.new.check(substituted_contract, timeout_seconds: 480)
    refute rejected[:valid], 'Lean accepted an arbitrary empty contract in place of the independently derived obligation'

    substituted_targets = method.fetch(:proof).sub(
      'def expectedTargets : List String := ["AccountMath.withdraw"]',
      'def expectedTargets : List String := ["Other.withdraw"]')
    refute_equal method.fetch(:proof), substituted_targets, 'target substitution did not reach the trusted obligation'
    rejected_targets = RubyVow::Verification::Lean.new.check(substituted_targets, timeout_seconds: 480)
    refute rejected_targets[:valid], 'Lean accepted a target list different from the independently parsed target'

    output_definition = method.fetch(:proof).lines.find { |line| line.match?(/\bdef outputTerm : IRExpr :=/) }
    refute_nil output_definition, 'generated IR term was not present in the retained translation certificate'
    changed_output_definition = output_definition.sub(/:=[^\r\n]*/, ':= IRExpr.integer 0')
    substituted_output = method.fetch(:proof).sub(output_definition, changed_output_definition)
    refute_equal method.fetch(:proof), substituted_output, 'generated output mutation did not reach the proof term'
    rejected_output = RubyVow::Verification::Lean.new.check(substituted_output, timeout_seconds: 480)
    refute rejected_output[:valid], 'Lean accepted a mutated generated return with the old source and certificate'
  end

  def test_zero_parameter_boolean_constant_uses_typed_translation_acceptance
    source = <<~RBV
      # rubyvow: 1
      class BooleanConstant
        verified def self.truth() -> Bool
          pure
          requires true
          ensures result == true
          true
        end
      end
    RBV
    proof = prove_changed_source(source)

    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    assert_equal true, proof[:complete]
    assert_equal true, proof[:independent_checker]
    assert_equal 'PROVED', proof[:replay_result]
    assert_includes proof[:tcb], 'RubyVow.AcceptanceSoundness.typed_accept_translation_sound'
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'PROVED', method[:status]
    assert_includes method.fetch(:proof), 'def typedWitnessEnvironment : Environment := []'
    assert_includes method.fetch(:proof), 'typed_accept_translation_sound rubyvowTranslation rubyvowTranslationValid'
    assert_equal Digest::SHA256.hexdigest(method.fetch(:proof)), method.fetch(:proof_digest)
  end

  def test_raw_prism_static_helper_encoder_binds_each_argument_and_tracks_helper_mutation
    source = <<~RBV
      # rubyvow: 2.0
      class PairMath
        verified def self.apply(x: Integer, __rubyvow_inline_1_left: Integer) -> Integer
          pure
          requires x >= 0
          requires __rubyvow_inline_1_left >= 0
          ensures result == x - __rubyvow_inline_1_left
          PairMath.combine(x, __rubyvow_inline_1_left)
        end

        def self.combine(left, right)
          left - right
        end
      end
    RBV
    proof = prove_changed_source(source)
    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    method_proof = proof.fetch(:methods).fetch(0)
    assert_equal 'KERNEL_CHECKED', method_proof[:bridge_status]
    assert_includes method_proof.fetch(:proof), '.bind "__rubyvow_inline_2_left"'
    assert_includes method_proof.fetch(:proof), '.bind "__rubyvow_inline_3_right"'
    assert_includes method_proof.fetch(:proof), '.subtract (.variable "__rubyvow_inline_2_left") (.variable "__rubyvow_inline_3_right")'

    swapped = prove_changed_source(source.sub('PairMath.combine(x, __rubyvow_inline_1_left)', 'PairMath.combine(__rubyvow_inline_1_left, x)'))
    refute_equal 'PROVED', swapped[:status], swapped.inspect
    assert_includes swapped.dig(:methods, 0, :errors), 'LEAN_KERNEL_REJECTED'

    row = { static_methods_class: 'PairMath', params: [['x', 'Integer'], ['__rubyvow_inline_1_left', 'Integer']], records: {},
      inline_reserved_names: ['__rubyvow_inline_1_left'] }
    helpers = RubyVow::Verification::FullKProof.send(:prism_static_methods, source, 'PairMath.apply')
    assert_equal %w[left right], helpers.fetch('combine').fetch(:params)

    tree = RubyVow::Verification::FullKProof.send(:prism_k_expression_tree, 'PairMath.combine(x, __rubyvow_inline_1_left)', row.merge(static_methods: helpers))
    assert_equal '.bind "__rubyvow_inline_2_left" (.variable "x") (.bind "__rubyvow_inline_3_right" (.variable "__rubyvow_inline_1_left") (.subtract (.variable "__rubyvow_inline_2_left") (.variable "__rubyvow_inline_3_right")))', tree

    mutant_source = source.sub('left - right', 'left + right')
    full_k_mutant = prove_changed_source(mutant_source)
    refute_equal 'PROVED', full_k_mutant[:status], full_k_mutant.inspect
    assert_includes full_k_mutant.dig(:methods, 0, :errors), 'LEAN_KERNEL_REJECTED'

    mutant_helpers = RubyVow::Verification::FullKProof.send(:prism_static_methods, mutant_source, 'PairMath.apply')
    mutant_tree = RubyVow::Verification::FullKProof.send(:prism_k_expression_tree, 'PairMath.combine(x, __rubyvow_inline_1_left)', row.merge(static_methods: mutant_helpers))
    refute_equal tree, mutant_tree
    assert_includes mutant_tree, '.add '
  end

  def test_zero_parameter_integer_constant_uses_typed_translation_acceptance
    source = <<~RBV
      # rubyvow: 1
      class IntegerConstant
        verified def self.answer() -> Integer
          pure
          requires true
          ensures result == 42
          42
        end
      end
    RBV
    proof = prove_changed_source(source)

    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    assert_equal true, proof[:independent_checker]
    assert_equal 'PROVED', proof[:replay_result]
    assert_includes proof[:tcb], 'RubyVow.AcceptanceSoundness.typed_accept_translation_sound'
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'PROVED', method[:status]
    assert_includes method.fetch(:proof), 'def typedWitnessEnvironment : Environment := []'
    assert_includes method.fetch(:proof), 'typed_accept_translation_sound rubyvowTranslation rubyvowTranslationValid'
    assert_equal Digest::SHA256.hexdigest(method.fetch(:proof)), method.fetch(:proof_digest)
  end

  def test_boolean_true_and_false_witnesses_bind_typed_return_and_source
    [true, false].each do |value|
      literal = value ? 'true' : 'false'
      source = <<~RBV
        # rubyvow: 1
        class BooleanProjection
          verified def self.project(flag: Bool) -> Bool
            pure
            requires flag == #{literal}
            ensures result == #{literal}
            flag
          end
        end
      RBV
      proof = prove_changed_source(source)

      assert_equal 'PROVED', proof[:status], proof[:errors].inspect
      assert_equal true, proof[:independent_checker]
      assert_equal 'PROVED', proof[:replay_result]
      assert_includes proof[:tcb], 'RubyVow.AcceptanceSoundness.typed_accept_translation_sound'
      method = proof.fetch(:methods).fetch(0)
      assert_equal 'PROVED', method[:status]
      assert_includes method.fetch(:proof), "def typedWitnessEnvironment : Environment := [(\"flag\", .boolean #{literal})]"
      assert_includes method.fetch(:proof), 'typed_accept_translation_sound rubyvowTranslation rubyvowTranslationValid'
      assert_equal Digest::SHA256.hexdigest(method.fetch(:proof)), method.fetch(:proof_digest)

      output_definition = method.fetch(:proof).lines.find { |line| line.match?(/\bdef outputTerm : IRExpr :=/) }
      refute_nil output_definition
      replacement = output_definition.include?('IRExpr.variable "flag"') ? 'IRExpr.boolean false' : 'IRExpr.boolean true'
      altered = method.fetch(:proof).sub(output_definition, output_definition.sub(/:=[^\r\n]*/, ":= #{replacement}"))
      refute_equal method.fetch(:proof), altered
      refute RubyVow::Verification::Lean.new.check(altered, timeout_seconds: 480)[:valid]
    end
  end

  def test_proves_nonvacuous_boolean_contract_with_nil_value_semantics
    source = <<~RBV
      # rubyvow: 1
      class BooleanPolicy
        verified def self.negate(flag: Bool) -> Bool
          pure
          requires flag == true
          ensures result == false
          ensures result != nil
          !flag
        end
      end
    RBV
    proof = prove_changed_source(source)

    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    assert_equal true, proof[:complete]
    assert_equal false, proof[:promotion_eligible]
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_includes method[:proof], '(.notEqual (.variable "result") (.nil))'
    assert_includes method[:proof], 'theorem rubyvowFullKTranslationComposition'
    refute_includes method[:used_axioms], 'sorryAx'
  end

  def test_rejects_false_boolean_postcondition
    source = <<~RBV
      # rubyvow: 1
      class BooleanPolicy
        verified def self.negate(flag: Bool) -> Bool
          pure
          requires flag == true
          ensures result == true
          !flag
        end
      end
    RBV
    proof = prove_changed_source(source)

    refute_equal 'PROVED', proof[:status]
    assert_equal 'NOT_PROVED', proof.dig(:methods, 0, :status)
    assert_includes proof.dig(:methods, 0, :errors), 'LEAN_KERNEL_REJECTED'
    assert_nil proof.dig(:methods, 0, :proof_digest)
  end

  def test_boolean_contract_translator_keeps_nil_as_a_distinct_value
    translated = RubyVow::Verification::FullKProof.lean_boolean_contract(
      'result != nil', [{ name: 'flag', type: 'Bool' }], result_name: 'result')

    assert_equal '(!(decide (Value.boolean result = Value.nil)))', translated
  end

  def test_lean_timeout_override_is_bounded_and_default_is_unchanged
    default = RubyVow::Verification::FullKProof.resolve_lean_timeout(nil, environment: {})
    explicit = RubyVow::Verification::FullKProof.resolve_lean_timeout(180, environment: {})

    assert_equal({ seconds: 90, source: 'default' }, default)
    assert_equal({ seconds: 180, source: 'explicit' }, explicit)
    assert_raises(ArgumentError) { RubyVow::Verification::FullKProof.resolve_lean_timeout(89, environment: {}) }
    assert_raises(ArgumentError) { RubyVow::Verification::FullKProof.resolve_lean_timeout(601, environment: {}) }
    assert_raises(ArgumentError) { RubyVow::Verification::FullKProof.resolve_lean_timeout('slow', environment: {}) }
  end

  def test_empty_translation_error_array_preserves_a_sanitized_lean_timeout_reason
    codes, diagnostics = RubyVow::Verification::FullKProof.translation_failure_details(
      status: 'UNKNOWN', errors: [], obligations: [{ evidence: { lean_output: 'RubyVow failure: Lean timed out' } }])

    assert_includes codes, 'LEAN_TIMEOUT'
    assert_equal ['LEAN_TIMEOUT'], diagnostics
  end

  def test_exception_contract_encoder_binds_fails_and_exception_postcondition
    source = <<~RBV
      # rubyvow: 1
      exception RejectionError
      class ExceptionalPolicy
        verified def self.reject(value: Integer) -> Integer
          requires value >= 0
          fails RejectionError
          ensures_on RejectionError, true
          raise RejectionError
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('exception-contract.rbv', source).parse
    assert_empty parsed.errors
    method = parsed.methods.fetch(0)
    assert_nil RubyVow::Verification::FullKProof.validate_exception_method(method)
    inventory = RubyVow::Verification::FullKProof.prism_contract_inventory(source).fetch('ExceptionalPolicy.reject')
    assert_equal [['requires', 'value >= 0'], ['fails', 'RejectionError'], ['ensures_on', 'RejectionError', 'true']], inventory.fetch(:clauses)
    assert_equal ['RejectionError'], inventory.fetch(:declared_exceptions)
    proof = RubyVow::Verification::FullKProof.emit_exception_proof(
      method, [:expr, [:raise, 'RejectionError']], [:expr, [:raise, 'RejectionError']])
    assert_includes proof, 'fails := ["RejectionError"]'
    assert_includes proof, 'IRExpr.raise "RejectionError"'

    changed = Marshal.load(Marshal.dump(method))
    changed[:clauses].find { |clause| clause[:kind] == 'ensures_on' }[:exception] = 'TypeError'
    assert_equal 'EXCEPTION_POST_MISMATCH', RubyVow::Verification::FullKProof.validate_exception_method(changed)

    extra_outcome = Marshal.load(Marshal.dump(method))
    extra_outcome[:clauses].find { |clause| clause[:kind] == 'fails' }[:text] = 'RejectionError, TypeError'
    extra_outcome[:clauses] << { kind: 'ensures_on', exception: 'TypeError', text: 'true' }
    assert_equal 'EXCEPTION_OUTCOME_SET_MISMATCH', RubyVow::Verification::FullKProof.validate_exception_method(extra_outcome)

    undeclared = Marshal.load(Marshal.dump(method))
    undeclared[:clauses].find { |clause| clause[:kind] == 'fails' }[:text] = 'RejectionError, UndeclaredError'
    undeclared[:clauses] << { kind: 'ensures_on', exception: 'UndeclaredError', text: 'true' }
    assert_equal 'UNDECLARED_EXCEPTION', RubyVow::Verification::FullKProof.validate_exception_method(undeclared)
  end

  def test_pure_rejects_a_declared_exception_effect
    source = <<~RBV
      # rubyvow: 1
      exception RejectionError
      class ExceptionalPolicy
        verified def self.reject(value: Integer) -> Integer
          requires value >= 0
          fails RejectionError
          ensures_on RejectionError, true
          raise RejectionError
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('exception-contract.rbv', source).parse
    assert_empty parsed.errors
    method = parsed.methods.fetch(0)
    method[:clauses] << { kind: 'pure', text: '', line: 6 }
    assert_equal 'CONTRADICTORY_PURE_EFFECT', RubyVow::Verification::FullKProof.validate_exception_method(method)

    contradictory = source.sub('requires value >= 0', "pure\n          requires value >= 0")
    rejected = RubyVow::Frontend::Source.new('pure-exception.rbv', contradictory).parse
    assert_includes rejected.errors.map { |item| item[:code] }, 'CONTRADICTORY_PURE_EFFECT'
  end

  def test_exception_runtime_lowering_is_canonical_and_collision_checked
    correspondence = RubyVow::Verification::KCorrespondence.new
    correspondence.instance_variable_set(:@target_class_name, 'ExceptionalPolicy')

    assert_equal "class RejectionError < StandardError\nend", correspondence.send(:emit_exception_runtime, ['RejectionError'])
    assert_equal '', correspondence.send(:emit_exception_runtime, ['TypeError'])
    assert_raises(ArgumentError) { correspondence.send(:emit_exception_runtime, ['ExceptionalPolicy']) }
    assert_raises(ArgumentError) { correspondence.send(:emit_exception_runtime, ['Namespace::RejectionError']) }
  end

  def test_ordered_immutable_record_parameter_binds_to_nested_pair_value
    source = <<~RBV
      # rubyvow: 2.0
      record Interval(lower: Integer, upper: Integer)
      class RecordPolicy
        verified def self.always_ordered(box: Interval) -> Bool
          pure
          requires box.lower <= box.upper
          ensures result == true
          box.lower <= box.upper
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('record-contract.rbv', source).parse
    assert_empty parsed.errors
    method = parsed.methods.fetch(0)
    assert_nil RubyVow::Verification::FullKProof.validate_record_boolean_method(method)
    assert_equal [-2, -2], RubyVow::Verification::FullKProof.find_record_witness(
      method[:params].first, method[:records].fetch('Interval'), ['box.lower <= box.upper'])
    inventory = RubyVow::Verification::FullKProof.prism_contract_inventory(source).fetch('RecordPolicy.always_ordered')
    assert_equal({ 'Interval' => [['lower', 'Integer'], ['upper', 'Integer']] }, inventory.fetch(:records))

    source_expression = [:binary, '<=', [:field, 'lower', 0, [:var, 'box']], [:field, 'upper', 1, [:var, 'box']]]
    ir_expression = [:binary, '<=', [:field, 'lower', 0, [:variable, 'box']], [:field, 'upper', 1, [:variable, 'box']]]
    source_tree = [:expr, source_expression]
    ir_tree = [:expr, ir_expression]
    proof = RubyVow::Verification::FullKProof.emit_record_boolean_proof(method, source_tree, ir_tree)
    assert_includes proof, '(.first (.variable "box"))'
    assert_includes proof, '(.first (.second (.variable "box")))'
    assert_includes proof, 'Value.pair (Value.integer (rv_record_field_0)) (Value.pair (Value.integer (rv_record_field_1)) Value.nil)'
    assert_includes proof, 'Value.pair (Value.integer (-2)) (Value.pair (Value.integer (-2)) Value.nil)'
    assert_includes proof, 'KExpr.first (KExpr.second (KExpr.variable "box"))'

    changed = Marshal.load(Marshal.dump(method))
    changed[:clauses].find { |clause| clause[:kind] == 'requires' }[:text] = 'box.missing <= box.upper'
    refute_nil RubyVow::Verification::FullKProof.validate_record_boolean_method(changed)
  end

  def test_boolean_record_field_is_typed_and_bound_to_its_ordered_slot
    source = <<~RBV
      # rubyvow: 2.0
      record Gate(enabled: Bool)
      class RecordPolicy
        verified def self.accept(gate: Gate) -> Bool
          pure
          requires gate.enabled == true
          ensures result == gate.enabled
          gate.enabled
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('record-bool-contract.rbv', source).parse
    assert_empty parsed.errors
    method = parsed.methods.fetch(0)
    assert_nil RubyVow::Verification::FullKProof.validate_record_boolean_method(method)
    assert_equal [true], RubyVow::Verification::FullKProof.find_record_witness(
      method[:params].first, method[:records].fetch('Gate'), ['gate.enabled == true'])

    proof = RubyVow::Verification::FullKProof.emit_record_boolean_proof(
      method, [:expr, [:field, 'enabled', 0, [:var, 'gate']]],
      [:expr, [:field, 'enabled', 0, [:variable, 'gate']]])
    assert_includes proof, '(.first (.variable "gate"))'
    assert_includes proof, 'Value.pair (Value.boolean rv_record_field_0) Value.nil'
    assert_includes proof, 'Value.pair (Value.boolean true) Value.nil'
  end

  def test_proves_ordered_record_contract_with_independent_artifact_reparse
    source = <<~RBV
      # rubyvow: 2.0
      record Bounds(lower: Integer, upper: Integer)
      class RecordRelease
        verified def self.valid(bounds: Bounds) -> Bool
          pure
          requires bounds.lower <= bounds.upper
          ensures result == true
          bounds.lower <= bounds.upper
        end
      end
    RBV
    proof = prove_changed_source(source)

    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:bridge_digest])
    assert_match(/\A[0-9a-f]{64}\z/, method[:proof_digest])
    assert_includes method[:proof], 'theorem rubyvowFullKTranslationComposition'
    assert_equal false, proof[:promotion_eligible]
  end

  def test_rejects_false_ordered_record_postcondition_after_independent_reparse
    source = <<~RBV
      # rubyvow: 2.0
      record Bounds(lower: Integer, upper: Integer)
      class RecordRelease
        verified def self.valid(bounds: Bounds) -> Bool
          pure
          requires bounds.lower <= bounds.upper
          ensures result == false
          bounds.lower <= bounds.upper
        end
      end
    RBV
    proof = prove_changed_source(source)

    assert_equal 'REJECTED', proof[:status]
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'NOT_PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:bridge_digest])
    assert_includes method[:errors], 'LEAN_KERNEL_REJECTED'
    assert_nil method[:proof_digest]
  end

  def test_proves_direct_declared_exception_contract_with_independent_reparse
    source = <<~RBV
      # rubyvow: 1
      exception RejectionError
      class ExceptionRelease
        verified def self.reject(value: Integer) -> Integer
          requires value >= 0
          fails RejectionError
          ensures_on RejectionError, value >= 0
          raise RejectionError
        end
      end
    RBV
    proof = prove_changed_source(source)

    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:bridge_digest])
    assert_match(/\A[0-9a-f]{64}\z/, method[:proof_digest])
    assert_includes method[:proof], 'theorem rubyvowFullKTranslationComposition'
    assert_equal false, proof[:promotion_eligible]
  end

  def test_rejects_false_declared_exception_postcondition_after_independent_reparse
    source = <<~RBV
      # rubyvow: 1
      exception RejectionError
      class ExceptionRelease
        verified def self.reject(value: Integer) -> Integer
          requires value >= 0
          fails RejectionError
          ensures_on RejectionError, value < 0
          raise RejectionError
        end
      end
    RBV
    proof = prove_changed_source(source)

    assert_equal 'REJECTED', proof[:status]
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'NOT_PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:bridge_digest])
    assert_includes method[:errors], 'LEAN_KERNEL_REJECTED'
    assert_nil method[:proof_digest]
  end

  def test_mixed_normal_and_exception_contract_binds_both_real_branch_exits
    source = mixed_exception_source
    parsed = RubyVow::Frontend::Source.new('mixed-exit.rbv', source).parse
    assert_empty parsed.errors
    method = parsed.methods.fetch(0)
    assert_nil RubyVow::Verification::FullKProof.validate_mixed_exception_method(method)
    inventory = RubyVow::Verification::FullKProof.prism_contract_inventory(source).fetch('MixedOutcome.increment')
    assert_equal method[:body], inventory.fetch(:body)
    assert_equal [['requires', 'true'], ['ensures', 'result == value + 1'], ['fails', 'RejectionError'],
      ['ensures_on', 'RejectionError', 'value < 0']], inventory.fetch(:clauses)
    branch = RubyVow::Verification::FullKProof.direct_mixed_exit_branch(method[:body])
    assert_equal 'value < 0', branch.fetch(:condition)
    assert_equal 'RejectionError', branch.fetch(:exception)
    assert_equal 'value + 1', branch.fetch(:return_expression)
    assert_equal true, branch.fetch(:raise_when_true)
    assert_equal [-8], RubyVow::Verification::FullKProof.find_witness(method[:params], ['value < 0'])
    assert_equal [0], RubyVow::Verification::FullKProof.find_witness(method[:params], ['!(value < 0)'])

    source_tree = [:ite, [:binary, '<', [:var, 'value'], [:int, 0]],
      [:expr, [:raise, 'RejectionError']], [:expr, [:binary, '+', [:var, 'value'], [:int, 1]]]]
    ir_tree = [:ite, [:binary, '<', [:variable, 'value'], [:integer, 0]],
      [:expr, [:raise, 'RejectionError']], [:expr, [:binary, '+', [:variable, 'value'], [:integer, 1]]]]
    proof = RubyVow::Verification::FullKProof.emit_mixed_exception_proof(method, source_tree, ir_tree)
    assert_includes proof, 'normal_exit_nonvacuous'
    assert_includes proof, 'exception_exit_nonvacuous'
    assert_includes proof, '.raised "RejectionError"'
  end

  def test_mixed_exit_contract_rejects_extra_statement_after_exhaustive_branch
    parsed = RubyVow::Frontend::Source.new('mixed-exit.rbv', mixed_exception_source).parse
    assert_empty parsed.errors
    method = Marshal.load(Marshal.dump(parsed.methods.fetch(0)))
    method[:body] = "#{method[:body]}\n0"
    assert_equal 'MIXED_EXIT_BRANCH_REQUIRED',
      RubyVow::Verification::FullKProof.validate_mixed_exception_method(method)
  end

  def test_mixed_exit_contract_requires_a_witness_for_each_exit
    source = mixed_exception_source.sub('requires true', 'requires value >= 0')
    parsed = RubyVow::Frontend::Source.new('mixed-unreachable-exception.rbv', source).parse
    assert_empty parsed.errors
    assert_equal 'MIXED_EXIT_NONVACUOUS_NOT_ESTABLISHED',
      RubyVow::Verification::FullKProof.validate_mixed_exception_method(parsed.methods.fetch(0))
  end

  def test_source_coverage_inventory_binds_dialect_clauses_paths_exits_and_callees
    source = <<~RBV
      # rubyvow: 1.2
      class Coverage
        verified def self.run(value: Integer) -> Integer
          pure
          requires value >= 0
          ensures result == value
          if value == 0
            raise ArgumentError
          else
            return self.identity(value)
          end
        end
      end
    RBV
    produced = RubyVow::Verification::FullKProof.source_coverage_inventory(source)
    independently_derived = RubyVow::EvidenceChecker.expected_coverage_inventory(source)
    assert_equal independently_derived.fetch('rows'), produced.fetch(:rows)
    assert_equal independently_derived.fetch('digest'), produced.fetch(:digest)
    rows = produced.fetch(:rows)
    assert rows.any? { |row| row['kind'] == 'clause' && row['content'].start_with?('ensures') && row['dialect'] == '1.2' }
    raise_row = rows.find { |row| row['exit_kind'] == 'raise' }
    return_row = rows.find { |row| row['exit_kind'] == 'return' }
    assert_equal [{ 'condition' => 'value == 0', 'branch' => 'true' }], raise_row.fetch('path')
    assert_equal 'ArgumentError', raise_row.fetch('callee')
    assert_equal [{ 'condition' => 'value == 0', 'branch' => 'false' }], return_row.fetch('path')
    assert rows.any? { |row| row['kind'] == 'callee' && row['callee'] == 'self.identity' }

    accepted = RubyVow::EvidenceChecker.verify_source_coverage_inventory(source, rows, produced.fetch(:digest))
    assert_equal true, accepted.fetch(:valid)
    missing = RubyVow::EvidenceChecker.verify_source_coverage_inventory(source, rows.drop(1), produced.fetch(:digest))
    assert_includes missing.fetch(:errors), 'SOURCE_COVERAGE_MISSING_KEYS'
    extra = RubyVow::EvidenceChecker.verify_source_coverage_inventory(source, rows + [rows.first], produced.fetch(:digest))
    assert_includes extra.fetch(:errors), 'SOURCE_COVERAGE_DUPLICATE'
    changed = Marshal.load(Marshal.dump(rows))
    changed.first['content'] = changed.first.fetch('content') + ' tampered'
    tampered = RubyVow::EvidenceChecker.verify_source_coverage_inventory(source, changed, produced.fetch(:digest))
    assert_includes tampered.fetch(:errors), 'SOURCE_COVERAGE_INVENTORY_MISMATCH'
  end

  def test_evidence_checker_replays_full_k_only_when_the_caller_requires_release_proof
    source = <<~RBV
      # rubyvow: 2.0
      class CoverageGate
        verified def self.value() -> Integer
          pure
          1
        end
      end
    RBV
    Dir.mktmpdir('rubyvow-coverage-gate-') do |directory|
      path = File.join(directory, 'policy.rbv')
      File.binwrite(path, source)
      expected = RubyVow::EvidenceChecker.expected_from_source(path)
      base = {
        'schema' => 3, 'target' => ['CoverageGate.value'],
        'policy_digest' => expected.fetch(:digest), 'obligations' => [],
        'expected_keys' => [], 'checked_keys' => []
      }
      consumer_goal = {
        'targets' => expected.fetch(:obligations).map do |item|
          item.fetch('id').sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, '')
        end.uniq.sort,
        'goals' => expected.fetch(:obligations).map do |item|
          { 'id' => item.fetch('id'), 'claim' => "requires -> #{item.fetch('claim')}" }
        end.sort_by { |item| item.fetch('id') }
      }
      consumer_goal_digest = Digest::SHA256.hexdigest(JSON.generate(consumer_goal))
      base['goal_digest'] = consumer_goal_digest
      base['proof_ref'] = []

      # Runtime/IR coverage checking does not infer release assurance from the
      # syntax dialect. A trusted release caller must request Full K explicitly.
      ordinary = RubyVow::EvidenceChecker.verify(path, base)
      assert ordinary.fetch(:valid), ordinary.fetch(:errors).inspect
      consumer_report = base.merge(
        'status' => 'UNKNOWN', 'run_id' => 'a' * 24,
        'input_manifest' => [{ 'path' => File.expand_path(path), 'digest' => expected.fetch(:digest) }],
        'checker_digest' => RubyVow::Core.checker_digest,
        'environment_digest' => RubyVow::Core.environment_digest,
        'goal_digest' => consumer_goal_digest, 'proof_ref' => [],
        'tcb' => ['Prism parser', 'RubyVow source lowering', 'Z3 executable',
          'CRuby parser correspondence', 'Lean kernel'],
        'replay_result' => 'UNKNOWN', 'reason_codes' => [],
        'complete' => false, 'independent_checker' => false
      )
      consumer = RubyVow::Consumers.verify_source_report(path, consumer_report)
      assert consumer.fetch('valid'), consumer.fetch('errors').inspect
      assert_equal 'UNKNOWN', consumer.dig('report', 'status')
      missing = RubyVow::EvidenceChecker.verify(path, base, require_full_k: true)
      assert_includes missing.fetch(:errors), 'FULL_K_PROOF_REQUIRED'
      isolated_missing = RubyVow::EvidenceChecker.verify_isolated(path, base,
        timeout_seconds: 10, require_full_k: true)
      assert_includes isolated_missing.fetch(:errors), 'FULL_K_PROOF_REQUIRED'

      inventory = expected.fetch(:coverage_inventory)
      covered = Marshal.load(Marshal.dump(base)).merge(
        'full_k_proof' => {
          'source_coverage_inventory' => inventory.fetch('rows'),
          'source_coverage_digest' => inventory.fetch('digest')
        }
      )
      replayed = RubyVow::EvidenceChecker.verify(path, covered, require_full_k: true)
      refute replayed.fetch(:valid), 'coverage rows alone must not satisfy a Full-K request'
      assert_includes replayed.fetch(:errors), 'FULL_K_TRANSLATION_COVERAGE_MISMATCH'
      isolated = RubyVow::EvidenceChecker.verify_isolated(path, covered, timeout_seconds: 10, require_full_k: true)
      refute isolated.fetch(:valid), 'isolated checker accepted a fabricated coverage-only Full-K report'
      assert_includes isolated.fetch(:errors), 'FULL_K_TRANSLATION_COVERAGE_MISMATCH'

      dropped = Marshal.load(Marshal.dump(covered))
      dropped['full_k_proof'].delete('source_coverage_inventory')
      rejected = RubyVow::EvidenceChecker.verify(path, dropped, require_full_k: true)
      assert_includes rejected.fetch(:errors), 'SOURCE_COVERAGE_INVENTORY_MISSING'
      isolated_rejected = RubyVow::EvidenceChecker.verify_isolated(path, dropped,
        timeout_seconds: 10, require_full_k: true)
      assert_includes isolated_rejected.fetch(:errors), 'SOURCE_COVERAGE_INVENTORY_MISSING'

      [source, source.sub('# rubyvow: 2.0', '# rubyvow: 1.2')].each_with_index do |release_source, index|
        release_path = File.join(directory, "release-#{index}.rbv")
        File.binwrite(release_path, release_source)
        release_expected = RubyVow::EvidenceChecker.expected_from_source(release_path)
        release_inventory = release_expected.fetch(:coverage_inventory)
        release_report = base.merge(
          'policy_digest' => release_expected.fetch(:digest),
          'full_k_proof' => {
            'source_coverage_inventory' => release_inventory.fetch('rows'),
            'source_coverage_digest' => release_inventory.fetch('digest')
          }
        )
        rejected_release = RubyVow::EvidenceChecker.verify(release_path, release_report,
          require_full_k: true)
        refute rejected_release.fetch(:valid), 'dialect metadata plus coverage rows cannot establish Full K'
        assert_includes rejected_release.fetch(:errors), 'FULL_K_TRANSLATION_COVERAGE_MISMATCH'
      end
    end
  end

  def test_isolated_full_k_replay_binds_exact_emitted_ruby_bytes_to_prism_bridge
    root = File.expand_path('../..', __dir__)
    Dir.mktmpdir('rubyvow-rv37-ast-binding-', File.join(root, 'work')) do |directory|
      path = File.join(directory, 'identity.rbv')
      File.write(path, <<~RBV)
        # rubyvow: 2.0
        class Rv37Identity
          verified def self.identity(value: Integer) -> Integer
            pure
            requires value >= 0
            ensures result == value
            value
          end
        end
      RBV
      report = RubyVow::Verification::FullKProof.release_report(path, repository_root: root)
      assert_equal 'PROVED', report.fetch(:status), report.fetch(:errors).inspect
      assert report.fetch(:translation_checks).all? { |item| item.fetch(:bridge_status) == 'KERNEL_CHECKED' }

      replayed = RubyVow::EvidenceChecker.verify_isolated(path, report, require_full_k: true,
        timeout_seconds: 630, lean_timeout_seconds: 600)
      assert replayed.fetch(:valid), replayed.fetch(:errors).inspect

      tampered = Marshal.load(Marshal.dump(report))
      evidence = tampered.fetch(:translation_checks).first.fetch(:obligations).first.fetch(:evidence)
      original = evidence.fetch(:emitted_ruby)
      changed = original.sub(/^([ \t]*)value(?=\r?$)/, '\\1value + 1')
      refute_equal original, changed, 'generated Ruby mutation did not reach its target'
      evidence[:emitted_ruby] = changed
      evidence[:emitted_ruby_digest] = Digest::SHA256.hexdigest(changed)
      evidence[:reparsed_artifact_digest] = evidence[:emitted_ruby_digest]

      rejected = RubyVow::EvidenceChecker.verify_isolated(path, tampered, require_full_k: true,
        timeout_seconds: 630, lean_timeout_seconds: 600)
      refute rejected.fetch(:valid), 'refreshed generated-Ruby digests bypassed the independent AST binding'
      assert_includes rejected.fetch(:errors), 'FULL_K_TRANSLATION_BYTES_MISMATCH'

      forged_rows = Marshal.load(Marshal.dump(report))
      forged_evidence = forged_rows.fetch(:translation_checks).first.fetch(:obligations).first.fetch(:evidence)
      forged_node_rows = forged_evidence.fetch(:translation_node_certificate)
      forged_node_rows.first['payload'] = '999'
      forged_coverage = forged_evidence.fetch(:translation_coverage_certificate)
      forged_coverage['rows'] = Marshal.load(Marshal.dump(forged_node_rows))
      forged_coverage['source_rows_digest'] = Digest::SHA256.hexdigest(JSON.generate(
        RubyVow::EvidenceChecker.canonical_replay_value(forged_node_rows)))
      forged_evidence[:translation_node_certificate_digest] =
        Digest::SHA256.hexdigest(JSON.generate(forged_node_rows))
      forged_evidence[:translation_coverage_certificate_digest] = Digest::SHA256.hexdigest(JSON.generate(forged_coverage))
      assert_equal forged_evidence[:translation_node_certificate_digest], Digest::SHA256.hexdigest(JSON.generate(forged_node_rows))
      assert_equal forged_evidence[:translation_coverage_certificate_digest], Digest::SHA256.hexdigest(JSON.generate(forged_coverage))
      bridge_rejected = RubyVow::EvidenceChecker.verify_isolated(path, forged_rows, require_full_k: true,
        timeout_seconds: 630, lean_timeout_seconds: 600)
      refute bridge_rejected.fetch(:valid), 'a fabricated AST row bypassed independent Prism reconstruction'
      assert_includes bridge_rejected.fetch(:errors), 'FULL_K_TRANSLATION_BRIDGE_REJECTED'
    end
  end

  def test_full_k_proves_nonrecursive_same_class_static_helper_calls_from_source
    root = File.expand_path('../..', __dir__)
    Dir.mktmpdir('rubyvow-full-k-static-call-', File.join(root, 'work')) do |directory|
      path = File.join(directory, 'static_call.rbv')
      source = <<~RBV
        # rubyvow: 2.0
        class Rv37StaticCall
          verified def self.forward(value: Integer) -> Integer
            pure
            requires value >= 0
            ensures result == value
            Rv37StaticCall.identity(value)
          end

          def self.identity(value)
            value
          end
        end
      RBV
      File.write(path, source, mode: 'wb')
      proof = RubyVow::Verification::FullKProof.prove(path, lean_timeout_seconds: 90)
      assert_equal 'PROVED', proof.fetch(:status), proof.fetch(:errors).inspect
      assert_equal ['PROVED'], proof.fetch(:methods).map { |method| method.fetch(:status) }
      assert proof.fetch(:methods).all? { |method| method.fetch(:bridge_status) == 'KERNEL_CHECKED' }

      # The caller's proof binds to the helper body parsed from the same source.
      # Changing that body invalidates the caller's source-derived postcondition.
      changed = source.sub("    value\n  end\nend\n", "    value + 1\n  end\nend\n")
      refute_equal source, changed
      File.write(path, changed, mode: 'wb')
      rejected = RubyVow::Verification::FullKProof.prove(path, lean_timeout_seconds: 90)
      refute_equal 'PROVED', rejected.fetch(:status)
      refute rejected.fetch(:methods).all? { |method| method.fetch(:status) == 'PROVED' }
    end
  end

  def test_isolated_full_k_replay_accepts_collision_avoiding_helper_alpha_names
    root = File.expand_path('../..', __dir__)
    Dir.mktmpdir('rubyvow-full-k-alpha-capture-', File.join(root, 'work')) do |directory|
      path = File.join(directory, 'alpha_capture.rbv')
      File.write(path, <<~RBV)
        # rubyvow: 2.0
        class PairMath
          verified def self.apply(x: Integer, __rubyvow_inline_1_left: Integer) -> Integer
            pure
            requires x >= 0
            requires __rubyvow_inline_1_left >= 0
            ensures result == x - __rubyvow_inline_1_left
            PairMath.combine(x, __rubyvow_inline_1_left)
          end

          def self.combine(left, right)
            left - right
          end
        end
      RBV
      report = RubyVow::Verification::FullKProof.release_report(path, repository_root: root)
      assert_equal 'PROVED', report.fetch(:status), report.fetch(:errors).inspect
      replayed = RubyVow::EvidenceChecker.verify_isolated(path, report, require_full_k: true,
        timeout_seconds: 630, lean_timeout_seconds: 600)
      assert replayed.fetch(:valid), replayed.fetch(:errors).inspect
    end
  end

  def test_full_k_static_helper_resolution_rejects_ambiguous_redefinitions_and_dynamic_dispatch
    duplicate = <<~RB
      class Rv37HelperGuard
        def self.identity(value); value; end
        def self.identity(value); value + 1; end
      end
    RB
    unsupported_redefinition = <<~RB
      class Rv37HelperGuard
        def self.identity(value); value; end
        def self.identity(value); external(value); end
      end
    RB
    dynamic_redefinition = <<~RB
      class Rv37HelperGuard
        def self.identity(value); value; end
        define_singleton_method(:identity) { |value| value + 1 }
      end
    RB
    visibility_change = <<~RB
      class Rv37HelperGuard
        def self.identity(value); value; end
        private_class_method :identity
      end
    RB

    [duplicate, unsupported_redefinition, dynamic_redefinition, visibility_change].each do |source|
      helpers = RubyVow::Verification::FullKProof.prism_static_methods(source, 'Rv37HelperGuard.forward')
      refute helpers.key?('identity'), 'ambiguous or dynamic helper resolution retained a stale implementation'
    end
  end

  def test_full_k_static_helper_calls_reject_effectful_arguments_and_bodies
    method = {
      body: 'Rv37HelperGuard.identity(compute(value))', class_name: 'Rv37HelperGuard',
      params: [{ name: 'value', type: 'Integer' }]
    }
    refute RubyVow::Verification::FullKProof.static_integer_helper_call?(method),
      'effectful argument expression entered the inlined call slice'

    source = <<~RB
      class Rv37HelperGuard
        def self.identity(value)
          puts value
          value
        end
      end
    RB
    helpers = RubyVow::Verification::FullKProof.prism_static_methods(source, 'Rv37HelperGuard.forward')
    refute helpers.key?('identity'), 'effectful helper body entered the inlined call slice'
  end

  def test_isolated_full_k_replay_rejects_nontrivial_withdraw_generated_return_mutation
    root = File.expand_path('../..', __dir__)
    path = File.expand_path('../../examples/verified_withdraw.rbv', __dir__)
    report = RubyVow::Verification::FullKProof.release_report(path, repository_root: root)
    assert_equal 'PROVED', report.fetch(:status), report.fetch(:errors).inspect
    evidence = report.fetch(:translation_checks).first.fetch(:obligations).first.fetch(:evidence)
    original = evidence.fetch(:emitted_ruby)
    changed = original.sub('balance - amount', 'balance + amount')
    refute_equal original, changed, 'withdraw generated-return mutation did not reach its target'

    tampered = Marshal.load(Marshal.dump(report))
    evidence = tampered.fetch(:translation_checks).first.fetch(:obligations).first.fetch(:evidence)
    evidence[:emitted_ruby] = changed
    evidence[:emitted_ruby_digest] = Digest::SHA256.hexdigest(changed)
    evidence[:reparsed_artifact_digest] = evidence[:emitted_ruby_digest]
    rejected = RubyVow::EvidenceChecker.verify_isolated(path, tampered, require_full_k: true,
      timeout_seconds: 630, lean_timeout_seconds: 600)
    refute rejected.fetch(:valid), 'refreshed artifact hashes hid a changed withdraw return expression'
    assert_includes rejected.fetch(:errors), 'FULL_K_TRANSLATION_BYTES_MISMATCH'
  end

  def test_proves_mixed_normal_and_declared_exception_outcomes_from_source_guard
    proof = prove_changed_source(mixed_exception_source)

    assert_equal 'PROVED', proof[:status], proof[:errors].inspect
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:bridge_digest])
    assert_match(/\A[0-9a-f]{64}\z/, method[:proof_digest])
    assert_includes method[:proof], 'normal_exit_nonvacuous'
    assert_includes method[:proof], 'exception_exit_nonvacuous'
    assert_includes method[:proof], 'theorem rubyvowFullKTranslationComposition'
    assert_equal false, proof[:promotion_eligible]
  end

  def test_rejects_mixed_normal_postcondition_not_implied_by_return_branch
    source = mixed_exception_source.sub('ensures result == value + 1', 'ensures result == value + 2')
    proof = prove_changed_source(source)

    assert_equal 'REJECTED', proof[:status]
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'NOT_PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:bridge_digest])
    assert_includes method[:errors], 'LEAN_KERNEL_REJECTED'
    assert_nil method[:proof_digest]
  end

  def test_rejects_mixed_exception_postcondition_not_implied_by_raise_guard
    source = mixed_exception_source.sub('ensures_on RejectionError, value < 0', 'ensures_on RejectionError, value >= 0')
    proof = prove_changed_source(source)

    assert_equal 'REJECTED', proof[:status]
    method = proof.fetch(:methods).fetch(0)
    assert_equal 'NOT_PROVED', method[:status]
    assert_equal 'KERNEL_CHECKED', method[:bridge_status]
    assert_match(/\A[0-9a-f]{64}\z/, method[:bridge_digest])
    assert_includes method[:errors], 'LEAN_KERNEL_REJECTED'
    assert_nil method[:proof_digest]
  end

  def test_rejects_a_changed_postcondition_that_is_not_implied
    original = File.read(SOURCE, encoding: 'UTF-8')
    changed = original.sub('ensures result >= 0', 'ensures result >= 1')
    refute_equal original, changed

    Dir.mktmpdir('rubyvow-full-k-negative-') do |directory|
      path = File.join(directory, 'changed.rbv')
      File.write(path, changed, mode: 'wb')
      proof = RubyVow::Verification::FullKProof.prove(path)

      refute_equal 'PROVED', proof[:status]
      assert_equal false, proof[:complete]
      assert_equal false, proof[:promotion_eligible]
      assert_equal 'NOT_PROVED', proof.dig(:methods, 0, :status)
      assert_includes proof.dig(:methods, 0, :errors), 'LEAN_KERNEL_REJECTED'
      assert_nil proof.dig(:methods, 0, :proof_digest)
    end
  end

  def test_rejects_unverified_singleton_method_that_shadows_a_verified_target
    source = File.read(SOURCE, encoding: 'UTF-8')
    injections = [
      "  def self.withdraw(balance, amount); 0; end\n",
      "  self.define_singleton_method(:withdraw) { |a,b| 0 }\n"
    ]

    injections.each do |injection|
      changed = source.sub(/end\n\z/, injection + "end\n")
      refute_equal source, changed
      proof = prove_changed_source(changed)
      assert_equal 'REJECTED', proof[:status]
      assert_equal 'PRISM_SPEC_MISMATCH', proof.dig(:errors, 0, :code)
    end
  end

  def test_proves_a_valid_source_contract_change_with_its_new_digest
    original = File.read(SOURCE, encoding: 'UTF-8')
    changed = original.sub('requires amount > 0', 'requires amount >= 0')
    refute_equal original, changed

    Dir.mktmpdir('rubyvow-full-k-contract-') do |directory|
      path = File.join(directory, 'changed.rbv')
      File.write(path, changed, mode: 'wb')
      proof = RubyVow::Verification::FullKProof.prove(path)

      assert_equal 'PROVED', proof[:status], proof[:errors].inspect
      assert_equal false, proof[:promotion_eligible]
      refute_equal Digest::SHA256.file(SOURCE).hexdigest, proof[:source_digest]
    end
  end

  def test_raw_prism_inventory_binds_receiver_parameters_return_type_and_body
    source = File.read(SOURCE, encoding: 'UTF-8')
    raw = RubyVow::Verification::FullKProof.prism_contract_inventory(source).fetch('AccountMath.withdraw')

    assert_equal true, raw.fetch(:singleton)
    assert_equal [['balance', 'Integer'], ['amount', 'Integer']], raw.fetch(:params)
    assert_equal 'Integer', raw.fetch(:return_type)
    assert_equal 'balance - amount', raw.fetch(:body)
  end

  def test_multiline_typed_signature_preserves_locations_and_replays_through_raw_prism
    source = <<~RBV
      # rubyvow: 1
      class MultilinePolicy
        verified def self.sum(
          left: Integer,
          right: Integer
        ) -> Integer
          requires left >= 0
          requires right >= 0
          ensures result == left + right
          left + right
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('multiline.rbv', source).parse
    assert_empty parsed.errors
    method = parsed.methods.fetch(0)
    assert_equal 'MultilinePolicy.sum', method.fetch(:target)
    assert_equal [{ name: 'left', type: 'Integer', ownership: nil },
                  { name: 'right', type: 'Integer', ownership: nil }], method.fetch(:params)
    assert_equal({ line: 3, column: 2, end_line: 6, end_column: 14 }, method.fetch(:header_location))
    assert_equal [{ name: 'left', line: 4, column: 4 }, { name: 'right', line: 5, column: 4 }],
      method.fetch(:parameter_locations)

    raw = RubyVow::Verification::FullKProof.prism_contract_inventory(source).fetch('MultilinePolicy.sum')
    assert_equal [['left', 'Integer'], ['right', 'Integer']], raw.fetch(:params)
    assert_equal 'Integer', raw.fetch(:return_type)
    proof = prove_changed_source(source)
    assert_equal 'PROVED', proof.fetch(:status), proof.fetch(:errors).inspect
    assert_equal ['MultilinePolicy.sum'], proof.fetch(:targets)
  end

  def test_malformed_multiline_signature_is_diagnosed
    malformed_sources = [<<~RBV, <<~RBV]
      # rubyvow: 1
      class MultilinePolicy
        verified def self.sum(
          left: Integer,
          right: Integer
        ) Integer
          ensures result >= 0
          left + right
        end
      end
    RBV
      # rubyvow: 1
      class MultilinePolicy
        verified def self.sum(
          left: Integer,
          right: Integer
        end
      end
    RBV

    malformed_sources.each do |source|
      parsed = RubyVow::Frontend::Source.new('malformed.rbv', source).parse
      assert_empty parsed.methods
      assert_equal ['MALFORMED_METHOD_SIGNATURE'], parsed.errors.map { |item| item.fetch(:code) }
      assert_equal 3, parsed.errors.first.fetch(:line)
    end
  end

  def test_raw_prism_contract_inventory_qualifies_nested_module_namespaces
    source = <<~RBV
      # rubyvow: 1
      module Outer
        module Inner
          verified def self.increment(value: Integer) -> Integer
            pure
            requires value >= 0
            ensures result == value + 1
            value + 1
          end
        end
      end
    RBV

    inventory = RubyVow::Verification::FullKProof.prism_contract_inventory(source)
    row = inventory.fetch('Outer::Inner.increment')

    assert_equal [['value', 'Integer']], row.fetch(:params)
    assert_equal 'value + 1', row.fetch(:body)
    assert_equal [['ensures', 'result == value + 1']], row.fetch(:clauses).last(1)
  end

  def test_rejects_raw_body_with_an_extra_statement
    source = File.read(SOURCE, encoding: 'UTF-8')
    changed = source.sub(/    balance - amount\r?\n/, "    balance - amount; 0\n")
    refute_equal source, changed

    proof = prove_changed_source(changed)

    assert_equal 'REJECTED', proof[:status]
    assert_equal 'PRISM_SPEC_MISMATCH', proof.dig(:errors, 0, :code)
  end

  def test_rejects_receiver_change_outside_static_target_scope
    source = File.read(SOURCE, encoding: 'UTF-8')
    changed = source.sub('def self.withdraw(', 'def withdraw(')
    refute_equal source, changed

    proof = prove_changed_source(changed)

    refute_equal 'PROVED', proof[:status]
    refute_equal true, proof[:promotion_eligible]
  end

  def test_rejects_changed_raw_parameter_type
    source = File.read(SOURCE, encoding: 'UTF-8')
    changed = source.sub('balance: Integer', 'balance: Bool')
    refute_equal source, changed

    proof = prove_changed_source(changed)

    refute_equal 'PROVED', proof[:status]
    refute_equal true, proof[:promotion_eligible]
  end

  def test_rejects_a_contradictory_precondition_without_a_nonvacuity_witness
    original = File.read(SOURCE, encoding: 'UTF-8')
    changed = original.sub('requires amount > 0', "requires amount > 0\n    requires amount < 0")
    refute_equal original, changed

    Dir.mktmpdir('rubyvow-full-k-empty-domain-') do |directory|
      path = File.join(directory, 'empty-domain.rbv')
      File.write(path, changed, mode: 'wb')
      proof = RubyVow::Verification::FullKProof.prove(path)

      refute_equal 'PROVED', proof[:status]
      assert_equal 'NOT_PROVED', proof.dig(:methods, 0, :status)
      assert_includes proof.dig(:methods, 0, :errors), 'NONVACUOUS_DOMAIN_NOT_ESTABLISHED'
    end
  end

  def test_raw_prism_expected_source_normalizes_terminal_returns_and_fails_closed_after_them
    row = { params: [['value', 'Integer']], records: {} }

    assert_equal '.add (.variable "value") (.integer (1))',
      RubyVow::Verification::FullKProof.prism_k_expression_term('return value + 1', row)
    assert_equal '.branch (.less (.variable "value") (.integer (0))) ' \
      '(.add (.variable "value") (.integer (1))) (.add (.variable "value") (.integer (2)))',
      RubyVow::Verification::FullKProof.prism_k_expression_term(
        'if value < 0; return value + 1; else; value + 2; end', row)

    error = assert_raises(ArgumentError) do
      RubyVow::Verification::FullKProof.prism_k_expression_term(
        'if value < 0; return value + 1; end; value + 2', row)
    end
    assert_equal 'PRISM_SOURCE_EXPRESSION_ARITY', error.message
  end

  private

  def prove_changed_source(source)
    Dir.mktmpdir('rubyvow-full-k-raw-prism-') do |directory|
      path = File.join(directory, 'changed.rbv')
      File.write(path, source, mode: 'wb')
      RubyVow::Verification::FullKProof.prove(path)
    end
  end

  def mixed_exception_source
    <<~RBV
      # rubyvow: 1
      exception RejectionError
      class MixedOutcome
        verified def self.increment(value: Integer) -> Integer
          requires true
          ensures result == value + 1
          fails RejectionError
          ensures_on RejectionError, value < 0
          if value < 0
            raise RejectionError
          else
            return value + 1
          end
        end
      end
    RBV
  end
end
