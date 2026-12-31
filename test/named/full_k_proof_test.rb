# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'fileutils'
require_relative '../../lib/rubyvow/verification/full_k_proof'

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
    assert_match(/Value\.nil/, method[:proof])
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
          pure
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
    assert_includes proof, 'exception = "RejectionError"'
    assert_includes proof, 'IRExpr.raise "RejectionError"'

    changed = Marshal.load(Marshal.dump(method))
    changed[:clauses].find { |clause| clause[:kind] == 'ensures_on' }[:exception] = 'TypeError'
    assert_equal 'EXCEPTION_POST_MISMATCH', RubyVow::Verification::FullKProof.validate_exception_method(changed)

    extra_outcome = Marshal.load(Marshal.dump(method))
    extra_outcome[:clauses].find { |clause| clause[:kind] == 'fails' }[:text] = 'RejectionError, TypeError'
    extra_outcome[:clauses] << { kind: 'ensures_on', exception: 'TypeError', text: 'true' }
    assert_equal 'EXCEPTION_OUTCOME_SET_MISMATCH', RubyVow::Verification::FullKProof.validate_exception_method(extra_outcome)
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
    assert_includes proof, 'recordIntAt environment "box" 0'
    assert_includes proof, 'recordIntAt environment "box" 1'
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
    assert_includes proof, 'recordBoolAt environment "gate" 0'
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
          pure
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
    assert_equal false, proof[:promotion_eligible]
  end

  def test_rejects_false_declared_exception_postcondition_after_independent_reparse
    source = <<~RBV
      # rubyvow: 1
      exception RejectionError
      class ExceptionRelease
        verified def self.reject(value: Integer) -> Integer
          pure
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
          pure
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
