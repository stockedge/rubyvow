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
end
