# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T28ScalarStateTest < Minitest::Test
  def setup
    flunk 'T28 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def test_withdraw_proves_invariant_and_normal_exit_contract
    result = RubyVow::Verification::StateChecker.new.check(withdraw_source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_operator result[:obligations].length, :>=, 4
    assert result[:obligations].all? { |obligation| obligation[:evidence][:lean_valid] && obligation[:status] == 'CONDITIONAL' }
    assert_includes result[:state_boundaries].map { |boundary| boundary[:kind] }, 'initialization'
    assert_includes result[:state_boundaries].map { |boundary| boundary[:kind] }, 'public_entry'
    assert_includes result[:state_boundaries].map { |boundary| boundary[:kind] }, 'normal_exit'
    assert_equal 'entry_scalar_value_copy', result.dig(:state_snapshot, :kind)
    assert_equal true, result.dig(:state_snapshot, :alias_free)
    assert result[:obligations].any? { |obligation| obligation[:frame_preserved_fields]&.include?('@reserve') }
    assert_equal ['@balance >= 0'], result.dig(:state_boundaries).find { |boundary| boundary[:kind] == 'public_entry' }.fetch(:invariants)
  end

  def test_state_vacuity_uses_original_source_and_keeps_namespaces_distinct
    authored_tautologies = [
      withdraw_source.sub('ensures result == old(@balance) - amount', 'ensures true'),
      withdraw_source.sub('ensures result == old(@balance) - amount', 'ensures @balance == @balance'),
      withdraw_source.sub('ensures result == old(@balance) - amount', 'ensures true || amount > 0')
    ]
    authored_tautologies.each do |source|
      result = RubyVow::Verification::StateChecker.new.check(source)
      assert_equal 'UNKNOWN', result[:status], result.inspect
      row = result[:obligations].find { |item| item[:id] == 'withdraw:ensures:1' }
      assert_equal 'UNKNOWN', row.fetch(:status), row.inspect
      assert_includes row.fetch(:reason_codes), 'SPECIFICATION_VACUOUS'
      assert_equal true, row.dig(:evidence, :state_postcondition_origin, :source_vacuous)
    end

    # The initializer's source clause relates distinct values: the field being
    # initialized and the parameter. Lowering substitutes both to the same IR
    # variable, but source provenance must preserve its conditional result.
    source_relation = withdraw_source.sub('ensures result == balance',
      "ensures result == balance\n        ensures @balance == balance")
    result = RubyVow::Verification::StateChecker.new.check(source_relation)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert(result[:obligations].any? do |item|
      item[:id] == 'initialize:ensures:2' && item[:status] == 'CONDITIONAL' && item.dig(:evidence, :lean_valid)
    end, result[:obligations].inspect)
    origin = result[:obligations].find { |item| item[:id] == 'initialize:ensures:2' }.dig(:evidence, :state_postcondition_origin)
    assert_equal '@balance == balance', origin.fetch(:source_text)
    assert_equal false, origin.fetch(:source_vacuous)

    # Existing valid operation postconditions also become identities only
    # after substitution of the recognized source update.
    valid = RubyVow::Verification::StateChecker.new.check(withdraw_source)
    assert_equal 'CONDITIONAL', valid[:status], valid.inspect
    assert valid[:obligations].all? { |item| item[:status] == 'CONDITIONAL' }
  end

  def test_core_check_uses_the_verified_class_source_path
    Dir.mktmpdir('rubyvow-t28') do |dir|
      path = File.join(dir, 'account.rbv')
      File.write(path, withdraw_source)
      report = RubyVow::Core.check(path)
      assert_equal 'CONDITIONAL', report[:status], report.inspect
      assert_equal ['withdraw'], report[:target]
      assert report[:obligations].length >= 3
    end
  end

  def test_all_public_operations_keep_normal_and_exception_invariant_boundaries
    deposit = <<~RBV
      verified def deposit(amount: Integer) -> Integer
        requires amount > 0
        modifies @balance
        ensures result == old(@balance) + amount
        ensures @balance == old(@balance) + amount
        @balance = @balance + amount
        @balance
      end
    RBV
    reject = <<~RBV
      verified def reject(amount: Integer) -> Integer
        requires amount > @balance
        modifies @balance
        fails InsufficientFunds
        ensures_on InsufficientFunds, @balance == old(@balance)
        raise InsufficientFunds
      end
    RBV
    source = append_public_methods(withdraw_source, deposit + reject)

    result = RubyVow::Verification::StateChecker.new.check(source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal %w[withdraw deposit reject], result.fetch(:target)
    assert result.fetch(:obligations).all? { |item| item[:status] == 'CONDITIONAL' && item.dig(:evidence, :lean_valid) },
      result.fetch(:obligations).inspect
    boundaries = result.fetch(:state_boundaries)
    assert_equal %w[withdraw deposit reject], boundaries.select { |item| item[:kind] == 'public_entry' }.map { |item| item[:method] }
    assert_equal ['initialize'], boundaries.select { |item| item[:kind] == 'initialization' }.map { |item| item[:method] }
    assert_equal %w[initialize withdraw deposit], boundaries.select { |item| item[:kind] == 'normal_exit' }.map { |item| item[:method] }
    assert_equal ['reject'], boundaries.select { |item| item[:kind] == 'exception_exit' }.map { |item| item[:method] }
    assert result.fetch(:obligations).any? { |item| item[:id].to_s.start_with?('reject:') && item[:state_boundaries].include?('exception_exit') }

    Dir.mktmpdir('rubyvow-t28-multiple') do |dir|
      path = File.join(dir, 'account.rbv')
      File.write(path, source)
      core_report = RubyVow::Core.check(path)
      refute_equal 'PROVED', core_report[:status]
      assert_equal %w[withdraw deposit reject], core_report[:target]
      assert_includes core_report[:reason_codes], 'K_TRANSLATION_OUTSIDE_SCOPE'
      state_obligations = core_report[:obligations].select { |item| %w[initialize withdraw deposit reject].any? { |name| item[:id].start_with?("#{name}:") } }
      refute_empty state_obligations
      assert_includes state_obligations.flat_map { |item| item[:state_boundaries] || [] }, 'normal_exit'
      deposit_obligations = state_obligations.select { |item| item[:id].start_with?('deposit:') }
      refute_empty deposit_obligations
      assert deposit_obligations.all? { |item| item[:status] == 'CONDITIONAL' }, deposit_obligations.inspect
      deposit_obligations.each do |item|
        lean_source = item.dig(:evidence, :lean_source).to_s
        guard = lean_source.lines.find { |line| line.include?('(hpre :') }
        refute_nil guard, item.inspect
        assert_includes guard, 'balance'
        assert_includes guard, 'amount'
      end
      assert deposit_obligations.all? { |item| item[:state_boundaries]&.include?('public_entry') && item[:state_boundaries]&.include?('normal_exit') },
        deposit_obligations.inspect
      reject_obligations = state_obligations.select { |item| item[:id].start_with?('reject:') }
      assert reject_obligations.any? { |item| item[:state_boundaries]&.include?('exception_exit') }, reject_obligations.inspect
    end

    changed_reject = reject.sub('raise InsufficientFunds', "@balance = @balance - amount\n        raise InsufficientFunds")
    changed = RubyVow::Verification::StateChecker.new.check(append_public_methods(withdraw_source, deposit + changed_reject))
    assert_equal 'REFUTED', changed[:status], changed.inspect
    refuted = changed.fetch(:obligations).find { |item| item[:id] == 'reject:exception_state' }
    refute_nil refuted, changed.fetch(:obligations).inspect
    assert_includes refuted.fetch(:reason_codes), 'STATE_CHANGED_BEFORE_RAISE'
    assert refuted.fetch(:counterexample)

    missing_post = deposit.lines.reject { |line| line.strip.start_with?('ensures ') }.join
    missing = RubyVow::Verification::StateChecker.new.check(append_public_methods(withdraw_source, missing_post))
    assert_equal 'ERROR', missing[:status], missing.inspect
    assert_includes missing.fetch(:errors).map { |item| item[:code] }, 'MISSING_STATE_POSTCONDITION'

    duplicate = RubyVow::Verification::StateChecker.new.check(append_public_methods(withdraw_source, deposit + deposit))
    assert_equal 'ERROR', duplicate[:status], duplicate.inspect
    assert_includes duplicate.fetch(:errors).map { |item| item[:code] }, 'STATE_DUPLICATE_METHOD'
  end

  def test_core_rejects_an_unverified_method_in_a_verified_state_class
    source = withdraw_source.sub(/\nend\s*\z/, "\n" + <<~RBV.chomp)
      def unsafe(amount)
        amount
      end
      end
    RBV
    assert_equal 2, source.lines.map(&:strip).count { |line| line.match?(/\Averified def\s+/) }, source
    Dir.mktmpdir('rubyvow-t28-mixed') do |dir|
      path = File.join(dir, 'account.rbv')
      File.write(path, source)
      report = RubyVow::Core.check(path)
      assert_equal 'ERROR', report[:status], report.inspect
      assert_includes report[:reason_codes], 'STATE_UNVERIFIED_METHOD'
      refute_equal ['withdraw', 'unsafe'], report[:target]
    end
  end

  def test_insufficient_funds_exception_preserves_old_scalar_state
    result = RubyVow::Verification::StateChecker.new.check(exception_source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 'CONDITIONAL', result[:obligations].first[:status]
    assert_includes result[:state_boundaries].map { |boundary| boundary[:kind] }, 'exception_exit'
    assert_includes result[:obligations].flat_map { |obligation| obligation[:state_boundaries] }, 'exception_exit'
  end

  def test_write_after_raise_and_extra_field_write_are_rejected
    after_raise = exception_source.sub('raise InsufficientFunds', "@balance = @balance - amount\n          raise InsufficientFunds")
    result = RubyVow::Verification::StateChecker.new.check(after_raise)
    assert_equal 'REFUTED', result[:status]
    assert result[:obligations].any? { |obligation| obligation[:reason_codes]&.include?('STATE_CHANGED_BEFORE_RAISE') }

    extra_write = withdraw_source.sub('@balance = @balance - amount', "@balance = @balance - amount\n          @reserve = 0")
    result = RubyVow::Verification::StateChecker.new.check(extra_write)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'MODIFIES_VIOLATION'

    missing_frame = withdraw_source.sub('modifies @balance', 'modifies @reserve')
    result = RubyVow::Verification::StateChecker.new.check(missing_frame)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'MODIFIES_VIOLATION'
  end

  def test_noop_write_before_raise_is_not_fabricated_as_a_counterexample
    noop = exception_source.sub('raise InsufficientFunds', "@balance = @balance\n          raise InsufficientFunds")
    result = RubyVow::Verification::StateChecker.new.check(noop)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_nil result[:obligations].first[:counterexample]
    assert result[:obligations].first.dig(:evidence, :lean_valid)
  end

  def test_wrong_sign_update_and_missing_result_contract_are_rejected
    wrong_sign = withdraw_source.sub('@balance - amount', '@balance + amount')
    result = RubyVow::Verification::StateChecker.new.check(wrong_sign)
    assert_equal 'REFUTED', result[:status], result.inspect
    assert result[:obligations].any? { |obligation| !obligation[:counterexample].nil? }

    no_post = withdraw_source.lines.reject { |line| line.strip.start_with?('ensures ') }.join
    result = RubyVow::Verification::StateChecker.new.check(no_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result[:errors].map { |error| error[:code] }, 'MISSING_STATE_POSTCONDITION'

    product = withdraw_source.sub('@balance - amount', '@balance * 2')
    result = RubyVow::Verification::StateChecker.new.check(product)
    assert_equal 'REFUTED', result[:status], result.inspect
    assert result[:obligations].any? { |obligation| !obligation[:counterexample].nil? }
  end

  def test_state_rhs_substitution_preserves_multiplication_precedence
    scaled = withdraw_source
      .gsub('old(@balance) - amount', 'old(@balance) * 2')
      .gsub('@balance = @balance - amount', '@balance = @balance * 2')
    result = RubyVow::Verification::StateChecker.new.check(scaled)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_operator result[:obligations].length, :>, 0
    assert result[:obligations].all? { |obligation| obligation[:status] == 'CONDITIONAL' }
  end

  def test_publishing_state_and_broken_postcondition_are_rejected
    publication = withdraw_source.sub(/^\s*@balance$/, "yield self\n          @balance")
    assert_includes publication, 'yield self'
    result = RubyVow::Verification::StateChecker.new.check(publication)
    assert_equal 'ERROR', result[:status]
    assert_includes result.dig(:errors).map { |error| error[:code] }, 'STATE_PUBLICATION'

    mutation = withdraw_source.sub('@balance = @balance - amount', '@balance = @balance - amount - 1')
    result = RubyVow::Verification::StateChecker.new.check(mutation)
    assert_equal 'REFUTED', result[:status]
    assert result[:obligations].any? { |obligation| !obligation[:counterexample].nil? }
  end

  def test_initializer_that_can_create_an_invalid_state_is_refuted
    invalid = withdraw_source.sub('requires balance >= 0', 'requires balance >= -10')
    result = RubyVow::Verification::StateChecker.new.check(invalid)
    assert_equal 'REFUTED', result[:status], result.inspect
    assert result[:obligations].any? { |obligation| obligation[:target] == 'initialize' || obligation[:id].to_s.start_with?('initialize:') }
  end

  def test_mutable_reachable_state_outside_scalar_model_is_rejected
    nested = withdraw_source.sub('@reserve: Integer', '@reserve: Array[Integer]')
    result = RubyVow::Verification::StateChecker.new.check(nested)
    assert_equal 'ERROR', result[:status]
    assert_includes result[:errors].map { |error| error[:code] }, 'UNSUPPORTED_STATE_DECLARATION'
  end

  def test_receiver_exposure_through_calls_or_alias_assignments_is_rejected
    call_exposure = withdraw_source.sub(
      /^(\s*)@balance = @balance - amount$/,
      "\\1publish(self)\n\\1@balance = @balance - amount"
    )
    result = RubyVow::Verification::StateChecker.new.check(call_exposure)
    assert_equal 'ERROR', result[:status]
    assert_includes result[:errors].map { |error| error[:code] }, 'STATE_PUBLICATION'

    yielded = withdraw_source.sub(
      /^(\s*)@balance = @balance - amount$/,
      "\\1yield(self)\n\\1@balance = @balance - amount"
    )
    result = RubyVow::Verification::StateChecker.new.check(yielded)
    assert_equal 'ERROR', result[:status]
    assert_includes result[:errors].map { |error| error[:code] }, 'STATE_PUBLICATION'

    alias_exposure = withdraw_source.sub(
      /^(\s*)@balance = @balance - amount$/,
      "\\1receiver = self\n\\1@balance = @balance - amount"
    )
    result = RubyVow::Verification::StateChecker.new.check(alias_exposure)
    assert_equal 'ERROR', result[:status]
    refute_includes result[:errors].map { |error| error[:code] }, 'STATE_PUBLICATION'

    documented = withdraw_source.sub('verified class Account', "# receiver text: self is documented here\nverified class Account")
    result = RubyVow::Verification::StateChecker.new.check(documented)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
  end

  def test_exception_exit_rejects_a_changed_invalid_state
    changed = exception_source.sub('raise InsufficientFunds', "@balance = -1\n          raise InsufficientFunds")
    result = RubyVow::Verification::StateChecker.new.check(changed)
    assert_equal 'REFUTED', result[:status], result.inspect
    assert_includes result[:obligations].flat_map { |item| item[:reason_codes] || [] }, 'STATE_CHANGED_BEFORE_RAISE'
  end

  private

  def withdraw_source
    <<~RBV
      # rubyvow: 1.1
      verified class Account
        @balance: Integer
        @reserve: Integer
        invariant @balance >= 0
        verified def initialize(balance: Integer, reserve: Integer) -> Integer
          requires balance >= 0
          modifies @balance, @reserve
          ensures result == balance
          @balance = balance
          @reserve = reserve
          @balance
        end
        verified def withdraw(amount: Integer) -> Integer
          requires amount > 0 && amount <= @balance
          modifies @balance
          ensures result == old(@balance) - amount
          ensures @balance == old(@balance) - amount
          @balance = @balance - amount
          @balance
        end
      end
    RBV
  end

  def exception_source
    <<~RBV
      # rubyvow: 1.1
      verified class Account
        @balance: Integer
        invariant @balance >= 0
        verified def initialize(balance: Integer) -> Integer
          requires balance >= 0
          modifies @balance
          ensures result == balance
          @balance = balance
          @balance
        end
        verified def reject(amount: Integer) -> Integer
          requires amount > @balance
          modifies @balance
          fails InsufficientFunds
          ensures_on InsufficientFunds, @balance == old(@balance)
          raise InsufficientFunds
        end
      end
    RBV
  end

  def append_public_methods(source, methods)
    source.sub(/\nend\s*\z/, "\n#{methods}end\n")
  end
end
