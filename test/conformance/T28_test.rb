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
    assert_equal 3, result[:obligations].length
    assert result[:obligations].all? { |obligation| obligation[:evidence][:lean_valid] && obligation[:status] == 'CONDITIONAL' }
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

  def test_core_rejects_a_mixed_state_file_instead_of_omitting_another_method
    source = withdraw_source.sub(/\nend\s*\z/, "\n" + <<~RBV.chomp)
      # rubyvow: 1.1
      verified def unsafe(amount: Integer) -> Integer
        ensures result == amount + 100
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
      assert_includes report[:reason_codes], 'STATE_MULTIPLE_METHODS'
      refute_equal ['withdraw', 'unsafe'], report[:target]
    end
  end

  def test_insufficient_funds_exception_preserves_old_scalar_state
    result = RubyVow::Verification::StateChecker.new.check(exception_source)
    assert_equal 'CONDITIONAL', result[:status], result.inspect
    assert_equal 'CONDITIONAL', result[:obligations].first[:status]
  end

  def test_write_after_raise_and_extra_field_write_are_rejected
    after_raise = exception_source.sub('raise InsufficientFunds', "@balance = @balance - amount\n          raise InsufficientFunds")
    result = RubyVow::Verification::StateChecker.new.check(after_raise)
    assert_equal 'REFUTED', result[:status]
    assert_includes result[:obligations].first[:reason_codes], 'STATE_CHANGED_BEFORE_RAISE'

    extra_write = withdraw_source.sub('@balance = @balance - amount', "@balance = @balance - amount\n          @reserve = 0")
    result = RubyVow::Verification::StateChecker.new.check(extra_write)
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
    refute_nil result[:obligations].first[:counterexample]

    no_post = withdraw_source.lines.reject { |line| line.strip.start_with?('ensures ') }.join
    result = RubyVow::Verification::StateChecker.new.check(no_post)
    assert_equal 'ERROR', result[:status]
    assert_includes result[:errors].map { |error| error[:code] }, 'MISSING_STATE_POSTCONDITION'

    product = withdraw_source.sub('@balance - amount', '@balance * 2')
    result = RubyVow::Verification::StateChecker.new.check(product)
    assert_equal 'REFUTED', result[:status], result.inspect
    refute_nil result[:obligations].first[:counterexample]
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
    refute_nil result[:obligations].first[:counterexample]
  end

  private

  def withdraw_source
    <<~RBV
      # rubyvow: 1.1
      verified class Account
        @balance: Integer
        @reserve: Integer
        invariant @balance >= 0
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
end
