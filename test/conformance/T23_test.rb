# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T23ContractInputParityTest < Minitest::Test
  def setup
    flunk 'T23 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def test_handwritten_rb_comment_rbv_and_rbvs_make_same_contract_decision
    Dir.mktmpdir('rubyvow-t23') do |dir|
      rb = File.join(dir, 'account_comment.rb')
      rbv = File.join(dir, 'account.rbv')
      impl = File.join(dir, 'account.rb')
      rbvs = File.join(dir, 'account.rbvs')
      File.write(rb, comment_contract)
      File.write(rbv, inline_contract)
      File.write(impl, implementation)
      File.write(rbvs, sidecar_contract)

      reports = [RubyVow::Core.check(rb), RubyVow::Core.check(rbv), RubyVow::Core.check(rbvs, source_path: impl)]
      summaries = reports.map do |report|
        [report[:status], report[:target], report[:obligations].map { |o| [o[:id], o[:claim], o[:status], o[:spec_digest]] }]
      end
      assert_equal summaries.first, summaries[1]
      assert_equal summaries.first, summaries[2]
      assert_equal 'SMT_VALID', summaries.first.first
      assert_equal ['AccountMath.withdraw'], summaries.first[1]
    end
  end

  def test_duplicate_sidecar_target_is_rejected
    Dir.mktmpdir('rubyvow-t23-duplicate') do |dir|
      impl = File.join(dir, 'account.rb')
      rbvs = File.join(dir, 'account.rbvs')
      File.write(impl, implementation)
      File.write(rbvs, sidecar_contract + sidecar_contract)
      report = RubyVow::Core.check(rbvs, source_path: impl)
      assert_equal 'ERROR', report[:status]
      assert_includes report[:reason_codes], 'DUPLICATE_TARGET'
      assert_operator report.dig(:errors, 0, :line), :>, 0
    end
  end

  private

  def implementation
    <<~RUBY
      class AccountMath
        def self.withdraw(balance:, amount:)
          balance - amount
        end
      end
    RUBY
  end

  def comment_contract
    <<~RUBY
      class AccountMath
        # @vow verified (balance: Integer, amount: Integer) -> Integer
        # @pure
        # @requires balance >= 0 && amount > 0 && amount <= balance
        # @ensures result == balance - amount
        # @ensures result >= 0
        def self.withdraw(balance:, amount:)
          balance - amount
        end
      end
    RUBY
  end

  def inline_contract
    <<~RBV
      # rubyvow: 1
      class AccountMath
        verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
          pure
          requires balance >= 0 && amount > 0 && amount <= balance
          ensures result == balance - amount
          ensures result >= 0
          balance - amount
        end
      end
    RBV
  end

  def sidecar_contract
    <<~RBVS
      spec AccountMath.withdraw
        verified (balance: Integer, amount: Integer) -> Integer
        pure
        requires balance >= 0 && amount > 0 && amount <= balance
        ensures result == balance - amount
        ensures result >= 0
      end
    RBVS
  end
end
