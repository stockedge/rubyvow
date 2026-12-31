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

  def test_absolute_comment_rbv_and_rbvs_normalize_to_the_same_contract
    Dir.mktmpdir('rubyvow-t23-absolute') do |dir|
      rb = File.join(dir, 'absolute_comment.rb')
      rbv = File.join(dir, 'absolute.rbv')
      impl = File.join(dir, 'absolute.rb')
      rbvs = File.join(dir, 'absolute.rbvs')
      File.write(rb, absolute_comment)
      File.write(rbv, absolute_inline)
      File.write(impl, absolute_implementation)
      File.write(rbvs, absolute_sidecar)

      reports = [RubyVow::Core.check(rb), RubyVow::Core.check(rbv), RubyVow::Core.check(rbvs, source_path: impl)]
      normalized = reports.map do |report|
        [report[:status], report[:target], report[:obligations].map do |obligation|
          [obligation[:id], obligation[:claim], obligation[:status], obligation[:spec_digest]]
        end]
      end
      assert_equal normalized.first, normalized[1]
      assert_equal normalized.first, normalized[2]
      assert_equal 'SMT_VALID', normalized.first.first, reports.map { |report| [report[:status], report[:reason_codes], report[:errors]] }.inspect
      assert_equal ['AbsoluteRule.absolute'], normalized.first[1]
      assert_equal 2, normalized.first.last.length
    end
  end

  def test_contradictory_comment_and_sidecar_contract_sources_are_rejected
    Dir.mktmpdir('rubyvow-t23-conflict') do |dir|
      impl = File.join(dir, 'absolute.rb')
      rbvs = File.join(dir, 'absolute.rbvs')
      File.write(impl, absolute_implementation)
      File.write(rbvs, absolute_sidecar + absolute_sidecar.sub('result >= 0', 'result < 0'))

      report = RubyVow::Core.check(rbvs, source_path: impl)

      assert_equal 'ERROR', report[:status], report.inspect
      assert_includes report[:reason_codes], 'DUPLICATE_TARGET'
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

  def absolute_implementation
    <<~RUBY
      class AbsoluteRule
        def self.absolute(x)
          x < 0 ? -x : x
        end
      end
    RUBY
  end

  def absolute_comment
    <<~RUBY
      class AbsoluteRule
        # @vow verified (x: Integer) -> Integer
        # @pure
        # @ensures result >= 0
        # @ensures result == x || result == -x
        def self.absolute(x)
          x < 0 ? -x : x
        end
      end
    RUBY
  end

  def absolute_inline
    <<~RBV
      # rubyvow: 1
      class AbsoluteRule
        verified def self.absolute(x: Integer) -> Integer
          pure
          ensures result >= 0
          ensures result == x || result == -x
          x < 0 ? -x : x
        end
      end
    RBV
  end

  def absolute_sidecar
    <<~RBVS
      spec AbsoluteRule.absolute
        verified (x: Integer) -> Integer
        pure
        ensures result >= 0
        ensures result == x || result == -x
      end
    RBVS
  end
end
