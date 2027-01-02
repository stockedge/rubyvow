# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require 'json'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/evidence_checker'

class T24SpecfunExceptionContractTest < Minitest::Test
  def setup
    flunk 'T24 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def test_specfun_expands_into_a_source_based_normal_exit_obligation
    source = <<~RBV
      # rubyvow: 1
      specfun remaining(balance: Integer, amount: Integer) -> Integer
        balance - amount
      end
      class T24Specfun
        verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
          requires balance >= amount
          ensures result == remaining(balance, amount)
          balance - amount
        end
      end
    RBV
    report = check(source)
    assert_equal 'SMT_VALID', report[:status], report.inspect
    assert_equal 'SMT_VALID', report[:obligations].first[:status]
    assert_includes report[:obligations].first[:evidence][:lean_source], 'balance - amount'
    Dir.mktmpdir('rubyvow-t24-replay') do |directory|
      path = File.join(directory, 'specfun.rbv')
      File.write(path, source)
      replay_report = RubyVow::Core.check(path)
      replay = RubyVow::EvidenceChecker.verify(path, JSON.parse(JSON.generate(replay_report)))
      assert replay.fetch(:valid), replay.fetch(:errors).inspect
      assert_includes replay.fetch(:checked_keys), replay_report[:obligations].first[:id]
    end
  end

  def test_exception_exit_checks_old_and_ensures_on_and_replays_violation
    valid = check(<<~RBV)
      # rubyvow: 1
      class T24Exception
        verified def self.reject(balance: Integer) -> Integer
          fails ArgumentError
          ensures_on ArgumentError, balance == old(balance)
          raise ArgumentError
        end
      end
    RBV
    assert_equal 'SMT_VALID', valid[:status], valid.inspect
    assert_equal 'SMT_VALID', valid[:obligations].first[:status]

    invalid = check(<<~RBV)
      # rubyvow: 1
      class T24Exception
        verified def self.reject(balance: Integer) -> Integer
          fails ArgumentError
          ensures_on ArgumentError, balance == old(balance) + 1
          raise ArgumentError
        end
      end
    RBV
    assert_equal 'REFUTED', invalid[:status], invalid.inspect
    refute_nil invalid[:obligations].first[:counterexample]
  end

  def test_exception_type_and_missing_ensures_on_are_rejected_at_input
    mismatch = check(<<~RBV)
      # rubyvow: 1
      class T24Boundary
        verified def self.reject(balance: Integer) -> Integer
          fails ArgumentError
          ensures_on ArgumentError, balance == old(balance)
          raise TypeError
        end
      end
    RBV
    assert_equal 'ERROR', mismatch[:status]
    assert_includes mismatch[:reason_codes], 'UNDECLARED_EXCEPTION'

    missing = check(<<~RBV)
      # rubyvow: 1
      class T24Boundary
        verified def self.reject(balance: Integer) -> Integer
          fails ArgumentError, TypeError
          ensures_on ArgumentError, balance == old(balance)
          raise ArgumentError
        end
      end
    RBV
    assert_equal 'ERROR', missing[:status]
    assert_includes missing[:reason_codes], 'MISSING_EXCEPTION_POST'
  end

  private

  def check(source)
    Dir.mktmpdir('rubyvow-t24') do |dir|
      path = File.join(dir, 'contracts.rbv')
      File.write(path, "# rubyvow: 1\n#{source}")
      RubyVow::Core.check(path)
    end
  end
end
