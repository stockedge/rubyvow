# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T46SeparateGuaranteeClaimsTest < Minitest::Test
  def setup
    z3 = ENV['RUBYVOW_Z3']
    flunk 'T46 requires a real Z3 executable; set RUBYVOW_Z3' unless z3 && File.file?(z3)
  end

  def test_blocked_progress_is_unknown_and_unconstrained_recursion_is_refuted
    blocked = check(<<~RBV)
      class T46Blocked
        total def self.wait_for_signal(n: Integer) -> Integer
          requires n >= 0
          ensures result == n
          sleep()
        end
      end
    RBV
    termination = blocked[:obligations].find { |item| item[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'UNKNOWN', termination[:status]
    assert_includes termination[:reason_codes], 'BLOCKING_PROGRESS_UNPROVEN'

    recursive = check(<<~RBV)
      class T46Recursive
        total def self.loop(n: Integer) -> Integer
          requires n >= 0
          decreases n
          ensures result == 0
          n > 0 ? loop(n) : 0
        end
      end
    RBV
    termination = recursive[:obligations].find { |item| item[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'REFUTED', termination[:status]
    assert_equal 1, termination.dig(:counterexample, 'next_measure')
  end

  def test_normal_and_exception_guarantees_are_separate_and_no_raise_is_enforced
    exception = check(<<~RBV)
      class T46Exception
        verified def self.reject(value: Integer) -> Integer
          fails ArgumentError
          ensures_on ArgumentError, value == old(value)
          raise ArgumentError
        end
      end
    RBV
    assert_equal 'SMT_VALID', exception[:status], exception.inspect
    assert_equal ['T46Exception.reject:ensures_on:ArgumentError:1'], exception[:obligations].map { |item| item[:id] }

    no_raise = check(<<~RBV)
      class T46NoRaise
        verified def self.increment(value: Integer) -> Integer
          no_raise
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    assert_equal 'CONDITIONAL', no_raise[:status], no_raise.inspect
    assert_equal %w[T46NoRaise.increment:ensures:1 T46NoRaise.increment:no_raise], no_raise[:obligations].map { |item| item[:id] }.sort
    assert_equal 'CONDITIONAL', no_raise[:obligations].find { |item| item[:id].end_with?(':no_raise') }[:status]

    violation = check(<<~RBV)
      class T46NoRaiseViolation
        verified def self.fail(value: Integer) -> Integer
          no_raise
          ensures result == value
          raise ArgumentError
        end
      end
    RBV
    assert_equal 'ERROR', violation[:status], violation.inspect
    assert_includes violation[:errors].map { |error| error[:code] }, 'NO_RAISE_VIOLATION'
  end

  def test_contradictory_external_contract_has_no_feasible_exit_and_never_proves
    checker = RubyVow::Verification::Guarantees.new
    contradiction = checker.external_exit_feasibility(
      preconditions: ['input >= 0'], exits: ['result == 0 && result != 0'],
      variables: { 'input' => 'Integer', 'result' => 'Integer' }, id: 'External.call:exit_feasibility'
    )
    assert_equal 'UNKNOWN', contradiction[:status], contradiction.inspect
    assert_includes contradiction[:reason_codes], 'EXTERNAL_CONTRACT_NO_EXIT'

    feasible = checker.external_exit_feasibility(
      preconditions: ['input >= 0'], exits: ['result >= 0'],
      variables: { 'input' => 'Integer', 'result' => 'Integer' }, id: 'External.call:exit_feasibility'
    )
    assert_equal 'TESTED', feasible[:status], feasible.inspect
    assert_equal 'EXTERNAL_EXIT_WITNESS_ONLY', feasible[:reason_codes].first
  end

  private

  def check(source)
    Dir.mktmpdir('rubyvow-t46') do |dir|
      path = File.join(dir, 'guarantees.rbv')
      File.write(path, source)
      RubyVow::Core.check(path)
    end
  end
end
