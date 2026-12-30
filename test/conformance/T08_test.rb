# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T08DirectRecursionTerminationTest < Minitest::Test
  def setup
    flunk 'T08 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
  end

  def test_n_minus_one_recursive_call_has_a_checked_measure_obligation
    report = check('countdown(n - 1)')
    termination = report[:obligations].find { |o| o[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'SMT_VALID', termination[:status], termination.inspect
    assert_equal 'smt', termination[:backend]
    assert_includes termination.dig(:evidence, :lean_source), 'rubyvow_measure'
    assert_includes termination.dig(:evidence, :lean_source), 'rubyvow_callee_pre'
    assert_equal %w[Classical.choice Quot.sound propext], termination.dig(:evidence, :used_axioms).sort
    assert_equal %w[Classical.choice Quot.sound propext], termination.dig(:evidence, :approved_axiom_types).keys.sort
  end

  def test_recursive_call_without_decrease_is_refuted_with_model
    report = check('countdown(n)')
    termination = report[:obligations].find { |o| o[:id].end_with?(':termination') }
    refute_nil termination
    assert_equal 'REFUTED', termination[:status]
    assert_equal 1, termination.dig(:counterexample, 'n')
    assert_equal 1, termination.dig(:counterexample, 'next_measure')
  end

  def test_recursive_call_that_breaks_callee_precondition_is_refuted
    report = check('countdown(n - 1)', requires: ['n >= 2'])
    termination = report[:obligations].find { |o| o[:id].end_with?(':termination') }
    assert_equal 'REFUTED', termination[:status]
    assert_includes termination[:reason_codes], 'RECURSIVE_PRECONDITION_REFUTED'
  end

  private

  def check(recursive_call, requires: ['n >= 0'])
    source = <<~RBV
      # rubyvow: 1
      class T08Recursion
        total def self.countdown(n: Integer) -> Integer
          #{requires.map { |r| "requires #{r}" }.join("\n        ")}
          decreases n
          ensures result == 0
          n > 0 ? #{recursive_call} : 0
        end
      end
    RBV
    Dir.mktmpdir('rubyvow-t08') do |dir|
      path = File.join(dir, 'recursion.rbv')
      File.write(path, source)
      RubyVow::Core.check(path)
    end
  end
end
