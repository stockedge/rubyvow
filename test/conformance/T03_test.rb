# frozen_string_literal: true

require 'minitest/autorun'
require 'open3'
require 'rbconfig'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T03ArbitraryPrecisionWithdrawTest < Minitest::Test
  def setup
    flunk 'T03 requires a real Z3 executable; set RUBYVOW_Z3' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
    @report = RubyVow::Core.check(File.expand_path('../withdraw.rbv', __dir__))
    assert_equal 'SMT_VALID', @report[:status]
  end

  def test_smt_and_lean_confirm_all_withdraw_obligations
    assert_equal 2, @report[:obligations].length
    @report[:obligations].each do |obligation|
      assert_equal 'SMT_VALID', obligation[:status]
      assert_equal 'smt', obligation[:backend]
      assert_includes obligation.dig(:evidence, :lean_source), 'theorem rubyvow_post_'
      assert obligation.dig(:evidence, :lean_valid), obligation.dig(:evidence, :lean_output)
      refute_match(/error:/i, obligation.dig(:evidence, :lean_output))
      assert_equal %w[Classical.choice Quot.sound propext], obligation.dig(:evidence, :used_axioms).sort
      assert_equal %w[Classical.choice Quot.sound propext], obligation.dig(:evidence, :approved_axiom_types).keys.sort
      assert_equal 'unsat', obligation.dig(:evidence, :z3).lines.last.strip
    end
  end

  def test_withdraw_ir_uses_unbounded_ruby_integer_arithmetic
    path = File.expand_path('../withdraw.rbv', __dir__)
    method = RubyVow::Frontend::Source.new(path, File.binread(path)).parse.methods.first
    body = RubyVow::IR::Expression.new(method[:body])
    values = [[100, 30, 70], [100, 100, 0], [2**100, 1, (2**100) - 1]]
    values.each do |balance, amount, expected|
      assert_equal expected, body.evaluate('balance' => balance, 'amount' => amount)
      declarations = "(declare-const balance Int)\n(declare-const amount Int)"
      script = "(set-logic ALL)\n#{declarations}\n(assert (= balance #{balance}))\n(assert (= amount #{amount}))\n(assert (not (= #{body.smt} #{expected})))"
      assert_equal :unsat, RubyVow::Verification::Z3.new.check_unsat(script)[:status], "SMT case #{balance}, #{amount}"
    end
    lean_terms = values.each_with_index.map do |(balance, amount, expected), i|
      "theorem withdraw_value_#{i + 1} : (#{balance} : Int) - #{amount} = #{expected} := by omega"
    end
    lean = RubyVow::Verification::Lean.new.check((['import Std', 'set_option autoImplicit false'] + lean_terms).join("\n"))
    assert lean[:valid], lean[:output]
  end

  def test_f01_subtraction_to_addition_mutant_matches_real_cruby_counterexample
    original_path = File.expand_path('../withdraw.rbv', __dir__)
    mutant_source = File.read(original_path).sub(/^([ \t]*)balance - amount\r?$/, '\\1balance + amount')
    refute_equal File.read(original_path), mutant_source, 'mutation probe did not change the arithmetic body'
    Dir.mktmpdir('rubyvow-f01') do |dir|
      mutant_path = File.join(dir, 'withdraw-mutant.rbv')
      File.write(mutant_path, mutant_source)
      report = RubyVow::Core.check(mutant_path)
      assert_equal 'REFUTED', report[:status]
      obligation = report[:obligations].find { |item| item[:status] == 'REFUTED' }
      refute_nil obligation
      counterexample = obligation.fetch(:counterexample)
      balance = counterexample.fetch('balance')
      amount = counterexample.fetch('amount')
      ruby_source = <<~RUBY
        class RuntimeWithdrawMutant
          def self.call(balance, amount)
            balance + amount
          end
        end
        puts RuntimeWithdrawMutant.call(#{balance}, #{amount})
      RUBY
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, '-e', ruby_source)
      assert status.success?, stderr
      runtime_result = Integer(stdout.strip, 10)
      assert_equal balance + amount, runtime_result
      refute_equal balance - amount, runtime_result
      assert_equal runtime_result, obligation.dig(:counterexample, 'result')
    end
  end
end
