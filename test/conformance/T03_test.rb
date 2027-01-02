# frozen_string_literal: true

require 'minitest/autorun'
require 'open3'
require 'rbconfig'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'
require_relative '../runtime/string_boundary_test'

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

  def test_bool_contract_has_the_same_core_result_in_comment_inline_and_sidecar_inputs
    Dir.mktmpdir('rubyvow-t03-bool-parity') do |dir|
      comment = File.join(dir, 'comment.rb')
      inline = File.join(dir, 'inline.rbv')
      implementation = File.join(dir, 'implementation.rb')
      sidecar = File.join(dir, 'contract.rbvs')
      File.write(comment, <<~RUBY)
        class T03Parity
          # @vow verified (flag: Bool) -> Bool
          # @pure
          # @ensures result == flag
          def self.identity(flag:)
            flag
          end
        end
      RUBY
      File.write(inline, <<~RBV)
        # rubyvow: 1
        class T03Parity
          verified def self.identity(flag: Bool) -> Bool
            pure
            ensures result == flag
            flag
          end
        end
      RBV
      File.write(implementation, <<~RUBY)
        class T03Parity
          def self.identity(flag:)
            flag
          end
        end
      RUBY
      File.write(sidecar, <<~RBVS)
        spec T03Parity.identity
        verified (flag: Bool) -> Bool
          pure
          ensures result == flag
        end
      RBVS

      reports = [RubyVow::Core.check(comment), RubyVow::Core.check(inline), RubyVow::Core.check(sidecar, source_path: implementation)]
      summaries = reports.map do |report|
        [report[:status], report[:target], report[:obligations].map { |item| [item[:claim], item[:status]] }]
      end
      assert_equal summaries.first, summaries[1]
      assert_equal summaries.first, summaries[2]
      assert_equal 'SMT_VALID', summaries.first.first, reports.map { |report| [report[:status], report[:errors], report[:reason_codes]] }.inspect
    end
  end

  def test_known_nullable_syntax_parses_in_all_contract_inputs_and_guarded_core_proves
    Dir.mktmpdir('rubyvow-t03-nullable-parity') do |dir|
      comment = File.join(dir, 'comment.rb')
      inline = File.join(dir, 'inline.rbv')
      implementation = File.join(dir, 'implementation.rb')
      sidecar = File.join(dir, 'contract.rbvs')
      File.write(comment, <<~RUBY)
        class T03NullableParity
          # @vow verified (value: Integer?) -> Integer
          # @requires value != nil
          # @ensures result == value
          def self.identity(value:)
            value
          end
        end
      RUBY
      File.write(inline, <<~RBV)
        # rubyvow: 1
        class T03NullableParity
          verified def self.identity(value: Integer?) -> Integer
            requires value != nil
            ensures result == value
            value
          end
        end
      RBV
      File.write(implementation, <<~RUBY)
        class T03NullableParity
          def self.identity(value:)
            value
          end
        end
      RUBY
      File.write(sidecar, <<~RBVS)
        spec T03NullableParity.identity
        verified (value: Integer?) -> Integer
          requires value != nil
          ensures result == value
        end
      RBVS

      parsed = [
        RubyVow::Frontend::Source.new(comment, File.read(comment)).parse,
        RubyVow::Frontend::Source.new(inline, File.read(inline)).parse,
        RubyVow::Frontend::Source.new(sidecar, File.read(sidecar), source_path: implementation).parse
      ]
      assert parsed.all? { |result| result.errors.empty? }, parsed.map(&:errors).inspect
      assert parsed.all? { |result| result.methods.first[:params].first[:type] == 'Integer?' }
      guarded = RubyVow::Core.check(inline)
      assert_equal 'SMT_VALID', guarded[:status], guarded[:reason_codes].inspect
    end
  end

  def test_unknown_and_malformed_method_types_are_rejected_in_each_input_form
    %w[MissingTenant Array\[\]].each do |type|
      Dir.mktmpdir('rubyvow-t03-type-reject') do |dir|
        comment = File.join(dir, 'comment.rb')
        inline = File.join(dir, 'inline.rbv')
        implementation = File.join(dir, 'implementation.rb')
        sidecar = File.join(dir, 'contract.rbvs')
        File.write(comment, "class T03Bad\n  # @vow verified (value: #{type}) -> Integer\n  # @ensures result == 1\n  def self.value(value:)\n    1\n  end\nend\n")
        File.write(inline, "# rubyvow: 1\nclass T03Bad\n  verified def self.value(value: #{type}) -> Integer\n    ensures result == 1\n    1\n  end\nend\n")
        File.write(implementation, "class T03Bad\n  def self.value(value:)\n    1\n  end\nend\n")
        File.write(sidecar, "spec T03Bad.value\nverified (value: #{type}) -> Integer\n  ensures result == 1\nend\n")
        inputs = [
          RubyVow::Frontend::Source.new(comment, File.read(comment)).parse,
          RubyVow::Frontend::Source.new(inline, File.read(inline)).parse,
          RubyVow::Frontend::Source.new(sidecar, File.read(sidecar), source_path: implementation).parse
        ]
        assert inputs.all? { |result| !result.errors.empty? }, "#{type} unexpectedly parsed in every form"
        refute inputs.any? { |result| result.errors.empty? && !result.methods.empty? }, "#{type} unexpectedly produced a method"
        if type == 'MissingTenant'
          report = RubyVow::Core.check(inline)
          assert_equal 'ERROR', report[:status]
          assert_includes report[:reason_codes], 'UNKNOWN_TYPE'
        end
      end
    end
  end

  def test_known_but_unimplemented_string_types_are_not_claimed_proved
    Dir.mktmpdir('rubyvow-t03-string') do |dir|
      comment = File.join(dir, 'comment.rb')
      inline = File.join(dir, 'inline.rbv')
      implementation = File.join(dir, 'implementation.rb')
      sidecar = File.join(dir, 'contract.rbvs')
      File.write(comment, "class T03String\n  # @vow verified (value: String) -> String\n  # @pure\n  # @ensures result == value\n  def self.identity(value:)\n    value\n  end\nend\n")
      File.write(inline, "# rubyvow: 1\nclass T03String\n  verified def self.identity(value: String) -> String\n    pure\n    ensures result == value\n    value\n  end\nend\n")
      File.write(implementation, "class T03String\n  def self.identity(value:)\n    value\n  end\nend\n")
      File.write(sidecar, "spec T03String.identity\nverified (value: String) -> String\n  pure\n  ensures result == value\nend\n")
      parsed = [
        RubyVow::Frontend::Source.new(comment, File.read(comment)).parse,
        RubyVow::Frontend::Source.new(inline, File.read(inline)).parse,
        RubyVow::Frontend::Source.new(sidecar, File.read(sidecar), source_path: implementation).parse
      ]
      assert parsed.all? { |result| result.errors.empty? }, parsed.map(&:errors).inspect
      assert parsed.all? { |result| result.methods.first[:params].first[:type] == 'String' }
      reports = [RubyVow::Core.check(comment), RubyVow::Core.check(inline), RubyVow::Core.check(sidecar, source_path: implementation)]
      assert reports.all? { |report| report[:status] == 'UNKNOWN' }, reports.map { |report| [report[:status], report[:reason_codes]] }.inspect
      assert reports.all? { |report| report[:reason_codes].include?('TYPE_BACKEND_UNSUPPORTED') }
    end
  end
end
