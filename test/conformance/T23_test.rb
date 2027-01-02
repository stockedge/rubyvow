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

  def test_parenthesized_multiline_clauses_normalize_across_all_contract_sources
    Dir.mktmpdir('rubyvow-t23-multiline') do |dir|
      rb = File.join(dir, 'account_comment.rb')
      rbv = File.join(dir, 'account.rbv')
      impl = File.join(dir, 'account.rb')
      rbvs = File.join(dir, 'account.rbvs')
      File.write(rb, multiline_comment_contract)
      File.write(rbv, multiline_inline_contract)
      File.write(impl, implementation)
      File.write(rbvs, multiline_sidecar_contract)

      parsed = [
        RubyVow::Frontend::Source.new(rb, File.read(rb)).parse,
        RubyVow::Frontend::Source.new(rbv, File.read(rbv)).parse,
        RubyVow::Frontend::Source.new(rbvs, File.read(rbvs), source_path: impl).parse
      ]
      parsed.each { |result| assert_empty result.errors, result.errors.inspect }
      expected = [
        ['requires', '(balance >= 0 && amount > 0 && amount <= balance)'],
        ['ensures', '(result == (balance - amount))'],
        ['ensures', '(result >= 0)']
      ]
      parsed.each do |result|
        assert_equal expected, result.methods.fetch(0).fetch(:clauses)
          .select { |clause| %w[requires ensures].include?(clause[:kind]) }
          .map { |clause| [clause[:kind], clause[:text]] }
      end
      assert_equal [4, 8, 13], parsed[0].methods.fetch(0).fetch(:clauses).select { |clause| %w[requires ensures].include?(clause[:kind]) }.map { |clause| clause[:line] }
      assert_equal 5, parsed[1].methods.fetch(0).dig(:clauses, 1, :line)
      assert_equal [4, 8, 13], parsed[2].methods.fetch(0).fetch(:clauses).select { |clause| %w[requires ensures].include?(clause[:kind]) }.map { |clause| clause[:line] }

      reports = [RubyVow::Core.check(rb), RubyVow::Core.check(rbv), RubyVow::Core.check(rbvs, source_path: impl)]
      summaries = reports.map do |report|
        contract_rows = report[:obligations].reject { |item| item[:id].include?(':call_precondition@') }
        [report[:target], contract_rows.map { |item| [item[:id], item[:claim], item[:status], item[:spec_digest]] }]
      end
      assert_equal summaries.first, summaries[1]
      assert_equal summaries.first, summaries[2]
      assert reports.all? do |report|
        report[:obligations].reject { |item| item[:id].include?(':call_precondition@') }.all? { |item| item[:status] == 'SMT_VALID' }
      end

      build_output = File.join(dir, 'built')
      RubyVow::Build.build(inputs: [rbv], output: build_output)
      generated = File.binread(File.join(build_output, 'account.rb'))
      assert Prism.parse(generated).success?
      assert_includes generated, 'def self.withdraw(balance:, amount:)'
      refute_includes generated, 'requires ('
      refute_includes generated, 'amount <= balance'
      line_map = JSON.parse(File.read(File.join(build_output, 'rubyvow-map.json'))).dig('files', 0, 'line_map')
      body_output_line = generated.lines.index { |line| line.include?('balance - amount') } + 1
      assert_equal parsed[1].methods.fetch(0).fetch(:body_line), line_map.fetch(body_output_line - 1).fetch('source_line')
    end
  end

  def test_unterminated_parenthesized_clauses_fail_without_consuming_ruby_body
    Dir.mktmpdir('rubyvow-t23-unclosed') do |dir|
      rbv = File.join(dir, 'unclosed.rbv')
      source = <<~RBV
        # rubyvow: 1
        class UnclosedRule
          verified def self.value(x: Integer) -> Integer
            requires (
              x + 1
          end
        end
      RBV
      File.write(rbv, source)
      parsed = RubyVow::Frontend::Source.new(rbv, source).parse
      assert_includes parsed.errors.map { |error| error[:code] }, 'UNTERMINATED_CONTRACT_EXPRESSION'
      assert_equal 'x + 1', parsed.methods.fetch(0).fetch(:body)
      assert_raises(ArgumentError) { RubyVow::Build.build(inputs: [rbv], output: File.join(dir, 'built')) }

      implementation_path = File.join(dir, 'implementation.rb')
      File.write(implementation_path, "class UnclosedRule\n  def self.value(x:)\n    x + 1\n  end\nend\n")
      sidecar_path = File.join(dir, 'unclosed.rbvs')
      sidecar = <<~RBVS
        spec UnclosedRule.value
          verified (x: Integer) -> Integer
          requires (
            x >= 0
        end
      RBVS
      File.write(sidecar_path, sidecar)
      sidecar_result = RubyVow::Frontend::Source.new(sidecar_path, sidecar, source_path: implementation_path).parse
      assert_includes sidecar_result.errors.map { |error| error[:code] }, 'UNTERMINATED_CONTRACT_EXPRESSION'

      comment_path = File.join(dir, 'comment.rb')
      comment_source = <<~RUBY
        class UnclosedRule
          # @vow verified (x: Integer) -> Integer
          # @requires (
          #   x >= 0
          def self.value(x:)
            x + 1
          end
        end
      RUBY
      File.write(comment_path, comment_source)
      comment_result = RubyVow::Frontend::Source.new(comment_path, comment_source).parse
      assert_includes comment_result.errors.map { |error| error[:code] }, 'UNTERMINATED_CONTRACT_EXPRESSION'
      assert_equal 'x + 1', comment_result.methods.fetch(0).fetch(:body)
    end
  end

  def test_parenthesized_contract_counts_bare_call_parentheses_through_build
    Dir.mktmpdir('rubyvow-t23-call-parens') do |dir|
      input = File.join(dir, 'call_parens.rbv')
      source = <<~RBV
        # rubyvow: 1
        class CallParentheses
          verified def self.value(x: Integer) -> Integer
            ensures old(
              x
            ) == x
            x
          end
        end
      RBV
      File.write(input, source)
      parsed = RubyVow::Frontend::Source.new(input, source).parse
      assert_empty parsed.errors, parsed.errors.inspect
      assert_equal 'old(x) == x', parsed.methods.fetch(0).dig(:clauses, 0, :text)
      output = File.join(dir, 'built')
      RubyVow::Build.build(inputs: [input], output: output)
      generated = File.binread(File.join(output, 'call_parens.rb'))
      assert Prism.parse(generated).success?
      refute_includes generated, 'old('
      map = JSON.parse(File.read(File.join(output, 'rubyvow-map.json'))).dig('files', 0, 'line_map')
      body_line = generated.lines.index { |line| line.strip == 'x' } + 1
      assert_equal parsed.methods.fetch(0).fetch(:body_line), map.fetch(body_line - 1).fetch('source_line')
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

  def multiline_comment_contract
    <<~RUBY
      class AccountMath
        # @vow verified (balance: Integer, amount: Integer) -> Integer
        # @pure
        # @requires (
        #   balance >= 0 && amount > 0 &&
        #   amount <= balance
        # )
        # @ensures (
        #   result == (
        #     balance - amount
        #   )
        # )
        # @ensures (result >= 0)
        def self.withdraw(balance:, amount:)
          balance - amount
        end
      end
    RUBY
  end

  def multiline_inline_contract
    <<~RBV
      # rubyvow: 1
      class AccountMath
        verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
          pure
          requires (
            balance >= 0 && amount > 0 &&
            amount <= balance
          )
          ensures (
            result == (
              balance - amount
            )
          )
          ensures (result >= 0)
          balance - amount
        end
      end
    RBV
  end

  def multiline_sidecar_contract
    <<~RBVS
      spec AccountMath.withdraw
        verified (balance: Integer, amount: Integer) -> Integer
        pure
        requires (
          balance >= 0 && amount > 0 &&
          amount <= balance
        )
        ensures (
          result == (
            balance - amount
          )
        )
        ensures (result >= 0)
      end
    RBVS
  end
end
