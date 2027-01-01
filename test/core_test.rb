# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../lib/rubyvow/core'

class RubyVowCoreTest < Minitest::Test
  def check(source)
    Dir.mktmpdir('rubyvow-core') do |dir|
      path = File.join(dir, 'withdraw.rbv')
      File.write(path, source)
      return RubyVow::Core.check(path)
    end
  end

  def fixture(body: 'balance - amount')
    <<~RUBY
      # rubyvow: 1
      class AccountMath
        verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
          pure
          requires balance >= 0 && amount > 0 && amount <= balance
          ensures result == balance - amount
          ensures result >= 0
          #{body}
        end
      end
    RUBY
  end

  def test_valid_withdraw_has_nonempty_domain_and_proof_evidence
    result = check(fixture)
    assert_equal 3, result[:schema]
    assert_equal ['AccountMath.withdraw'], result[:target]
    refute_empty result[:obligations]
    refute result[:obligations].any? { |o| o[:status] == 'PROVED' }
    assert result[:obligations].any? { |o| o[:status] == 'SMT_VALID' || o[:status] == 'UNKNOWN' }
  end

  def test_addition_mutation_is_not_reported_proved
    result = check(fixture(body: 'balance + amount'))
    first = result[:obligations].find { |o| o[:id].end_with?('ensures:1') }
    assert_equal 'REFUTED', first[:status]
    assert_equal({ 'balance' => 1, 'amount' => 1, 'result' => 2 }, first[:counterexample])
  end

  def test_unsupported_calls_do_not_become_proof
    result = check(fixture(body: 'balance.send(:-, amount)'))
    assert_equal 'UNKNOWN', result[:status]
  end

  def test_unchecked_nested_blocks_remain_unknown_in_core
    result = check(fixture(body: "unchecked do\n  while false do\n    2\n  end\n  [1].each do |value|\n    value\n  end\n  1\nend"))
    assert_equal 'UNKNOWN', result[:status]
    refute result[:obligations].any? { |obligation| obligation[:status] == 'PROVED' }
  end

  def test_comment_annotation_normalizes_to_same_frontend_method
    rb = <<~RUBY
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
    inline = RubyVow::Frontend::Source.new('sample.rb', rb).parse
    extension = RubyVow::Frontend::Source.new('sample.rbv', fixture).parse
    assert_equal normalized(extension.methods.first), normalized(inline.methods.first)
  end

  def test_sidecar_normalizes_to_same_frontend_method
    source = <<~RUBY
      class AccountMath
        def self.withdraw(balance:, amount:)
          balance - amount
        end
      end
    RUBY
    contract = <<~RBVS
      spec AccountMath.withdraw
        verified (balance: Integer, amount: Integer) -> Integer
        pure
        requires balance >= 0 && amount > 0 && amount <= balance
        ensures result == balance - amount
        ensures result >= 0
      end
    RBVS
    Dir.mktmpdir('rubyvow-sidecar') do |dir|
      rb = File.join(dir, 'withdraw.rb')
      rbvs = File.join(dir, 'withdraw.rbvs')
      File.write(rb, source)
      File.write(rbvs, contract)
      sidecar = RubyVow::Frontend::Source.new(rbvs, contract, source_path: rb).parse
      inline = RubyVow::Frontend::Source.new('sample.rbv', fixture).parse
      assert_equal normalized(inline.methods.first), normalized(sidecar.methods.first)
    end
  end

  def test_owned_parameter_metadata_survives_frontend_normalization
    source = <<~RUBY
      # rubyvow: 1.2
      class OwnershipFixture
        verified def self.consume(value: owned Array[Integer]) -> Integer
          ensures result == 0
          0
        end
      end
    RUBY
    parsed = RubyVow::Frontend::Source.new('owned.rbv', source).parse

    assert_empty parsed.errors
    assert_equal [{ name: 'value', type: 'Array[Integer]', ownership: 'owned' }], parsed.methods.first.fetch(:params)
  end

  def normalized(method)
    method.slice(:target, :mode, :params, :body).merge(clauses: method[:clauses].map { |c| c.slice(:kind, :text) })
  end

  def test_z3_and_lean_success_is_explicitly_smt_valid
    skip 'set RUBYVOW_Z3 to a real Z3 executable' unless ENV['RUBYVOW_Z3'] && File.file?(ENV['RUBYVOW_Z3'])
    result = check(fixture)
    assert_equal 'SMT_VALID', result[:status]
    assert result[:obligations].all? { |o| o[:status] == 'SMT_VALID' && o[:backend] == 'smt' }
    refute result[:independent_checker]
  end
end
