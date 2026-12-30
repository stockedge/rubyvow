# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T05WithdrawMutationTest < Minitest::Test
  def test_addition_mutation_is_refuted_by_a_replayed_model
    original = File.read(File.expand_path('../withdraw.rbv', __dir__))
    mutated = original.sub(/(?m)^\s*balance - amount\s*$/, '    balance + amount')
    refute_equal original, mutated
    Dir.mktmpdir('rubyvow-t05') do |dir|
      path = File.join(dir, 'withdraw.rbv')
      File.write(path, mutated)
      report = RubyVow::Core.check(path)
      first = report[:obligations].find { |o| o[:id].end_with?(':ensures:1') }
      assert_equal 'REFUTED', report[:status]
      assert_equal 'REFUTED', first[:status]
      cex = first[:counterexample]
      refute_nil cex
      source_method = RubyVow::Frontend::Source.new(path, mutated).parse.methods.first
      body = RubyVow::IR::Expression.new(source_method[:body])
      assert_equal cex['result'], body.evaluate('balance' => cex['balance'], 'amount' => cex['amount'])
      assert_operator cex['balance'], :>=, 0
      assert_operator cex['amount'], :>, 0
      assert_operator cex['amount'], :<=, cex['balance']
      refute_equal cex['balance'] - cex['amount'], cex['result']
    end
  end
end
