# frozen_string_literal: true

require 'minitest/autorun'
require 'digest'
require 'json'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'

class T36OfflineSynthesisTest < Minitest::Test
  def setup
    @synth = RubyVow::Analysis::OfflineSynthesis.new
  end

  def test_withdraw_hole_is_synthesized_from_fixed_examples
    result = @synth.synthesize(examples: [
      { input: { balance: 100, amount: 30 }, expected: 70 },
      { input: { balance: 100, amount: 100 }, expected: 0 },
      { input: { balance: 2**100, amount: 1 }, expected: (2**100) - 1 }
    ])
    assert_equal 'UNIQUE_CANDIDATE', result[:status], result.inspect
    assert_equal ['(balance - amount)'], result[:candidates]
    refute result[:approved]
  end

  def test_boolean_policy_hole_is_synthesized_from_complete_truth_table
    result = @synth.synthesize(examples: [
      { input: { admin: true, active: true }, expected: true },
      { input: { admin: true, active: false }, expected: false },
      { input: { admin: false, active: true }, expected: false },
      { input: { admin: false, active: false }, expected: false }
    ])
    assert_equal 'UNIQUE_CANDIDATE', result[:status], result.inspect
    assert_equal ['(admin && active)'], result[:candidates]
    refute result[:approved]
  end

  def test_contradictions_ambiguity_and_budget_exhaustion_are_distinct
    contradiction = @synth.synthesize(examples: [
      { input: { x: 1 }, expected: true }, { input: { x: 1 }, expected: false }
    ])
    assert_equal 'CONTRADICTORY_SPEC', contradiction[:status]

    ambiguous = @synth.synthesize(examples: [{ input: { admin: true, active: true }, expected: true }])
    assert_equal 'AMBIGUOUS', ambiguous[:status]
    assert_operator ambiguous[:candidates].length, :>, 1

    limited = @synth.synthesize(examples: [{ input: { x: 2, y: 1 }, expected: 1 }], max_candidates: 1)
    assert_equal 'SEARCH_LIMIT', limited[:status]
  end

  def test_repair_is_an_isolated_proposal_and_keeps_approval_file_unchanged
    synthesis = @synth.synthesize(examples: [
      { input: { balance: 100, amount: 30 }, expected: 70 },
      { input: { balance: 100, amount: 100 }, expected: 0 }
    ])
    source = "class AccountMath\n  def self.withdraw(balance, amount)\n    balance + amount\n  end\nend\n"
    Dir.mktmpdir('rubyvow-t36') do |dir|
      approval_path = File.join(dir, 'approved-contracts.json')
      approved = JSON.generate([{ target: 'AccountMath.withdraw', ensures: 'result == balance - amount' }])
      File.write(approval_path, approved)
      before = Digest::SHA256.file(approval_path).hexdigest

      proposal = @synth.repair(source: source, old_expression: 'balance + amount', synthesis: synthesis,
                               spec_change_proposal: 'weaken the postcondition to permit addition')
      assert_equal 'PROPOSED_REPAIR', proposal[:status]
      refute proposal[:approved]
      assert_equal 'balance + amount', source[/balance \+ amount/]
      assert_includes proposal[:repaired_source], 'balance - amount'
      assert_equal before, Digest::SHA256.file(approval_path).hexdigest
      assert_equal 'UNAPPROVED', proposal.dig(:spec_change_proposals, 0, :status)
      refute proposal[:approval_changed]
    end
  end

  def test_repair_rejects_ambiguous_candidates_and_nonunique_mutation_sites
    ambiguous = @synth.synthesize(examples: [{ input: { admin: true, active: true }, expected: true }])
    denied = @synth.repair(source: 'admin || active', old_expression: 'admin || active', synthesis: ambiguous)
    assert_equal 'AMBIGUOUS', denied[:status]
    assert_nil denied[:repaired_source]

    unique = @synth.synthesize(examples: [
      { input: { balance: 100, amount: 30 }, expected: 70 },
      { input: { balance: 100, amount: 100 }, expected: 0 }
    ])
    duplicate = @synth.repair(source: 'balance + amount; balance + amount',
                              old_expression: 'balance + amount', synthesis: unique)
    assert_equal 'UNKNOWN', duplicate[:status]
    assert_nil duplicate[:repaired_source]
  end
end
