# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../lib/rubyvow/analysis/contract_synthesis'

class ContractSynthesisTest < Minitest::Test
  def synthesize(body, target: 'Fixture.solve', **options)
    RubyVow::Analysis::ContractSynthesis.new.synthesize(source: body, target: target, **options)
  end

  def source(params:, type: 'Integer', contracts:, body: 'implement')
    <<~RBV
      # rubyvow: 1
      class Fixture
        verified def self.solve(#{params}) -> #{type}
          #{contracts.join("\n          ")}
          #{body}
        end
      end
    RBV
  end

  def test_synthesizes_bool_policy_using_canonical_commutative_pair
    input = source(params: 'admin: Bool, active: Bool', type: 'Bool', contracts: ['ensures result == (admin && active)'])
    result = synthesize(input)

    assert_equal 'UNIQUE_CANDIDATE', result.fetch('status')
    assert_equal ['(admin && active)'], result.fetch('candidates')
    assert_equal true, result.fetch('evidence').fetch('universal_postconditions')
    assert_equal false, result.fetch('approved')
    assert_equal 'NOT_PROVED', result.fetch('proof_status')
  end

  def test_synthesizes_integer_conditional
    input = source(params: 'x: Integer', contracts: ['ensures result == (x == 0 ? 1 : 2)'])
    result = synthesize(input)

    assert_equal 'UNIQUE_CANDIDATE', result.fetch('status')
    assert_includes result.fetch('candidates'), '((x == 0) ? 1 : 2)'
  end

  def test_reports_no_candidate_for_expression_outside_finite_grammar
    input = source(params: 'x: Integer', contracts: ['ensures result == x * x'])
    result = synthesize(input)

    assert_equal 'NO_CANDIDATE', result.fetch('status')
    refute result.fetch('evidence').key?('universal_postconditions')
  end

  def test_detects_globally_contradictory_postconditions
    input = source(params: 'x: Integer', contracts: ['ensures result == 1', 'ensures result == 2'])
    result = synthesize(input)

    assert_equal 'CONTRADICTORY_SPEC', result.fetch('status')
  end

  def test_detects_postconditions_impossible_for_only_some_admitted_inputs
    input = source(params: 'x: Integer', contracts: ['requires x >= 0', 'ensures result >= 0', 'ensures result < x'])
    result = synthesize(input)

    assert_equal 'CONTRADICTORY_SPEC', result.fetch('status')
    assert_match(/some admitted input/, result.fetch('reasons').join)
  end

  def test_reports_ambiguity_and_keeps_two_witnesses_even_at_budget_edge
    input = source(params: 'x: Integer', contracts: ['ensures result == 0 || result == 1'])
    result = synthesize(input, max_candidates: 5)

    assert_equal 'AMBIGUOUS', result.fetch('status')
    assert_equal %w[0 1], result.fetch('candidates')
    assert_equal true, result.fetch('evidence').fetch('ambiguous_witnesses_found')
  end

  def test_reports_search_limit_when_budget_ends_before_a_candidate
    input = source(params: 'x: Integer', contracts: ['ensures result == x + 1'])
    result = synthesize(input, max_candidates: 1)

    assert_equal 'SEARCH_LIMIT', result.fetch('status')
    refute result.fetch('evidence').key?('universal_postconditions')
  end

  def test_solver_unavailability_is_unknown_without_universal_claim
    input = source(params: 'x: Integer', contracts: ['ensures result == x'])
    previous = ENV['RUBYVOW_Z3']
    ENV['RUBYVOW_Z3'] = 'missing-rubyvow-z3-executable'
    result = synthesize(input)

    assert_equal 'UNKNOWN', result.fetch('status')
    refute result.fetch('evidence').key?('universal_postconditions')
  ensure
    previous ? ENV['RUBYVOW_Z3'] = previous : ENV.delete('RUBYVOW_Z3')
  end

  def test_rejects_duplicate_targets_and_unsupported_exit_clauses
    duplicate = <<~RBV
      # rubyvow: 1
      class Fixture
        verified def self.solve(x: Integer) -> Integer
          ensures result == x
          implement
        end
        verified def self.solve(x: Integer) -> Integer
          ensures result == x
          implement
        end
      end
    RBV
    assert_equal 'UNKNOWN', synthesize(duplicate).fetch('status')

    exit_contract = source(params: 'x: Integer', contracts: ['fails none', 'ensures result == x'])
    assert_equal 'UNKNOWN', synthesize(exit_contract).fetch('status')
  end
end
