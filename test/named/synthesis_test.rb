# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/offline_synthesis"
require_relative "suite_support"
require_relative "t36_provenance_bound_synthesis_test"

class NamedSynthesisTest < Minitest::Test
  include NamedSuiteSupport

  def test_source_synthesis_and_exception_contract_controls
    run_conformance("T36_test.rb")
  end

  def test_contradictory_examples_do_not_produce_an_approved_candidate
    report = RubyVow::Analysis::OfflineSynthesis.new.synthesize(examples: [
      { input: { "x" => 1 }, expected: true }, { input: { "x" => 1 }, expected: false }
    ])
    assert_equal "CONTRADICTORY_SPEC", report.fetch(:status)
    refute report.fetch(:approved)
  end

  def test_boolean_repair_replays_complete_domain_and_stays_unapproved
    examples = [false, true].repeated_permutation(3).map do |same_tenant, admin, owner|
      { input: { "same_tenant" => same_tenant, "admin" => admin, "owner" => owner },
        expected: same_tenant && (admin || owner) }
    end
    source = <<~RUBY
      class DocumentPolicy
        def self.allowed?(same_tenant:, admin:, owner:)
          admin || (same_tenant && owner)
        end
      end
    RUBY
    old_expression = "admin || (same_tenant && owner)"
    repair = RubyVow::Analysis::OfflineSynthesis.new.propose_boolean_repair(
      source: source, old_expression: old_expression, examples: examples
    )
    assert_equal "PROPOSED_REPAIR", repair.fetch(:status)
    refute_equal "same_tenant && (admin || owner)", repair.fetch(:candidate_expression)
    assert_equal 8, repair.fetch(:replayed_rows)
    refute repair.fetch(:approved)
    assert_equal "NOT_PROVED", repair.fetch(:proof_status)
    assert_includes repair.fetch(:reason_codes), "NO_APPROVAL"
    assert_equal source.sub(old_expression, repair.fetch(:candidate_expression)), repair.fetch(:repaired_source)

    incomplete = RubyVow::Analysis::OfflineSynthesis.new.propose_boolean_repair(
      source: source, old_expression: old_expression, examples: examples.drop(1)
    )
    assert_equal "UNKNOWN", incomplete.fetch(:status)
    assert_includes incomplete.fetch(:reason_codes), "REPAIR_DOMAIN_INCOMPLETE"
  end
end
