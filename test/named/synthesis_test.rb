# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/offline_synthesis"
require_relative "suite_support"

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
end
