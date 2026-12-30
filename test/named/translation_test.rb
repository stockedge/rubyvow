# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/core"
require_relative "suite_support"

class NamedTranslationRegressionTest < Minitest::Test
  include NamedSuiteSupport

  def test_current_source_correspondence_regressions_replay_without_skips
    run_conformance("T35_test.rb")
  end

  def test_ternary_source_translation_and_body_only_mutation_have_a_witness
    source = <<~RUBY
      class NamedTranslation
        def self.absolute(x)
          x >= 0 ? x : -x
        end
      end
    RUBY
    checker = RubyVow::Verification::KCorrespondence.new
    translated = checker.check(source, target: "NamedTranslation.absolute")
    assert_equal "CONDITIONAL", translated[:status], translated.inspect
    mutant = checker.check(source, target: "NamedTranslation.absolute", ir_override: "x")
    assert_equal "REFUTED", mutant[:status], mutant.inspect
    assert_equal(-3, mutant.dig(:obligations, 0, :counterexample, "x"))
    assert_equal 3, mutant.dig(:obligations, 0, :counterexample, "source_result")
    assert_equal(-3, mutant.dig(:obligations, 0, :counterexample, "ir_result"))
  end
end
