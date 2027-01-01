# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/consumers"
require_relative "suite_support"
require_relative "../soundness/differential_pbt_test"

class NamedSoundnessTest < Minitest::Test
  include NamedSuiteSupport

  def test_fixed_mutation_corpus_and_controlled_rejections
    run_conformance("../soundness/mutation_corpus_test.rb")
  end

  def test_conditional_and_stale_views_cannot_become_green
    %w[CONDITIONAL STALE UNKNOWN].each do |status|
      diagnostic = RubyVow::Consumers.diagnostic(status)
      assert_equal "warning", diagnostic.fetch("severity")
      refute_equal 0, diagnostic.fetch("exit_code")
    end
  end
end
