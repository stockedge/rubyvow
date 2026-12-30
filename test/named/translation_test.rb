# frozen_string_literal: true

require "minitest/autorun"
require_relative "suite_support"

class NamedTranslationRegressionTest < Minitest::Test
  include NamedSuiteSupport

  def test_current_source_correspondence_regressions_replay_without_skips
    run_conformance("T35_test.rb")
  end
end
