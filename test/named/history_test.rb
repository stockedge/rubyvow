# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/trace_properties"
require_relative "suite_support"

class NamedHistoryTest < Minitest::Test
  include NamedSuiteSupport

  def test_safety_deadline_conformance_and_linearizability_histories
    run_conformance("T45_test.rb")
  end

  def test_lost_update_return_history_is_not_linearizable
    history = [
      { "op" => "increment", "invoke" => 0, "complete" => 3, "result" => 1 },
      { "op" => "increment", "invoke" => 1, "complete" => 2, "result" => 1 }
    ]
    report = RubyVow::Analysis::TraceProperties.analyze("property" => "linearizability", "history" => history)
    assert_equal "REFUTED", report.fetch("status")
    assert_equal "LINEAR_COUNTEREXAMPLE", report.fetch("errors").first.fetch("code")
  end
end
