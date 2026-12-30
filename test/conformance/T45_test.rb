# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/trace_properties"

class T45TracePropertiesTest < Minitest::Test
  A = RubyVow::Analysis::TraceProperties

  def test_safety_distinguishes_explored_states_from_an_incomplete_bound
    safe = A.analyze("property" => "safety", "states" => ["Pending", "Paid"],
                     "forbidden_states" => ["Cancelled"], "depth_complete" => true)
    assert_equal "TESTED", safe.fetch("status")
    bad = A.analyze("property" => "safety", "states" => ["Pending", "Cancelled"],
                    "forbidden_states" => ["Cancelled"], "depth_complete" => true)
    assert_equal "REFUTED", bad.fetch("status")
    assert_equal 1, bad.fetch("errors").first.fetch("state_index")
    bounded = A.analyze("property" => "safety", "states" => ["Pending"],
                        "forbidden_states" => [], "depth_complete" => false)
    assert_equal "UNKNOWN", bounded.fetch("status")
  end

  def test_progress_checks_deadline_boundary_and_keeps_truncated_trace_unknown
    valid = A.analyze("property" => "progress", "max_steps" => 2, "depth_complete" => true,
                      "events" => [{ "kind" => "request", "id" => "a" }, { "kind" => "tick" },
                                   { "kind" => "response", "id" => "a" }])
    assert_equal "TESTED", valid.fetch("status")
    overdue = A.analyze("property" => "progress", "max_steps" => 1, "depth_complete" => true,
                        "events" => [{ "kind" => "request", "id" => "a" }, { "kind" => "tick" },
                                     { "kind" => "response", "id" => "a" }])
    assert_equal "REFUTED", overdue.fetch("status")
    partial = A.analyze("property" => "progress", "max_steps" => 3, "depth_complete" => false,
                        "events" => [{ "kind" => "request", "id" => "a" }])
    assert_equal "UNKNOWN", partial.fetch("status")
  end

  def test_conformance_checks_both_missing_and_extra_observed_events
    model = [{ "state" => "Pending", "op" => "pay", "result" => "Paid" }]
    assert_equal "TESTED", A.analyze("property" => "conformance", "model_trace" => model,
                                     "observed_trace" => model.dup).fetch("status")
    missing = A.analyze("property" => "conformance", "model_trace" => model, "observed_trace" => [])
    assert_equal "REFUTED", missing.fetch("status")
    extra = A.analyze("property" => "conformance", "model_trace" => model,
                      "observed_trace" => model + [{ "state" => "Paid", "op" => "ship" }])
    assert_equal "REFUTED", extra.fetch("status")
  end

  def test_linearizability_keeps_incomplete_and_truncated_histories_unknown
    linear = [{ "op" => "increment", "invoke" => 0, "complete" => 3, "result" => 1 },
              { "op" => "increment", "invoke" => 1, "complete" => 2, "result" => 2 }]
    assert_equal "TESTED", A.analyze("property" => "linearizability", "history" => linear).fetch("status")
    lost_update = linear.map { |call| call.merge("result" => 1) }
    assert_equal "REFUTED", A.analyze("property" => "linearizability", "history" => lost_update).fetch("status")
    incomplete = A.analyze("property" => "linearizability", "history" => [linear.first.merge("complete" => nil)])
    assert_equal "UNKNOWN", incomplete.fetch("status")
    truncated = A.analyze("property" => "linearizability", "history" => lost_update, "max_orders" => 1)
    assert_equal "UNKNOWN", truncated.fetch("status")
  end
end
