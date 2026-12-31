# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/trace_properties"

class T45TracePropertiesTest < Minitest::Test
  A = RubyVow::Analysis::TraceProperties

  def test_safety_distinguishes_explored_states_from_an_incomplete_bound
    safe = A.analyze("property" => "safety", "states" => ["Pending", "Paid"],
                     "forbidden_states" => ["Cancelled"], "depth_complete" => true)
    assert_equal "BOUNDED", safe.fetch("status")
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

    cutoff_at_last_predeadline_event = A.analyze(
      "property" => "progress", "max_steps" => 2, "depth_complete" => true,
      "events" => [{ "kind" => "request", "id" => "a" }, { "kind" => "tick" }]
    )
    assert_equal "UNKNOWN", cutoff_at_last_predeadline_event.fetch("status")
    assert_equal "cutoff_before_deadline", cutoff_at_last_predeadline_event.dig("cutoff", "checks", 0, "result")

    elapsed = A.analyze("property" => "progress", "max_steps" => 2,
                        "events" => [{ "kind" => "request", "id" => "a" }, { "kind" => "tick" }, { "kind" => "tick" }])
    assert_equal "REFUTED", elapsed.fetch("status")
    assert_equal "deadline_elapsed_without_response", elapsed.dig("cutoff", "checks", 0, "result")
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
    analyzed = A.analyze("property" => "linearizability", "history" => linear)
    assert_equal "TESTED", analyzed.fetch("status")
    assert_equal "real_time_precedence", analyzed.dig("pruning", "rule")
    assert_equal 2, analyzed.dig("pruning", "candidate_orders")
    assert_equal 2, analyzed.dig("pruning", "eligible_orders")
    assert_equal 0, analyzed.dig("pruning", "pruned_orders")
    assert_equal "REPLAYED", A.replay({ "property" => "linearizability", "history" => linear }, analyzed).fetch("status")
    altered_pruning = Marshal.load(Marshal.dump(analyzed))
    altered_pruning["pruning"]["pruned_orders"] = 1
    assert_equal "REJECTED", A.replay({ "property" => "linearizability", "history" => linear }, altered_pruning).fetch("status")
    lost_update = linear.map { |call| call.merge("result" => 1) }
    assert_equal "REFUTED", A.analyze("property" => "linearizability", "history" => lost_update).fetch("status")
    incomplete = A.analyze("property" => "linearizability", "history" => [linear.first.merge("complete" => nil)])
    assert_equal "UNKNOWN", incomplete.fetch("status")
    truncated = A.analyze("property" => "linearizability", "history" => lost_update, "max_orders" => 1)
    assert_equal "UNKNOWN", truncated.fetch("status")
  end

  def test_replay_rejects_mutated_input_and_appended_trailing_event
    original = { "property" => "progress", "max_steps" => 2,
                 "events" => [{ "kind" => "request", "id" => "a" }, { "kind" => "response", "id" => "a" }] }
    report = A.analyze(original)
    assert_equal "REPLAYED", A.replay(original, report).fetch("status")

    mutated = Marshal.load(Marshal.dump(original))
    mutated["events"][1]["id"] = "other"
    assert_equal "REJECTED", A.replay(mutated, report).fetch("status")

    trailing = Marshal.load(Marshal.dump(original))
    trailing["events"] << { "kind" => "unexpected_tail", "id" => "a" }
    assert_equal "REJECTED", A.replay(trailing, report).fetch("status")
  end

  def test_linearization_prunes_only_orders_that_violate_derived_real_time_precedence
    history = [
      { "op" => "increment", "invoke" => 0, "complete" => 1, "result" => 1 },
      { "op" => "increment", "invoke" => 2, "complete" => 3, "result" => 2 }
    ]
    input = { "property" => "linearizability", "history" => history }
    report = A.analyze(input)
    assert_equal "TESTED", report.fetch("status")
    assert_equal [[0, 1]], report.dig("pruning", "precedence_pairs")
    assert_equal 2, report.dig("pruning", "candidate_orders")
    assert_equal 1, report.dig("pruning", "eligible_orders")
    assert_equal 1, report.dig("pruning", "pruned_orders")
    assert_equal [0, 1], report.fetch("linearization")
    assert_equal "REPLAYED", A.replay(input, report).fetch("status")
  end
end
