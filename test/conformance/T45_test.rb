# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/analysis/trace_properties"
require "rubyvow/runtime/scheduler_replay"
require "tmpdir"
require "json"
require_relative "../support/installed_rubyvow"

class T45TracePropertiesTest < Minitest::Test
  include InstalledRubyVow
  A = RubyVow::Analysis::TraceProperties

  def test_safety_distinguishes_explored_states_from_an_incomplete_bound
    safe = A.analyze("property" => "safety", "states" => ["Pending", "Paid"],
                     "forbidden_states" => ["Cancelled"], "depth_complete" => true)
    assert_equal "BOUNDED", safe.fetch("status")
    bad = A.analyze("property" => "safety", "states" => ["Pending", "Cancelled"],
                    "forbidden_states" => ["Cancelled"], "depth_complete" => true)
    assert_equal "REFUTED", bad.fetch("status")
    assert_equal 1, bad.fetch("errors").first.fetch("state_index")
    assert_equal 2, bad.fetch("explored_states")
    bounded = A.analyze("property" => "safety", "states" => ["Pending"],
                        "forbidden_states" => [], "depth_complete" => false)
    assert_equal "UNKNOWN", bounded.fetch("status")
    empty = A.analyze("property" => "safety", "states" => [], "forbidden_states" => [], "depth_complete" => true)
    assert_equal "UNKNOWN", empty.fetch("status")
    assert_equal "SAFETY_ZERO_TARGET", empty.fetch("errors").first.fetch("code")
    empty = A.analyze("property" => "safety", "states" => [], "forbidden_states" => [], "depth_complete" => true)
    assert_equal "UNKNOWN", empty.fetch("status")
    assert_equal "SAFETY_ZERO_TARGET", empty.fetch("errors").first.fetch("code")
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
    assert_equal "UNKNOWN", A.analyze("property" => "progress", "max_steps" => 2, "events" => []).fetch("status")
    missing_ids = A.analyze("property" => "progress", "max_steps" => 1,
      "events" => [{ "kind" => "request" }, { "kind" => "response" }])
    assert_equal "UNKNOWN", missing_ids.fetch("status")
    assert_equal "PROGRESS_ID_MISSING", missing_ids.fetch("errors").first.fetch("code")
    duplicate_response = A.analyze("property" => "progress", "max_steps" => 1,
      "events" => [{ "kind" => "request", "id" => "a" }, { "kind" => "request", "id" => "a" },
                   { "kind" => "response", "id" => "a" }])
    assert_equal "REFUTED", duplicate_response.fetch("status")
    mixed_cutoff = A.analyze("property" => "progress", "max_steps" => 1,
      "events" => [{ "kind" => "request", "id" => "early" }, { "kind" => "tick" },
                   { "kind" => "request", "id" => "expired" }, { "kind" => "tick" }])
    assert_equal "REFUTED", mixed_cutoff.fetch("status")
    empty = A.analyze("property" => "progress", "max_steps" => 2, "events" => [])
    assert_equal "UNKNOWN", empty.fetch("status")
    assert_equal "PROGRESS_ZERO_TARGET", empty.fetch("errors").first.fetch("code")
    missing_ids = A.analyze("property" => "progress", "max_steps" => 1,
                            "events" => [{ "kind" => "request" }, { "kind" => "response" }])
    assert_equal "UNKNOWN", missing_ids.fetch("status")
    assert_equal "PROGRESS_ID_MISSING", missing_ids.fetch("errors").first.fetch("code")
    duplicate_response = A.analyze("property" => "progress", "max_steps" => 1,
      "events" => [{ "kind" => "request", "id" => "a" }, { "kind" => "request", "id" => "a" },
                   { "kind" => "response", "id" => "a" }])
    assert_equal "REFUTED", duplicate_response.fetch("status")
    mixed_cutoff = A.analyze("property" => "progress", "max_steps" => 1,
      "events" => [{ "kind" => "request", "id" => "early" }, { "kind" => "tick" },
                   { "kind" => "request", "id" => "expired" }, { "kind" => "tick" }])
    assert_equal "REFUTED", mixed_cutoff.fetch("status")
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
    empty = A.analyze("property" => "conformance", "model_trace" => [], "observed_trace" => [])
    assert_equal "UNKNOWN", empty.fetch("status")
    assert_equal "CONFORMANCE_ZERO_TARGET", empty.fetch("errors").first.fetch("code")
    malformed = A.analyze("property" => "conformance", "model_trace" => [nil], "observed_trace" => [nil])
    assert_equal "UNKNOWN", malformed.fetch("status")
    assert_equal "CONFORMANCE_EVENT_SHAPE", malformed.fetch("errors").first.fetch("code")
    empty_event = A.analyze("property" => "conformance", "model_trace" => [{}], "observed_trace" => [{}])
    assert_equal "UNKNOWN", empty_event.fetch("status")
    assert_equal "CONFORMANCE_EVENT_SHAPE", empty_event.fetch("errors").first.fetch("code")
  end

  def test_conformance_records_real_and_virtual_scheduler_provenance_separately
    real_bytes = "real-fixture"
    real = RubyVow::Runtime::SchedulerReplay.capture(program_bytes: real_bytes, limit: 1) { |_scope| :ok }
    assert_equal "TESTED", real.fetch("status")
    real_input = { "property" => "conformance", "model_trace" => real.fetch("events"),
                   "observed_trace" => real.fetch("events"), "observed_receipt" => real,
                   "observed_program_bytes" => real_bytes }
    real_report = A.analyze(real_input)
    assert_equal "TESTED", real_report.fetch("status")
    assert_equal "claimed_real_scheduler:CRuby_threads", real_report.dig("provenance", "observed")
    assert_equal "program_digest_bound_unverified_receipt", real_report.fetch("provenance_basis")
    assert_equal "UNKNOWN", A.analyze(real_input.merge("observed_program_bytes" => "changed-program")).fetch("status")

    virtual_bytes = "virtual-fixture"
    virtual_schedule = [{ "time" => 0, "kind" => "tick", "payload" => { "n" => 1 } }]
    virtual_scheduler = RubyVow::Runtime::VirtualScheduler.new(
      program_digest: Digest::SHA256.hexdigest(virtual_bytes), seed: 4
    )
    virtual_schedule.each do |event|
      virtual_scheduler.schedule(time: event.fetch("time"), kind: event.fetch("kind"), payload: event.fetch("payload"))
    end
    virtual_scheduler.run
    virtual = virtual_scheduler.snapshot
    virtual_input = { "property" => "conformance", "model_trace" => virtual.fetch("trace"),
                      "observed_trace" => virtual.fetch("trace"), "observed_receipt" => virtual,
                      "observed_program_bytes" => virtual_bytes,
                      "observed_virtual_schedule" => virtual_schedule,
                      "observed_virtual_choices" => [], "observed_virtual_max_events" => 100 }
    virtual_report = A.analyze(virtual_input)
    assert_equal "TESTED", virtual_report.fetch("status")
    assert_equal "virtual_scheduler", virtual_report.dig("provenance", "observed")
    assert_equal "independently_replayed_virtual_schedule", virtual_report.fetch("provenance_basis")
    refute_equal real_report.dig("provenance", "observed"), virtual_report.dig("provenance", "observed")

    tie_schedule = [{ "time" => 1, "kind" => "left" }, { "time" => 1, "kind" => "right" }]
    tie_scheduler = RubyVow::Runtime::VirtualScheduler.new(
      program_digest: Digest::SHA256.hexdigest(virtual_bytes), seed: 8, choices: [1]
    )
    tie_schedule.each { |event| tie_scheduler.schedule(time: event.fetch("time"), kind: event.fetch("kind")) }
    tie_scheduler.run
    tie_receipt = tie_scheduler.snapshot
    tie_input = { "property" => "conformance", "model_trace" => tie_receipt.fetch("trace"),
                  "observed_trace" => tie_receipt.fetch("trace"), "observed_receipt" => tie_receipt,
                  "observed_program_bytes" => virtual_bytes, "observed_virtual_schedule" => tie_schedule,
                  "observed_virtual_choices" => [1], "observed_virtual_max_events" => 100 }
    assert_equal "TESTED", A.analyze(tie_input).fetch("status")
    altered_tie = tie_receipt.merge("trace" => tie_receipt.fetch("trace").reverse)
    altered_input = tie_input.merge("model_trace" => altered_tie.fetch("trace"),
                                   "observed_trace" => altered_tie.fetch("trace"),
                                   "observed_receipt" => altered_tie)
    assert_equal "UNKNOWN", A.analyze(altered_input).fetch("status")

    missing_policy = A.analyze(virtual_input.reject { |key, _value| key == "observed_virtual_choices" })
    assert_equal "TESTED", missing_policy.fetch("status")
    assert_equal "claimed_virtual_scheduler", missing_policy.dig("provenance", "observed")
    assert_equal "receipt_self_consistency_only", missing_policy.fetch("provenance_basis")
    missing_receipt_field = virtual.merge("choices" => nil)
    assert_equal "UNKNOWN", A.analyze(virtual_input.merge("observed_receipt" => missing_receipt_field)).fetch("status")

    forged_kind = real.merge("kind" => "rubyvow_virtual_schedule")
    assert_equal "UNKNOWN", A.analyze(real_input.merge("observed_receipt" => forged_kind)).fetch("status")

    altered_tail = real.merge("events" => real.fetch("events") + [{ "sequence" => real.fetch("events").length,
                                                                       "kind" => "unreported_tail" }])
    mismatch = A.analyze(real_input.merge("observed_receipt" => altered_tail))
    assert_equal "REFUTED", mismatch.fetch("status")
    assert_equal "CONFORMANCE_RECEIPT_MISMATCH", mismatch.fetch("errors").first.fetch("code")
  end

  def test_linearizability_keeps_incomplete_and_truncated_histories_unknown
    linear = [{ "op" => "increment", "invoke" => 0, "complete" => 3, "result" => 1 },
              { "op" => "increment", "invoke" => 1, "complete" => 2, "result" => 2 }]
    analyzed = A.analyze("property" => "linearizability", "history" => linear)
    assert_equal "TESTED", analyzed.fetch("status")
    assert_equal false, analyzed.dig("cutoff", "search_exhausted")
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
    impossible_interval = A.analyze(
      "property" => "linearizability",
      "history" => [{ "op" => "increment", "invoke" => 3, "complete" => 2, "result" => 1 }]
    )
    assert_equal "UNKNOWN", impossible_interval.fetch("status")
    assert_equal "LINEAR_INVALID_INTERVAL", impossible_interval.fetch("errors").first.fetch("code")
    assert_equal "LINEAR_RESULT_MISSING", A.analyze("property" => "linearizability", "history" => [
      { "op" => "read", "invoke" => 0, "complete" => 1 }
    ]).fetch("errors").first.fetch("code")
    assert_equal "LINEAR_OPERATION_UNSUPPORTED", A.analyze("property" => "linearizability", "history" => [
      { "op" => "write", "invoke" => 0, "complete" => 1, "result" => 1 }
    ]).fetch("errors").first.fetch("code")
    empty = A.analyze("property" => "linearizability", "history" => [])
    assert_equal "UNKNOWN", empty.fetch("status")
    assert_equal "LINEAR_ZERO_TARGET", empty.fetch("errors").first.fetch("code")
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
    assert_equal true, report.dig("cutoff", "search_exhausted")
    assert_equal "REPLAYED", A.replay(input, report).fetch("status")
  end

  def test_linearizability_counterexample_shrink_preserves_domain_causality_and_violation
    input = { "property" => "linearizability", "initial" => 0, "history" => [
      { "op" => "increment", "invoke" => 0, "complete" => 3, "result" => 1 },
      { "op" => "increment", "invoke" => 1, "complete" => 2, "result" => 1 },
      { "op" => "read", "invoke" => 4, "complete" => 5, "result" => 1 }
    ] }
    original = A.analyze(input)
    assert_equal "REFUTED", original.fetch("status")
    shrunk = A.shrink_counterexample(input, original_report: original)
    assert_equal "REPLAYED", shrunk.fetch("status"), shrunk.inspect
    assert_equal "linearizability", shrunk.fetch("property")
    assert_equal "LINEAR_COUNTEREXAMPLE", shrunk.fetch("violation_code")
    assert_equal 3, shrunk.fetch("original_call_count")
    assert_equal 2, shrunk.fetch("shrunk_call_count")
    assert_equal true, shrunk.fetch("causal_intervals_preserved")
    assert_equal true, shrunk.fetch("same_violation_reproduced")
    assert_equal "REFUTED", shrunk.dig("replay", "reproduced_status")

    invalid = A.shrink_counterexample(input, original_report: A.analyze(input.merge("history" => [])))
    assert_equal "REJECTED", invalid.fetch("status")
  end

  def test_installed_cli_routes_four_properties_and_replays_only_matching_refutations
    with_installed_rubyvow do |invoke, _gem_root|
      Dir.mktmpdir("rubyvow-t45-property") do |directory|
        fixtures = {
          "safety" => { "states" => ["bad"], "forbidden_states" => ["bad"], "depth_complete" => true },
          "progress" => { "events" => [{ "kind" => "request", "id" => "x" }, { "kind" => "response", "id" => "x" }], "max_steps" => 1 },
          "conformance" => { "model_trace" => [{ "op" => "tick" }], "observed_trace" => [{ "op" => "tick" }] },
          "linearizability" => { "history" => [{ "op" => "read", "invoke" => 0, "complete" => 1, "result" => 0 }] }
        }
        fixtures.each do |property, body|
          path = write_json(directory, "#{property}.json", body)
          output, error, process = invoke.call("model-check", path, "--property", property, "--format", "json")
          expected = property == "safety" ? 1 : 0
          assert_equal expected, process.exitstatus, "#{property}: #{error} #{output}"
          assert_equal(property == "safety" ? "REFUTED" : "TESTED", JSON.parse(output).fetch("status"))
        end
        { "safety" => { "states" => [] }, "progress" => { "events" => [] },
          "conformance" => { "model_trace" => [] }, "linearizability" => {} }.each do |property, body|
          malformed = write_json(directory, "missing-#{property}.json", body)
          _out, _error, malformed_status = invoke.call("model-check", malformed, "--property", property, "--format", "json")
          assert_equal 2, malformed_status.exitstatus, property
        end

        unsafe = fixtures.fetch("safety")
        input_path = write_json(directory, "unsafe.json", unsafe)
        _stdout, _stderr, _status = invoke.call("model-check", input_path, "--property", "safety", "--format", "json")
        report = JSON.parse(_stdout)
        replay_path = write_json(directory, "replay.json", { "input" => unsafe, "report" => report })
        replay_out, replay_error, replay_status = invoke.call("counterexample", replay_path, "--property", "safety", "--format", "json")
        assert_equal 1, replay_status.exitstatus, replay_error
        assert_equal "REPLAYED", JSON.parse(replay_out).fetch("status")
        assert_equal "REFUTED", JSON.parse(replay_out).fetch("reproduced_status")

        altered = write_json(directory, "altered.json", { "input" => unsafe.merge("states" => ["safe"]), "report" => report })
        _altered_out, _altered_error, altered_status = invoke.call("counterexample", altered, "--property", "safety", "--format", "json")
        assert_equal 2, altered_status.exitstatus
        _unsupported_out, _unsupported_error, unsupported_status = invoke.call("model-check", input_path, "--property", "bogus", "--format", "json")
        assert_equal 2, unsupported_status.exitstatus
        conflicting = write_json(directory, "conflicting.json", unsafe.merge("property" => "safety"))
        _wrong_out, _wrong_error, wrong_status = invoke.call("model-check", conflicting, "--property", "progress", "--format", "json")
        assert_equal 2, wrong_status.exitstatus
        missing_shape = write_json(directory, "missing-shape.json", unsafe)
        _missing_out, _missing_error, missing_status = invoke.call("model-check", missing_shape, "--property", "progress", "--format", "json")
        assert_equal 2, missing_status.exitstatus

        pbt_manifest = write_json(directory, "pbt.json", {
          "property" => "x >= 0", "generators" => { "x" => { "type" => "integer", "min" => -20, "max" => 20 } },
          "seed" => 1, "runs" => 100
        })
        pbt_out, pbt_error, pbt_status = invoke.call("pbt", pbt_manifest, "--format", "json")
        assert_equal 1, pbt_status.exitstatus, pbt_error
        pbt_report = JSON.parse(pbt_out)
        assert_operator pbt_report.fetch("shrink_steps"), :>, 0
        assert_operator pbt_report.dig("counterexample", "x"), :<, 0
        assert_operator pbt_report.dig("counterexample", "x").abs, :<, pbt_report.dig("original_input", "x").abs
        pbt_replay_path = write_json(directory, "pbt-replay.json", pbt_report)
        pbt_replay_out, pbt_replay_error, pbt_replay_status = invoke.call("counterexample", pbt_replay_path, "--format", "json")
        assert_equal 1, pbt_replay_status.exitstatus, pbt_replay_error
        assert_equal "REFUTED", JSON.parse(pbt_replay_out).fetch("status")

        history_input = { "history" => [
          { "op" => "increment", "invoke" => 0, "complete" => 3, "result" => 1 },
          { "op" => "increment", "invoke" => 1, "complete" => 2, "result" => 1 },
          { "op" => "read", "invoke" => 4, "complete" => 5, "result" => 1 }
        ] }
        history_path = write_json(directory, "history.json", history_input)
        history_out, history_error, history_status = invoke.call("model-check", history_path,
          "--property", "linearizability", "--format", "json")
        assert_equal 1, history_status.exitstatus, history_error
        history_report = JSON.parse(history_out)
        shrink_path = write_json(directory, "history-replay.json", { "input" => history_input, "report" => history_report })
        shrink_out, shrink_error, shrink_status = invoke.call("counterexample", shrink_path,
          "--property", "linearizability", "--format", "json")
        assert_equal 1, shrink_status.exitstatus, shrink_error
        shrink_report = JSON.parse(shrink_out)
        assert_equal "REFUTED", shrink_report.fetch("reproduced_status")
        assert_equal 2, shrink_report.dig("shrink", "shrunk_call_count")
        assert_equal true, shrink_report.dig("shrink", "same_violation_reproduced")
      end
    end
  end

  private

  def write_json(directory, name, value)
    path = File.join(directory, name)
    File.write(path, JSON.generate(value))
    path
  end
end
