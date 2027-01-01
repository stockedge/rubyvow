# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/concurrency_model"

class ConcurrencyModelTest < Minitest::Test
  Model = RubyVow::Runtime::ConcurrencyModel

  def test_enumerates_increment_interleavings_replays_lost_update_and_refuses_truncation
    streams = { "A" => %w[read write], "B" => %w[read write] }
    complete = Model.interleavings(streams, limit: 6)
    assert_equal "COMPLETE", complete.fetch("status")
    assert_equal 6, complete.fetch("explored")
    outcomes = complete.fetch("schedules").map { |schedule| Model.replay_increment(schedule) }
    assert outcomes.any? { |result| result.fetch("lost_update") && result.fetch("value") == 1 }
    assert outcomes.any? { |result| !result.fetch("lost_update") && result.fetch("value") == 2 }

    witness = complete.fetch("schedules").find do |schedule|
      Model.replay_increment(schedule).fetch("lost_update")
    end
    replay = Model.compare_replay(expected: witness, observed: witness.map(&:dup))
    assert_equal "REPLAYED", replay.fetch("status")
    assert_equal 1, replay.fetch("value")
    mismatch = Model.compare_replay(expected: witness, observed: witness.reverse)
    assert_equal "UNKNOWN", mismatch.fetch("status")
    refute mismatch.fetch("all_events_consumed")
    duplicate_write = witness + [{ "actor" => witness.last.fetch("actor"), "operation" => "write" }]
    assert_equal "REJECTED", Model.replay_increment(duplicate_write).fetch("status")
    incomplete = witness.take(3)
    assert_equal "REJECTED", Model.replay_increment(incomplete).fetch("status")

    truncated = Model.interleavings(streams, limit: 5)
    assert_equal "UNKNOWN:SEARCH_TRUNCATED", truncated.fetch("status")
    refute truncated.fetch("complete")
    assert_equal 5, truncated.fetch("explored")
    assert_equal "explicit_event_order_only; CRuby/OS behavior is unmodeled", truncated.fetch("memory_model")
    assert_includes truncated.fetch("assumptions"), "no fairness assumption"
    assert_equal({ "actors" => Model::MAX_ACTORS, "events" => Model::MAX_EVENTS, "schedules" => Model::MAX_SCHEDULES }, truncated.fetch("bounds"))
    assert_equal "REJECTED", Model.replay_increment([]).fetch("status")
    oversized = Model.interleavings({ "A" => Array.new(Model::MAX_EVENTS + 1, "read") }, limit: 1)
    assert_equal "UNKNOWN", oversized.fetch("status")
    assert_includes oversized.fetch("reason_codes"), "SCHEDULE_BOUNDS_EXCEEDED"
    nested = Model.interleavings({ "A" => [["read"]] }, limit: 1)
    assert_equal "UNKNOWN", nested.fetch("status")
    huge_budget = Model.interleavings({ "A" => ["read", "write"] }, limit: Model::MAX_SCHEDULES + 1)
    assert_equal "UNKNOWN", huge_budget.fetch("status")
    repeated_actor = [
      { "actor" => "A", "operation" => "read" }, { "actor" => "A", "operation" => "write" },
      { "actor" => "A", "operation" => "read" }, { "actor" => "A", "operation" => "write" }
    ]
    assert_includes Model.replay_increment(repeated_actor).fetch("reason_codes"), "ACTOR_INCREMENT_DUPLICATE"
    too_many_increment_actors = (0..Model::MAX_ACTORS).flat_map do |i|
      [{ "actor" => "A#{i}", "operation" => "read" }, { "actor" => "A#{i}", "operation" => "write" }]
    end
    assert_includes Model.replay_increment(too_many_increment_actors).fetch("reason_codes"), "INCREMENT_TRACE_BOUNDS_EXCEEDED"
  end

  def test_shared_mutable_access_requires_one_synchronization_rule
    unprotected = [
      { "actor" => "A", "location" => "counter", "operation" => "read" },
      { "actor" => "B", "location" => "counter", "operation" => "write" }
    ]
    assert_equal "REFUTED", Model.audit_shared_accesses(unprotected).fetch("status")
    assert_includes Model.audit_shared_accesses(unprotected).fetch("reason_codes"), "UNPROTECTED_SHARED_ACCESS"

    mutex = unprotected.map { |event| event.merge("lock" => "counter_mutex") }
    assert_equal "PASS", Model.audit_shared_accesses(mutex).fetch("status")

    mixed = mutex.last.merge("lock" => "other_mutex")
    mixed_result = Model.audit_shared_accesses([mutex.first, mixed])
    assert_equal "REFUTED", mixed_result.fetch("status")
    assert_includes mixed_result.fetch("reason_codes"), "NON_UNIQUE_SYNCHRONIZATION"
    malformed = Model.audit_shared_accesses([mutex.first.merge("lock" => 7)])
    assert_equal "UNKNOWN", malformed.fetch("status")
    assert_includes malformed.fetch("reason_codes"), "ACCESS_TRACE_INVALID"
    blank_id = Model.audit_shared_accesses([mutex.first.merge("actor" => " ")])
    assert_equal "UNKNOWN", blank_id.fetch("status")
    over_actors = Model.audit_shared_accesses(Array.new(Model::MAX_ACTORS + 1) do |i|
      { "actor" => "A#{i}", "location" => "x", "operation" => "read" }
    end)
    assert_includes over_actors.fetch("reason_codes"), "ACCESS_TRACE_BOUNDS_EXCEEDED"
  end

  def test_real_thread_replay_follows_each_lost_update_witness_deterministically
    schedules = Model.interleavings({ "A" => %w[read write], "B" => %w[read write] }, limit: 6).fetch("schedules")
    witnesses = schedules.select { |schedule| Model.replay_increment(schedule).fetch("lost_update") }
    safe = schedules.find { |schedule| !Model.replay_increment(schedule).fetch("lost_update") }
    safe_replay = Model.replay_increment_in_threads(safe, timeout_seconds: 1)
    assert_equal "REPLAYED", safe_replay.fetch("status")
    assert_equal 2, safe_replay.fetch("shared_value")
    refute safe_replay.fetch("lost_update")
    assert_equal 4, witnesses.length
    25.times do
      witnesses.each do |witness|
        replay = Model.replay_increment_in_threads(witness, timeout_seconds: 1)
        assert_equal "REPLAYED", replay.fetch("status")
        assert_equal witness, replay.fetch("events") if replay.key?("events")
        assert_equal 1, replay.fetch("shared_value")
        assert_equal true, replay.fetch("lost_update")
        assert_equal "REFUTED", replay.fetch("synchronization").fetch("status")
      end
    end
    assert_equal "REJECTED", Model.replay_increment_in_threads(witnesses.first.take(3)).fetch("status")
    assert_equal "REJECTED", Model.replay_increment_in_threads(witnesses.first, timeout_seconds: 0).fetch("status")
  end

  def test_lock_order_cycle_is_found_and_acyclic_order_is_accepted
    cycle = [
      { "actor" => "A", "lock" => "L1", "operation" => "acquire" },
      { "actor" => "B", "lock" => "L2", "operation" => "acquire" },
      { "actor" => "A", "lock" => "L2", "operation" => "request" },
      { "actor" => "B", "lock" => "L1", "operation" => "request" }
    ]
    result = Model.lock_order_cycle(cycle)
    assert_equal "REFUTED", result.fetch("status")
    assert_equal %w[A B A], result.fetch("cycle")

    ordered = [
      { "actor" => "A", "lock" => "L1", "operation" => "acquire" },
      { "actor" => "A", "lock" => "L1", "operation" => "release" },
      { "actor" => "B", "lock" => "L1", "operation" => "acquire" },
      { "actor" => "B", "lock" => "L1", "operation" => "release" }
    ]
    assert_equal "PASS", Model.lock_order_cycle(ordered).fetch("status")

    # A waiter that resumes after the owner releases its lock leaves no stale
    # wait-for edge and must not be reported as a deadlock.
    resolved_wait = [
      { "actor" => "A", "lock" => "L1", "operation" => "acquire" },
      { "actor" => "B", "lock" => "L2", "operation" => "acquire" },
      { "actor" => "A", "lock" => "L2", "operation" => "request" },
      { "actor" => "B", "lock" => "L2", "operation" => "release" },
      { "actor" => "A", "lock" => "L2", "operation" => "acquire" },
      { "actor" => "A", "lock" => "L2", "operation" => "release" },
      { "actor" => "A", "lock" => "L1", "operation" => "release" }
    ]
    assert_equal "PASS", Model.lock_order_cycle(resolved_wait).fetch("status")

    # Historical acquisition order still catches sequential AB then BA even
    # when no two threads remain blocked at the end of the trace.
    inverted_order = [
      { "actor" => "A", "lock" => "L1", "operation" => "acquire" },
      { "actor" => "A", "lock" => "L2", "operation" => "acquire" },
      { "actor" => "A", "lock" => "L2", "operation" => "release" },
      { "actor" => "A", "lock" => "L1", "operation" => "release" },
      { "actor" => "B", "lock" => "L2", "operation" => "acquire" },
      { "actor" => "B", "lock" => "L1", "operation" => "acquire" }
    ]
    inverted_result = Model.lock_order_cycle(inverted_order)
    assert_equal "REFUTED", inverted_result.fetch("status")
    assert_equal %w[L1 L2 L1], inverted_result.fetch("cycle")

    invalid_release = Model.lock_order_cycle([{ "actor" => "A", "lock" => "L1", "operation" => "release" }])
    assert_equal "UNKNOWN", invalid_release.fetch("status")
    assert_includes invalid_release.fetch("reason_codes"), "LOCK_TRACE_INVALID"

    # Releasing an unrelated lock must not erase B's wait on A; the cycle is
    # discovered at the prefix where A requests B's lock.
    transient_cycle = [
      { "actor" => "A", "lock" => "x", "operation" => "acquire" },
      { "actor" => "A", "lock" => "z", "operation" => "acquire" },
      { "actor" => "B", "lock" => "y", "operation" => "acquire" },
      { "actor" => "B", "lock" => "x", "operation" => "request" },
      { "actor" => "A", "lock" => "z", "operation" => "release" },
      { "actor" => "A", "lock" => "y", "operation" => "request" }
    ]
    transient = Model.lock_order_cycle(transient_cycle)
    assert_equal "REFUTED", transient.fetch("status")
    assert_equal 5, transient.fetch("at_event")
    assert_equal %w[B A B], transient.fetch("cycle")

    blocked_actor = transient_cycle.take(4) + [{ "actor" => "B", "lock" => "y", "operation" => "release" }]
    blocked = Model.lock_order_cycle(blocked_actor)
    assert_equal "UNKNOWN", blocked.fetch("status")
    assert_includes blocked.fetch("reason_codes"), "BLOCKED_ACTOR_SCHEDULED"
    blank_lock = Model.lock_order_cycle([{ "actor" => "A", "lock" => " ", "operation" => "acquire" }])
    assert_equal "UNKNOWN", blank_lock.fetch("status")
  end
end
