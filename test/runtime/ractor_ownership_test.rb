# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/ractor_ownership"

class RactorOwnershipTest < Minitest::Test
  Checker = RubyVow::Runtime::RactorOwnership

  def test_shareable_send_and_exclusive_move_trace
    trace = [
      { "actor" => "main", "operation" => "create", "object" => "frozen", "shareable" => true },
      { "actor" => "main", "operation" => "send", "object" => "frozen", "receiver" => "r1", "mode" => "immutable" },
      { "actor" => "r1", "operation" => "use", "object" => "frozen" },
      { "actor" => "main", "operation" => "create", "object" => "payload" },
      { "actor" => "main", "operation" => "alias", "object" => "payload", "from" => "payload", "name" => "other" },
      { "actor" => "main", "operation" => "send", "object" => "payload", "receiver" => "r2", "mode" => "move" },
      { "actor" => "r2", "operation" => "use", "object" => "payload" }
    ]
    result = Checker.check(trace, bound: 8)
    assert_equal "PASS", result.fetch("status")
    assert_equal "none; no liveness claim", result.dig("assumptions", "fairness")
    assert_equal 8, result.fetch("bound")
  end

  def test_detects_sender_alias_use_after_move_and_wrong_owner
    trace = [
      { "actor" => "a", "operation" => "create", "object" => "x" },
      { "actor" => "a", "operation" => "alias", "object" => "x", "from" => "x", "name" => "x2" },
      { "actor" => "a", "operation" => "send", "object" => "x", "receiver" => "b", "mode" => "move" },
      { "actor" => "a", "operation" => "use", "object" => "x" },
      { "actor" => "c", "operation" => "use", "object" => "x" }
    ]
    result = Checker.check(trace)
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("reason_codes"), "RACTOR_USE_AFTER_MOVE"
    assert_includes result.fetch("reason_codes"), "RACTOR_WRONG_OWNER"
  end

  def test_rejects_unshareable_immutable_send_and_malformed_or_over_bound_trace
    event = { "actor" => "a", "operation" => "create", "object" => "x" }
    sent = event.merge("operation" => "send", "receiver" => "b", "mode" => "immutable")
    assert_includes Checker.check([event, sent]).fetch("reason_codes"), "RACTOR_NON_SHAREABLE_IMMUTABLE_SEND"
    assert_equal "UNKNOWN", Checker.check([{}]).fetch("status")
    assert_includes Checker.check([event], bound: 0).fetch("reason_codes"), "RACTOR_TRACE_OUT_OF_BOUNDS"
  end

  def test_move_chain_and_shareable_send_can_fan_out_without_revoking_sender
    trace = [
      { "actor" => "a", "operation" => "create", "object" => "x" },
      { "actor" => "a", "operation" => "alias", "object" => "x", "from" => "x", "name" => "old" },
      { "actor" => "a", "operation" => "send", "object" => "x", "receiver" => "b", "mode" => "move" },
      { "actor" => "b", "operation" => "send", "object" => "x", "receiver" => "c", "mode" => "move" },
      { "actor" => "c", "operation" => "send", "object" => "x", "receiver" => "a", "mode" => "move", "name" => "returned" },
      { "actor" => "a", "operation" => "use", "object" => "x", "from" => "returned" },
      { "actor" => "s", "operation" => "create", "object" => "f", "shareable" => true },
      { "actor" => "s", "operation" => "send", "object" => "f", "receiver" => "b", "mode" => "move" },
      { "actor" => "s", "operation" => "use", "object" => "f" },
      { "actor" => "b", "operation" => "send", "object" => "f", "receiver" => "c", "mode" => "immutable" },
      { "actor" => "c", "operation" => "use", "object" => "f" }
    ]
    assert_equal "PASS", Checker.check(trace).fetch("status")
  end

  def test_alias_must_reference_live_alias_and_use_before_create_is_unknown
    create = { "actor" => "a", "operation" => "create", "object" => "x" }
    invented = { "actor" => "a", "operation" => "alias", "object" => "x", "from" => "imaginary", "name" => "new" }
    assert_includes Checker.check([create, invented]).fetch("reason_codes"), "RACTOR_ALIAS_NOT_FOUND"
    assert_equal "UNKNOWN", Checker.check([{ "actor" => "a", "operation" => "use", "object" => "missing" }]).fetch("status")
    assert_includes Checker.check([{ "actor" => "a", "operation" => "use", "object" => "missing" }]).fetch("reason_codes"), "RACTOR_USE_BEFORE_CREATE"
    assert_equal "UNKNOWN", Checker.check([], bound: false).fetch("status")
  end

  def test_shareable_objects_still_require_a_granted_alias_and_stale_alias_is_not_resurrected
    trace = [
      { "actor" => "a", "operation" => "create", "object" => "f", "shareable" => true },
      { "actor" => "b", "operation" => "use", "object" => "f" },
      { "actor" => "a", "operation" => "send", "object" => "f", "receiver" => "b", "mode" => "immutable" },
      { "actor" => "b", "operation" => "use", "object" => "f" }
    ]
    result = Checker.check(trace)
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("reason_codes"), "RACTOR_WRONG_OWNER"
  end

  def test_use_and_send_name_the_exact_alias_after_round_trip
    trace = [
      { "actor" => "a", "operation" => "create", "object" => "x" },
      { "actor" => "a", "operation" => "alias", "object" => "x", "from" => "x", "name" => "other" },
      { "actor" => "a", "operation" => "send", "object" => "x", "from" => "other", "receiver" => "b", "mode" => "move" },
      { "actor" => "b", "operation" => "send", "object" => "x", "receiver" => "a", "mode" => "move", "name" => "returned" },
      { "actor" => "a", "operation" => "use", "object" => "x", "from" => "x" },
      { "actor" => "a", "operation" => "send", "object" => "x", "from" => "other", "receiver" => "c", "mode" => "move" }
    ]
    result = Checker.check(trace)
    assert_equal "REFUTED", result.fetch("status")
    assert_equal ["RACTOR_USE_AFTER_MOVE"], result.fetch("reason_codes")
  end

  def test_duplicate_create_and_duplicate_alias_are_unknown_malformed_traces
    create = { "actor" => "a", "operation" => "create", "object" => "x" }
    assert_equal "UNKNOWN", Checker.check([create, create]).fetch("status")
    duplicate_alias = [create, { "actor" => "a", "operation" => "alias", "object" => "x", "from" => "x", "name" => "y" },
      { "actor" => "a", "operation" => "alias", "object" => "x", "from" => "x", "name" => "y" }]
    assert_equal "UNKNOWN", Checker.check(duplicate_alias).fetch("status")
  end

  def test_runs_real_cruby_ractor_controls_when_supported
    result = Checker.compare_cruby
    assert_includes %w[PASS UNSUPPORTED], result.fetch("status")
    if result.fetch("status") == "PASS"
      assert_equal RUBY_VERSION, result.fetch("ruby_version")
      assert result.fetch("sender_moved_error")
      assert result.fetch("sender_shareable_still_usable")
    end
  end
end
