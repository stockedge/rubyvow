# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "rubyvow/runtime/scheduler_replay"

class SchedulerReplayTest < Minitest::Test
  Replay = RubyVow::Runtime::SchedulerReplay

  def test_real_thread_schedule_is_captured_and_replayed_with_every_task_joined
    program = "scope(limit: 1) { fork { work }; await(task) }"
    first = run_barrier_schedule(program)
    assert_equal "TESTED", first.fetch("status")
    assert_equal "CRuby_threads", first.fetch("scheduler")
    assert_equal true, first.fetch("all_tasks_joined")
    assert_equal %w[fork start await finish await_result scope_joined], first.fetch("events").map { |event| event.fetch("kind") }
    assert_equal 1, first.dig("cancellation_bound", "max_checks_after_request")
    assert_equal false, first.dig("cancellation_bound", "wall_clock_bound")

    # The same barrier-controlled code forces the same observed event order.
    ready_for_replay = Queue.new
    release_for_replay = Queue.new
    replay = Replay.replay(program_bytes: program, saved: first, limit: 1,
                           on_await: ->(_index) { release_for_replay << :go }) do |scope|
      task = scope.fork do |_token|
        ready_for_replay << :started
        release_for_replay.pop
        :done
      end
      ready_for_replay.pop
      scope.await(task)
    end
    assert_equal "REPLAYED", replay.fetch("status"), replay.inspect
    assert_equal true, replay.fetch("all_events_consumed")
  ensure
    ready_for_replay&.close
    release_for_replay&.close
  end

  def test_replay_rejects_changed_program_and_reports_os_schedule_divergence_as_unknown
    program = "one"
    saved = Replay.capture(program_bytes: program, limit: 1) { |_scope| :finished }
    changed = Replay.replay(program_bytes: "two", saved: saved, limit: 1) { |_scope| :finished }
    assert_equal "REJECTED", changed.fetch("status")
    assert_includes changed.fetch("reason_codes"), "SCHEDULER_PROGRAM_CHANGED"

    tampered = saved.merge("events" => saved.fetch("events") + [{ "sequence" => 99, "kind" => "trailing" }])
    mismatch = Replay.replay(program_bytes: program, saved: tampered, limit: 1) { |_scope| :finished }
    assert_equal "UNKNOWN", mismatch.fetch("status")
    assert_equal false, mismatch.fetch("all_events_consumed")

    forged_limit = saved.merge("task_limit" => 2)
    rejected = Replay.replay(program_bytes: program, saved: forged_limit, limit: 1) { |_scope| :finished }
    assert_equal "REJECTED", rejected.fetch("status")
    assert_includes rejected.fetch("reason_codes"), "SCHEDULER_RECEIPT_INVALID"
  end

  def test_cancellation_receipt_disclaims_wall_clock_bounds
    source = "two children; one fails; sibling checks cancellation"
    token_seen = Queue.new
    release = Queue.new
    report = Replay.capture(program_bytes: source, limit: 2) do |scope|
      sibling = scope.fork do |token|
        token_seen << token
        release.pop
        token.check!
      end
      token_seen.pop
      failed = scope.fork { |_token| raise "child failure" }
      begin
        scope.await(failed)
      rescue RuntimeError
        release << :continue
        begin
          scope.await(sibling)
        rescue RubyVow::Runtime::TaskScopeError
          nil
        end
      end
      :parent_done
    end

    assert_equal "TESTED", report.fetch("status")
    assert_equal true, report.fetch("all_tasks_joined")
    assert report.fetch("events").any? { |event| event["kind"] == "cancel_observed" }
    assert_equal "cooperative_checkpoint", report.dig("cancellation_bound", "kind")
    assert_equal false, report.dig("cancellation_bound", "wall_clock_bound")
  end

  def test_replay_does_not_claim_virtual_scheduler_evidence
    report = Replay.capture(program_bytes: "empty", limit: 1) { |_scope| :ok }
    assert_equal "CRuby_threads", report.fetch("scheduler")
    refute_equal "virtual", report.fetch("scheduler")
  end

  def test_virtual_scheduler_payload_copy_works_when_tasks_is_the_first_rubyvow_require
    lib = File.expand_path("../../lib", __dir__)
    script = <<~RUBY
      require "rubyvow/runtime/tasks"
      scheduler = RubyVow::Runtime::VirtualScheduler.new(program_digest: "isolated", seed: 1)
      report = scheduler.schedule(time: 0, kind: "payload", payload: { "value" => [1, 2] }).run
      abort "unexpected schedule status" unless report.fetch("status") == "TESTED"
      abort "payload was not copied" unless report.dig("trace", 0, "payload", "value") == [1, 2]
    RUBY
    _stdout, stderr, status = Open3.capture3(RbConfig.ruby, "-I#{lib}", "-e", script)
    assert status.success?, stderr
  end

  private

  def run_barrier_schedule(program)
    ready = Queue.new
    release = Queue.new
    Replay.capture(program_bytes: program, limit: 1, on_await: ->(_index) { release << :go }) do |scope|
      task = scope.fork do |_token|
        ready << :started
        release.pop
        :done
      end
      ready.pop
      scope.await(task)
    end
  end
end
