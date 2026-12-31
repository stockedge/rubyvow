# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/tasks"
require "rubyvow/runtime/resources"
require "rubyvow/runtime/scheduler_replay"

class T44TaskScopeReplayTest < Minitest::Test
  Runtime = RubyVow::Runtime

  def test_child_failure_cancels_sibling_and_join_finishes_before_provider_release
    sibling_token_queue = Queue.new
    continue_sibling = Queue.new
    events = []
    Runtime.scope(limit: 2) do |scope|
      sibling = scope.fork do |token|
        sibling_token_queue << token
        continue_sibling.pop
        token.check!
      end
      token = sibling_token_queue.pop
      failed = scope.fork { |_child_token| raise "child failure" }
      assert_raises(RuntimeError) { scope.await(failed) }
      assert token.cancelled?
      continue_sibling << :continue
      assert_raises(Runtime::TaskScopeError) { scope.await(sibling) }
      assert_equal ["RubyVow::Runtime::TaskScopeError", "RuntimeError"], scope.errors.map { |item| item.fetch("class") }
    end

    release_events = []
    gate = Queue.new
    provider = Runtime::ResourceScope.new([
      { name: "App::Store", needs: [], acquire: ->(_) { release_events << :acquire; :store },
        release: ->(_) { release_events << :release } }
    ])
    result = provider.run do
      Runtime.scope(limit: 1) do |scope|
        scope.fork { |_token| gate.pop; release_events << :child_finished }
        gate << :go
        :parent_done
      end
    end
    assert_equal :parent_done, result
    assert_equal [:acquire, :child_finished, :release], release_events
  end

  def test_double_await_foreign_handle_and_limit_are_rejected
    task = nil
    first_scope = Runtime::TaskScope.new(limit: 1)
    first_scope.run do |scope|
      task = scope.fork { |_token| :ok }
      assert_raises(Runtime::TaskScopeError) { scope.fork { |_token| :over_limit } }
      assert_equal :ok, scope.await(task)
      assert_raises(Runtime::TaskAlreadyAwaited) { scope.await(task) }
    end
    assert_raises(Runtime::TaskAlreadyAwaited) { task.await }
    foreign = Runtime::TaskScope.new(limit: 1)
    other = nil
    foreign.run { |scope| other = scope.fork { |_token| :ok }; scope.await(other) }
    Runtime::TaskScope.new(limit: 1).run do |scope|
      assert_raises(Runtime::TaskScopeError) { scope.await(other) }
    end
  end

  def test_virtual_trace_replays_exactly_and_rejects_external_or_truncated_runs
    build = lambda do
      Runtime::VirtualScheduler.new(program_digest: "fixture-sha256", seed: 9, max_events: 8, choices: [1])
        .schedule(time: 2, kind: "input", payload: { "order" => 7 })
        .schedule(time: 2, kind: "service_response", payload: { "paid" => true })
        .schedule(time: 5, kind: "task_join", payload: { "task" => 0 })
    end
    first = build.call
    report = first.run
    assert_equal "TESTED", report.fetch("status")
    assert_equal ["service_response", "input", "task_join"], report.fetch("trace").map { |item| item.fetch("kind") }
    replay = build.call.replay(first.snapshot)
    assert_equal "TESTED", replay.fetch("status")
    assert_equal report.fetch("trace"), replay.fetch("trace")

    truncated = Runtime::VirtualScheduler.new(program_digest: "fixture-sha256", seed: 9, max_events: 1)
    truncated.schedule(time: 1, kind: "input").schedule(time: 2, kind: "service_response")
    assert_equal "UNKNOWN", truncated.run.fetch("status")
    external = Runtime::VirtualScheduler.new(program_digest: "fixture-sha256", seed: 9)
    external.schedule(time: 1, kind: "wall_clock", external: true)
    assert_equal "UNKNOWN", external.run.fetch("status")
    changed = Runtime::VirtualScheduler.new(program_digest: "other-program", seed: 9)
    assert_equal "UNKNOWN", changed.replay(first.snapshot).fetch("status")
    changed_seed = Runtime::VirtualScheduler.new(program_digest: "fixture-sha256", seed: 10)
    assert_equal "UNKNOWN", changed_seed.replay(first.snapshot).fetch("status")
  end

  def test_real_thread_replay_is_separate_and_requires_complete_event_consumption
    program = "scope(limit: 1) { fork { work }; await(task) }"
    run = lambda do
      ready = Queue.new
      release = Queue.new
      Runtime::SchedulerReplay.capture(program_bytes: program, limit: 1,
                                       on_await: ->(_index) { release << :go }) do |scope|
        task = scope.fork do |_token|
          ready << :started
          release.pop
          :done
        end
        ready.pop
        scope.await(task)
      end
    end
    first = run.call
    assert_equal "TESTED", first.fetch("status")
    assert_equal "CRuby_threads", first.fetch("scheduler")
    assert_equal true, first.fetch("all_tasks_joined")

    ready = Queue.new
    release = Queue.new
    replay = Runtime::SchedulerReplay.replay(
      program_bytes: program, saved: first, limit: 1,
      on_await: ->(_index) { release << :go }
    ) do |scope|
      task = scope.fork do |_token|
        ready << :started
        release.pop
        :done
      end
      ready.pop
      scope.await(task)
    end
    assert_equal "REPLAYED", replay.fetch("status"), replay.inspect
    assert_equal true, replay.fetch("all_events_consumed")
    assert_equal "cooperative_checkpoint", replay.dig("cancellation_bound", "kind")
    assert_equal false, replay.dig("cancellation_bound", "wall_clock_bound")
  end
end
