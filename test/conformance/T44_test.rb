# frozen_string_literal: true

require "minitest/autorun"
require "timeout"
require "rubyvow/runtime/tasks"
require "rubyvow/runtime/resources"
require "rubyvow/runtime/scheduler_replay"
require "rubyvow/runtime/virtual_task_replay"

class T44TaskScopeReplayTest < Minitest::Test
  Runtime = RubyVow::Runtime
  FatalTaskFailure = Class.new(Exception)

  def test_child_failure_cancels_sibling_and_join_finishes_before_provider_release
    sibling_token_queue = Queue.new
    continue_sibling = Queue.new
    events = []
    task_scope = Runtime::TaskScope.new(limit: 2)

    provider = Runtime::ResourceScope.new([
      { name: "App::Store", needs: [], acquire: ->(_) { events << :acquire; :store },
        release: ->(_) { events << :release } }
    ])
    error = assert_raises(RuntimeError) do
      provider.run do
        task_scope.run do |scope|
          sibling = scope.fork do |token|
            sibling_token_queue << token
            continue_sibling.pop
            events << :child_finished
            token.check!
          end
          token = sibling_token_queue.pop
          scope.fork { |_child_token| raise "child failure" }
          Timeout.timeout(2) { Thread.pass until token.cancelled? }
          assert token.cancelled?
          continue_sibling << :continue
          assert_raises(Runtime::TaskScopeError) { scope.await(sibling) }
        end
      end
    end
    assert_equal "child failure", error.message
    assert task_scope.all_tasks_joined?
    assert_equal ["RubyVow::Runtime::TaskCancelled", "RuntimeError"], task_scope.errors.map { |item| item.fetch("class") }
    assert_equal [:acquire, :child_finished, :release], events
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

  def test_scope_closes_unawaited_handles_and_propagates_non_standard_child_failures
    escaped = nil
    scope = Runtime::TaskScope.new(limit: 1)
    scope.run { |owned| escaped = owned.fork { |_token| :done } }
    assert scope.all_tasks_joined?
    assert_raises(Runtime::TaskScopeError) { escaped.await }

    fatal_scope = Runtime::TaskScope.new(limit: 1)
    error = assert_raises(FatalTaskFailure) do
      fatal_scope.run do |owned|
        child = owned.fork { |_token| raise FatalTaskFailure, "fatal child failure" }
        owned.await(child)
      end
    end
    assert_equal "fatal child failure", error.message
    assert fatal_scope.all_tasks_joined?
    assert_equal FatalTaskFailure.name, fatal_scope.errors.first.fetch("class")
  end

  def test_child_failure_before_next_fork_cancels_the_new_sibling
    scope = Runtime::TaskScope.new(limit: 2)
    failed = nil
    scope.run do |owned|
      failed = owned.fork { |_token| raise "early child failure" }
      Timeout.timeout(2) { Thread.pass until failed.error }
      sibling = owned.fork { |token| token.check!; :unexpected }
      assert_raises(Runtime::TaskScopeError) { owned.await(sibling) }
      assert_raises(RuntimeError) { owned.await(failed) }
    end
    assert scope.all_tasks_joined?
    assert_equal ["RuntimeError", "RubyVow::Runtime::TaskCancelled"], scope.errors.map { |item| item.fetch("class") }
  end

  def test_handled_child_failure_does_not_cancel_later_forks
    Runtime::TaskScope.new(limit: 1).run do |scope|
      failed = scope.fork { |_token| raise "handled failure" }
      assert_raises(RuntimeError) { scope.await(failed) }
      later = scope.fork { |token| token.check!; :ok }
      assert_equal :ok, scope.await(later)
    end
  end

  def test_failure_already_being_awaited_does_not_cancel_a_live_sibling
    sibling_ready = Queue.new
    sibling_gate = Queue.new
    failing_gate = Queue.new
    Runtime::TaskScope.new(limit: 2).run do |scope|
      sibling = scope.fork do |token|
        sibling_ready << token
        sibling_gate.pop
        token.check!
        :sibling_completed
      end
      sibling_token = sibling_ready.pop
      failed = scope.fork do |_token|
        failing_gate.pop
        raise "explicitly awaited child failure"
      end
      waiter = Thread.new do
        begin
          scope.await(failed)
        rescue RuntimeError => error
          error
        end
      end
      Timeout.timeout(2) { Thread.pass until failed.awaited? }
      failing_gate << :fail
      delivered = waiter.value
      assert_equal "explicitly awaited child failure", delivered.message
      refute sibling_token.cancelled?
      sibling_gate << :continue
      assert_equal :sibling_completed, scope.await(sibling)
    end
  end

  def test_awaited_child_failure_escaping_parent_cancels_and_joins_sibling
    sibling_ready = Queue.new
    failure_gate = Queue.new
    trigger_state = Queue.new
    events = []
    scope = Runtime::TaskScope.new(limit: 2)
    trigger = nil
    begin
      error = assert_raises(RuntimeError) do
        scope.run do |owned|
          owned.fork do |token|
            sibling_ready << token
            begin
              token.check! until token.cancelled?
              token.check!
            rescue Runtime::TaskCancelled
              events << :sibling_cancelled
              raise
            end
          end
          sibling_ready.pop
          failed = owned.fork { |_token| failure_gate.pop; raise "awaited child failure" }
          trigger = Thread.new do
            state = begin
              Timeout.timeout(2) { Thread.pass until failed.awaited? }
              :await_started
            rescue Timeout::Error
              :await_start_timeout
            end
            trigger_state << state
            failure_gate << :fail
          end
          owned.await(failed)
        end
      end
    ensure
      if trigger&.alive?
        trigger.join(2)
        if trigger.alive?
          trigger.kill
          trigger.join
        end
      end
    end
    assert_equal :await_started, trigger_state.pop
    assert_equal "awaited child failure", error.message
    assert_equal [:sibling_cancelled], events
    assert scope.all_tasks_joined?
    assert_equal ["RubyVow::Runtime::TaskCancelled", "RuntimeError"], scope.errors.map { |item| item.fetch("class") }
  end

  def test_interrupted_in_flight_await_cancels_and_joins_cooperative_child
    child_ready = Queue.new
    child_queue = Queue.new
    release_child = Queue.new
    child_outcome = Queue.new
    scope = Runtime::TaskScope.new(limit: 1)
    owner = Thread.new do
      Thread.current.report_on_exception = false
      begin
        scope.run do |owned|
          child = owned.fork do |token|
            child_ready << :started
            begin
              loop do
                token.check!
                begin
                  release_child.pop(true)
                  child_outcome << :released
                  break
                rescue ThreadError
                  Thread.pass
                end
              end
              :completed
            rescue Runtime::TaskCancelled
              child_outcome << :cancelled
              raise
            end
          end
          child_ready.pop
          child_queue << child
          owned.await(child)
        end
      rescue Exception => error
        error
      end
    end
    child = Timeout.timeout(2) { child_queue.pop }
    Timeout.timeout(2) { Thread.pass until child.awaited? }
    owner.raise(RuntimeError, "interrupted await")
    # If CRuby defers an asynchronous exception inside a native join, release
    # the cooperative child after a bounded window so the test cannot strand a
    # thread. The cancellation observation below still requires scope cleanup
    # to have reached the child before this fallback release.
    unless owner.join(0.1)
      release_child << :bounded_fallback
    end
    Timeout.timeout(3) { owner.join }
    error = owner.value
    assert_equal "interrupted await", error.message
    assert_equal RuntimeError, error.class
    assert_equal :cancelled, child_outcome.pop
    assert scope.all_tasks_joined?
    assert_equal ["RubyVow::Runtime::TaskCancelled"], scope.errors.map { |item| item.fetch("class") }
  ensure
    if owner&.alive?
      owner.raise(RuntimeError, "T44 cleanup")
      owner.join(2)
      owner.kill if owner.alive?
      owner.join
    end
  end

  def test_non_standard_parent_exception_cancels_and_joins_cooperative_children_first
    ready = Queue.new
    never_released = Queue.new
    scope = Runtime::TaskScope.new(limit: 1)
    error = assert_raises(FatalTaskFailure) do
      scope.run do |owned|
        owned.fork do |token|
          ready << :started
          begin
            Timeout.timeout(0.05) { never_released.pop }
          rescue Timeout::Error
            token.check!
          end
        end
        ready.pop
        raise FatalTaskFailure, "parent takes precedence"
      end
    end
    assert_equal "parent takes precedence", error.message
    assert scope.all_tasks_joined?
    assert_equal "RubyVow::Runtime::TaskCancelled", scope.errors.first.fetch("class")
  end

  def test_independent_parent_task_cancellation_keeps_parent_priority
    ready = Queue.new
    scope = Runtime::TaskScope.new(limit: 1)
    error = assert_raises(Runtime::TaskCancelled) do
      scope.run do |owned|
        owned.fork do |token|
          ready << :started
          Timeout.timeout(2) { Thread.pass until token.cancelled? }
          token.check!
        end
        ready.pop
        raise Runtime::TaskCancelled, "independent parent cancellation"
      end
    end
    assert_equal "independent parent cancellation", error.message
    assert_nil error.cause_error
    assert scope.all_tasks_joined?
    assert_equal "RubyVow::Runtime::TaskCancelled", scope.errors.first.fetch("class")
  end

  def test_cooperative_cancellation_error_does_not_mask_the_actual_child_failure
    scope = Runtime::TaskScope.new(limit: 2)
    error = assert_raises(RuntimeError) do
      scope.run do |owned|
        owned.fork do |token|
          Timeout.timeout(2) { Thread.pass until token.cancelled? }
          token.check!
        end
        owned.fork { |_token| raise "actual failure" }
      end
    end
    assert_equal "actual failure", error.message
    assert scope.all_tasks_joined?
    assert_equal ["RubyVow::Runtime::TaskCancelled", "RuntimeError"], scope.errors.map { |item| item.fetch("class") }
  end

  def test_awaiting_a_cancelled_sibling_does_not_mask_the_root_child_failure
    token_queue = Queue.new
    scope = Runtime::TaskScope.new(limit: 2)
    error = assert_raises(RuntimeError) do
      scope.run do |owned|
        sibling = owned.fork do |token|
          token_queue << token
          Timeout.timeout(2) { Thread.pass until token.cancelled? }
          token.check!
        end
        token_queue.pop
        owned.fork { |_token| raise "root child failure" }
        owned.await(sibling)
      end
    end
    assert_equal "root child failure", error.message
    assert scope.all_tasks_joined?
    assert_equal ["RubyVow::Runtime::TaskCancelled", "RuntimeError"], scope.errors.map { |item| item.fetch("class") }
  end

  def test_unhandled_child_failures_choose_generation_order_and_retain_all_errors
    ready = Queue.new
    release_first = Queue.new
    release_second = Queue.new
    first_token_queue = Queue.new
    scope = Runtime::TaskScope.new(limit: 2)
    error = assert_raises(RuntimeError) do
      scope.run do |owned|
        first = owned.fork do |token|
          first_token_queue << token
          release_first.pop
          raise "generation-first failure"
        end
        first_token = first_token_queue.pop
        second = owned.fork do |_token|
          ready << :second_started
          release_second.pop
          raise "generation-second failure"
        end
        ready.pop
        release_second << :fail_second
        Timeout.timeout(2) { Thread.pass until first_token.cancelled? }
        release_first << :fail_first
        :scope_exit
      end
    end
    assert_equal "generation-first failure", error.message
    assert scope.all_tasks_joined?
    assert_equal ["generation-first failure", "generation-second failure"], scope.errors.map { |item| item.fetch("message") }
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
    assert_equal false, report.fetch("randomized")
    assert_equal "explicit_choices_then_insertion_order", report.fetch("selection_policy")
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

    changed_policy = Runtime::VirtualScheduler.new(program_digest: "fixture-sha256", seed: 9, max_events: 7, choices: [1])
      .schedule(time: 2, kind: "input", payload: { "order" => 7 })
      .schedule(time: 2, kind: "service_response", payload: { "paid" => true })
      .schedule(time: 5, kind: "task_join", payload: { "task" => 0 })
    policy_result = changed_policy.replay(first.snapshot)
    assert_equal "UNKNOWN", policy_result.fetch("status")
    assert_equal "schedule_policy_changed", policy_result.fetch("reason")

    unused_choice = Runtime::VirtualScheduler.new(program_digest: "fixture-sha256", seed: 9, choices: [0])
    unused_choice.schedule(time: 1, kind: "only_event")
    unused_report = unused_choice.run
    assert_equal "UNKNOWN", unused_report.fetch("status")
    assert_equal "schedule contains unused simultaneous-event choices", unused_report.fetch("message")
  end

  def test_virtual_schedule_copies_payloads_and_exposes_only_copies_of_trace
    original = { "nested" => ["before"] }
    scheduler = Runtime::VirtualScheduler.new(program_digest: "fixture-sha256", seed: 1)
    scheduler.schedule(time: 1, kind: "input", payload: original)
    original.fetch("nested") << "after_schedule"
    report = scheduler.run
    assert_equal ["before"], report.dig("trace", 0, "payload", "nested")
    report.dig("trace", 0, "payload", "nested") << "mutated_report"
    assert_equal ["before"], scheduler.trace.dig(0, "payload", "nested")
    snapshot = scheduler.snapshot
    snapshot.dig("trace", 0, "payload", "nested") << "mutated_snapshot"
    assert_equal ["before"], scheduler.snapshot.dig("trace", 0, "payload", "nested")
  end

  def test_virtual_schedule_receipt_is_complete_and_cannot_be_extended_after_run
    scheduler = Runtime::VirtualScheduler.new(program_digest: "t44-program", seed: 3)
      .schedule(time: 4, kind: "service_response", payload: { "value" => 8 })
    report = scheduler.run

    assert_equal "TESTED", report.fetch("status")
    assert_equal false, report.fetch("complete")
    assert_equal true, report.fetch("schedule_complete")
    assert_equal "TESTED", scheduler.snapshot.fetch("status")
    assert_raises(Runtime::TaskScopeError) { scheduler.schedule(time: 5, kind: "input") }
    assert_raises(Runtime::TaskScopeError) { scheduler.run }
  end

  def test_virtual_choices_apply_only_to_simultaneous_events
    scheduler = Runtime::VirtualScheduler.new(program_digest: "t44-choice-program", seed: 4, choices: [1])
      .schedule(time: 0, kind: "single")
      .schedule(time: 2, kind: "first")
      .schedule(time: 2, kind: "second")

    report = scheduler.run
    assert_equal "TESTED", report.fetch("status"), report.inspect
    assert_equal %w[single second first], report.fetch("trace").map { |event| event.fetch("kind") }
  end

  def test_virtual_task_service_scenario_replays_bound_program_inputs_and_responses
    arguments = {
      program_bytes: "task sample v1", inputs: { "order" => 17 }, responses: { "stock" => { "available" => true } },
      tasks: [{ "id" => "worker", "steps" => [
        { "time" => 1, "op" => "input", "key" => "order" },
        { "time" => 2, "op" => "service", "service" => "Inventory", "operation" => "check",
          "request" => { "sku" => "A" }, "response_key" => "stock" },
        { "time" => 3, "op" => "checkpoint" }
      ], "finish_time" => 4 }]
    }
    receipt = Runtime::VirtualTaskReplay.capture(**arguments)
    assert_equal "TESTED", receipt.fetch("status"), receipt.inspect
    assert_equal false, receipt.fetch("complete")
    assert_equal true, receipt.fetch("schedule_complete")
    assert_equal ["fork", "input", "service", "checkpoint", "join"], receipt.fetch("trace").map { |e| e.fetch("kind") }
    replay = Runtime::VirtualTaskReplay.replay(**arguments, saved: receipt)
    assert_equal "REPLAYED", replay.fetch("status"), replay.inspect
    assert_equal true, replay.fetch("all_events_consumed")

    changed_inputs = arguments.merge(inputs: { "order" => 18 })
    assert_equal "REJECTED", Runtime::VirtualTaskReplay.replay(**changed_inputs, saved: receipt).fetch("status")
    tampered = receipt.merge("trace" => receipt.fetch("trace") + [{ "time" => 5, "kind" => "extra" }])
    assert_includes Runtime::VirtualTaskReplay.replay(**arguments, saved: tampered).fetch("reason_codes"), "VIRTUAL_TASK_TRACE_DIVERGED"
    external = arguments.merge(tasks: [{ "id" => "worker", "steps" => [{ "time" => 1, "op" => "external_io" }], "finish_time" => 2 }])
    assert_includes Runtime::VirtualTaskReplay.capture(**external).fetch("reason_codes"), "VIRTUAL_EXTERNAL_EFFECT"

    reordered_steps = arguments.merge(choices: [1], tasks: [{ "id" => "worker", "steps" => [
      { "time" => 1, "op" => "checkpoint" }, { "time" => 1, "op" => "checkpoint" }
    ], "finish_time" => 2 }])
    assert_includes Runtime::VirtualTaskReplay.capture(**reordered_steps).fetch("reason_codes"), "VIRTUAL_TASK_CAUSALITY"

    reordered_join = arguments.merge(choices: [1], tasks: [{ "id" => "worker", "steps" => [
      { "time" => 1, "op" => "checkpoint" }
    ], "finish_time" => 1 }])
    assert_includes Runtime::VirtualTaskReplay.capture(**reordered_join).fetch("reason_codes"), "VIRTUAL_TASK_CAUSALITY"
  end

  def test_provider_releases_after_parent_exception_only_after_child_join
    events = []
    gate = Queue.new
    provider = Runtime::ResourceScope.new([
      { name: "App::Store", needs: [], acquire: ->(_) { events << :acquire; :store },
        release: ->(_) { events << :release } }
    ])
    assert_raises(RuntimeError) do
      provider.run do
        Runtime.scope(limit: 1) do |scope|
          scope.fork { |_token| gate.pop; events << :child_finished }
          gate << :go
          raise "parent failure"
        end
      end
    end
    assert_equal [:acquire, :child_finished, :release], events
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

  def test_real_scheduler_records_failure_sibling_cancel_checkpoint_and_join_events
    ready = Queue.new
    release = Queue.new
    sibling_token_queue = Queue.new
    sibling_token = nil
    program = "scope(limit: 2) { fork { sibling }; fork { fail }; await(fail); await(sibling) }"
    report = Runtime::SchedulerReplay.capture(
      program_bytes: program, limit: 2,
      on_await: lambda do |index|
        if index == 1
          Timeout.timeout(2) { Thread.pass until sibling_token.cancelled? }
          release << :go
        end
      end
    ) do |scope|
      sibling = scope.fork do |token|
        sibling_token_queue << token
        ready << :started
        release.pop
        token.check!
      end
      ready.pop
      sibling_token = sibling_token_queue.pop
      failed = scope.fork { |_token| raise "child failure" }
      assert_raises(RuntimeError) { scope.await(failed) }
      assert_raises(Runtime::TaskScopeError) { scope.await(sibling) }
      :handled
    end
    assert_equal "TESTED", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("all_tasks_joined")
    events = report.fetch("events")
    assert events.any? { |event| event["kind"] == "cancel_requested" && event["task"] == 0 }
    assert events.any? { |event| event["kind"] == "cancel_observed" && event["task"] == 0 }
    assert_equal 2, events.count { |event| event["kind"] == "finish" }
    assert_equal true, events.last.dig("all_tasks")
  end
end
