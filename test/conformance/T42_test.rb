# frozen_string_literal: true

require "minitest/autorun"
require "weakref"
require "rubyvow/runtime/resources"
require "rubyvow/analysis/services"

class T42LinearCleanupTest < Minitest::Test
  Runtime = RubyVow::Runtime
  Analysis = RubyVow::Analysis::Services

  def test_each_structured_exit_runs_defer_and_only_error_exits_run_errdefer
    paths = %w[normal return break next].map do |outcome|
      { outcome: outcome, events: [
        { op: "acquire", name: "linear" }, { op: "defer", name: "linear" }, { op: "scope_exit" }
      ] }
    end
    paths.concat(%w[exception cancel].map do |outcome|
      { outcome: outcome, events: [
        { op: "acquire", name: "outer" }, { op: "defer", name: "outer" },
        { op: "acquire", name: "inner" }, { op: "errdefer", name: "inner" }, { op: "scope_exit" }
      ] }
    end)
    result = Analysis.analyze(resource_paths: paths)
    assert_equal "TESTED", result.fetch("status")
    assert_equal [["linear"], ["linear"], ["linear"], ["linear"], ["inner", "outer"], ["inner", "outer"]],
                 result.fetch("resource_cleanup_order").map { |items| items.map { |item| item.fetch("resource") } }
    assert_equal %w[exception cancel], result.fetch("resource_cleanup_order").last(2).map { |items| items.first.fetch("outcome") }
  end

  def test_leak_double_consume_and_successful_errdefer_are_refuted
    [{ outcome: "normal", events: [{ op: "acquire", name: "h" }, { op: "scope_exit" }] },
     { outcome: "normal", events: [{ op: "acquire", name: "h" }, { op: "release", name: "h" },
                                     { op: "release", name: "h" }, { op: "scope_exit" }] },
     { outcome: "normal", events: [{ op: "acquire", name: "h" }, { op: "errdefer", name: "h" },
                                     { op: "scope_exit" }] }].each do |path|
      report = Analysis.analyze(resource_paths: [path])
      assert_equal "REFUTED", report.fetch("status")
    end
  end

  def test_move_transfers_defer_obligation_and_linear_escape_is_refuted
    moved = Analysis.analyze(resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "owner" }, { op: "defer", name: "owner" },
      { op: "move", name: "owner", target: "returned" }, { op: "scope_exit" }
    ] }])
    assert_equal "TESTED", moved.fetch("status")
    assert_equal "returned", moved.fetch("resource_cleanup_order").first.first.fetch("resource")

    escaped = Analysis.analyze(resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "owner" }, { op: "capture", name: "owner" }, { op: "scope_exit" }
    ] }])
    assert_equal "REFUTED", escaped.fetch("status")
    assert_includes escaped.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_ESCAPE"

    returned = Analysis.analyze(resource_paths: [{ outcome: "return", events: [
      { op: "acquire", name: "owner" }, { op: "return_owned", name: "owner" }, { op: "scope_exit" }
    ] }])
    assert_equal "TESTED", returned.fetch("status")
  end

  def test_unknown_exit_kind_cannot_claim_cleanup_coverage
    report = Analysis.analyze(resource_paths: [{ outcome: "yielded", events: [
      { op: "acquire", name: "owner" }, { op: "errdefer", name: "owner" }, { op: "scope_exit" }
    ] }])
    assert_equal "UNKNOWN", report.fetch("status")
    assert_includes report.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_OUTCOME_UNKNOWN"
  end

  def test_deferred_resource_allows_borrow_but_not_consuming_use
    borrowed = Analysis.analyze(resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "owner" }, { op: "defer", name: "owner" },
      { op: "borrow", name: "owner" }, { op: "scope_exit" }
    ] }])
    assert_equal "TESTED", borrowed.fetch("status")

    used = Analysis.analyze(resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "owner" }, { op: "defer", name: "owner" },
      { op: "use", name: "owner" }, { op: "scope_exit" }
    ] }])
    assert_equal "REFUTED", used.fetch("status")
    assert_includes used.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_USE_AFTER_DEFER"
  end

  def test_nonlocal_break_and_return_run_reverse_cleanup_and_preserve_primary_error
    events = []
    scope = Runtime::ResourceScope.new([
      { name: "App::A", needs: [], acquire: ->(_) { events << :acquire_a; :a },
        release: ->(_value) { events << :release_a } },
      { name: "App::B", needs: ["App::A"], acquire: ->(_) { events << :acquire_b; :b },
        release: ->(_value) { events << :release_b } }
    ])
    assert_equal :break_value, scope.run { break :break_value }
    assert_equal [:acquire_a, :acquire_b, :release_b, :release_a], events

    release_failures = []
    failing = Runtime::ResourceScope.new([
      { name: "App::A", needs: [], acquire: ->(_) { :a }, release: ->(_) { release_failures << "A"; raise "release A" } },
      { name: "App::B", needs: ["App::A"], acquire: ->(_) { :b }, release: ->(_) { release_failures << "B"; raise "release B" } }
    ])
    primary = assert_raises(RuntimeError) { failing.run { raise "body failure" } }
    assert_equal "body failure", primary.message
    assert_equal ["B", "A"], release_failures
    assert_equal %w[App::B App::A], failing.release_errors_for(primary).map { |item| item.fetch("name") }

    all_failures = assert_raises(Runtime::ResourceReleaseError) do
      failing.run { :normal }
    end
    assert_equal %w[App::B App::A], all_failures.failures.map { |item| item.fetch("name") }
    assert_equal "release B", all_failures.primary_error.message
    assert_same all_failures.primary_error, all_failures.cause
  end

  def test_nonlocal_return_and_next_run_cleanup
    returns = []
    return_scope = Runtime::ResourceScope.new([
      { name: "App::Return", needs: [], acquire: ->(_) { :resource },
        release: ->(_) { returns << :released } }
    ])
    assert_equal :returned, return_from_scope(return_scope)
    assert_equal [:released], returns

    nexts = []
    next_scope = Runtime::ResourceScope.new([
      { name: "App::Next", needs: [], acquire: ->(_) { :resource },
        release: ->(_) { nexts << :released } }
    ])
    result = next_scope.run { next :next_value }
    assert_equal :next_value, result
    assert_equal [:released], nexts
  end

  def test_nested_scopes_release_inside_out_and_keep_body_error_primary
    events = []
    outer = Runtime::ResourceScope.new([
      { name: "App::Outer", needs: [], acquire: ->(_) { :outer },
        release: ->(_) { events << :release_outer; raise "outer cleanup" } }
    ])
    inner = Runtime::ResourceScope.new([
      { name: "App::Inner", needs: [], acquire: ->(_) { :inner },
        release: ->(_) { events << :release_inner; raise "inner cleanup" } }
    ])

    error = assert_raises(RuntimeError) do
      outer.run { inner.run { raise "body failure" } }
    end

    assert_equal "body failure", error.message
    assert_equal [:release_inner, :release_outer], events
    assert_equal ["inner cleanup", "outer cleanup"], outer.release_errors_for(error).map { |item| item.fetch("message") }
  end

  def test_system_exit_is_not_replaced_by_ordinary_cleanup_failures
    events = []
    scope = Runtime::ResourceScope.new([
      { name: "App::A", needs: [], acquire: ->(_) { :a },
        release: ->(_) { events << :release_a; raise "cleanup A" } },
      { name: "App::B", needs: ["App::A"], acquire: ->(_) { :b },
        release: ->(_) { events << :release_b; raise "cleanup B" } }
    ])

    exit_error = assert_raises(SystemExit) do
      scope.run { raise SystemExit.new(17, "stop requested") }
    end
    assert_equal 17, exit_error.status
    assert_equal "stop requested", exit_error.message
    assert_equal [:release_b, :release_a], events
    assert_equal %w[App::B App::A], scope.release_errors_for(exit_error).map { |item| item.fetch("name") }
  end

  def test_fatal_cleanup_exit_propagates_and_keeps_body_failure_as_cause
    events = []
    scope = Runtime::ResourceScope.new([
      { name: "App::A", needs: [], acquire: ->(_) { :a },
        release: ->(_) { events << :release_a } },
      { name: "App::B", needs: ["App::A"], acquire: ->(_) { :b },
        release: ->(_) { events << :release_b; raise SystemExit.new(23, "cleanup exit") } }
    ])

    fatal = assert_raises(SystemExit) { scope.run { raise "body failure" } }
    assert_equal 23, fatal.status
    assert_equal "cleanup exit", fatal.message
    assert_equal "body failure", fatal.cause.message
    assert_equal [:release_b], events
  end

  def test_cleanup_failure_is_not_mistaken_for_a_callers_active_exception
    scope = Runtime::ResourceScope.new([
      { name: "App::Cleanup", needs: [], acquire: ->(_) { :resource },
        release: ->(_) { raise "cleanup failure" } }
    ])

    begin
      raise "outer handled error"
    rescue RuntimeError => outer
      cleanup = assert_raises(Runtime::ResourceReleaseError) { scope.run { :normal } }
      assert_equal "outer handled error", outer.message
      assert_equal "cleanup failure", cleanup.primary_error.message
    end
  end

  def test_nested_cleanup_evidence_survives_gc_for_frozen_errors_without_cross_talk_or_leaks
    inner_scope = Runtime::ResourceScope.new([])
    outer_scope = Runtime::ResourceScope.new([])
    unrelated_scope = Runtime::ResourceScope.new([])
    equal_error_class = Class.new(RuntimeError) do
      def eql?(other)
        other.instance_of?(self.class) && other.message == message
      end

      def hash = message.hash
    end
    primary = equal_error_class.new("same message").freeze
    unrelated = equal_error_class.new("same message").freeze
    refute_same primary, unrelated
    assert primary.eql?(unrelated)

    inner_scope.send(:record_release_errors, primary, [release_failure("Inner")])
    unrelated_scope.send(:record_release_errors, unrelated, [release_failure("Unrelated")])
    GC.start(full_mark: true, immediate_sweep: true)
    outer_scope.send(:record_release_errors, primary, [release_failure("Outer")])
    GC.start(full_mark: true, immediate_sweep: true)

    assert_equal %w[Inner Outer], outer_scope.release_errors_for(primary).map { |item| item.fetch("name") }
    assert_equal ["Unrelated"], unrelated_scope.release_errors_for(unrelated).map { |item| item.fetch("name") }

    weak_error, weak_details = record_temporary_cleanup_error(Runtime::ResourceScope.new([]))
    GC.start(full_mark: true, immediate_sweep: true)
    GC.start(full_mark: true, immediate_sweep: true)
    assert_raises(WeakRef::RefError) { weak_error.__getobj__ }
    assert_raises(WeakRef::RefError) { weak_details.__getobj__ }

    frozen_error, frozen_details = record_temporary_cleanup_error(Runtime::ResourceScope.new([]), frozen: true)
    GC.start(full_mark: true, immediate_sweep: true)
    assert_raises(WeakRef::RefError) { frozen_error.__getobj__ }
    assert_equal "Temporary", frozen_details.__getobj__.first.fetch("name")
    outer_scope.release_errors_for(primary)
    GC.start(full_mark: true, immediate_sweep: true)
    assert_raises(WeakRef::RefError) { frozen_details.__getobj__ }
  end

  private

  def release_failure(name)
    { "name" => name, "class" => "RuntimeError", "message" => name, "exception" => RuntimeError.new(name) }
  end

  def record_temporary_cleanup_error(scope, frozen: false)
    error = RuntimeError.new("temporary")
    error.freeze if frozen
    scope.send(:record_release_errors, error, [release_failure("Temporary")])
    [WeakRef.new(error), WeakRef.new(scope.release_errors_for(error))]
  end

  def return_from_scope(scope)
    scope.run { return :returned }
    :unreachable
  end
end
