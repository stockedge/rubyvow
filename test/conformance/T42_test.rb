# frozen_string_literal: true

require "minitest/autorun"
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
  end
end
