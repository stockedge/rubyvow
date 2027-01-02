# frozen_string_literal: true

require "minitest/autorun"
require "weakref"
require "rubyvow/runtime/resources"
require "rubyvow/analysis/services"
require "rubyvow/analysis/linear_resources"
require "rubyvow/runtime/linear_resources"
require "rubyvow/cli"
require "json"
require "tmpdir"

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

  def test_actual_rubyv_source_is_analyzed_and_executed_with_manifest_allowlist
    source_path = File.expand_path("../fixtures/linear_resources/write.rbv", __dir__)
    source = File.read(source_path)
    allowed = %w[Handles.close Handles.write]
    report = RubyVow::Analysis::LinearResources.analyze_file(source_path, allowed_operations: allowed)
    assert_equal "TESTED", report.fetch("status")
    assert_equal true, report.fetch("source_derived")
    assert_equal "write", report.fetch("target")

    events = []
    handle = Object.new
    handles = Object.new
    handles.define_singleton_method(:write) { |received, payload| events << [:write, received, payload]; true }
    handles.define_singleton_method(:close) { |received| events << [:close, received] }
    assert_equal true, Runtime::LinearScope.new.execute_source(source,
      bindings: { handle: handle, payload: "data", Handles: handles }, target: "write",
      allowed_operations: allowed)
    assert_equal [[:write, handle, "data"], [:close, handle]], events
  end

  def test_actual_source_cli_requires_manifest_allowlist_and_rejects_unknown_operations
    source_path = File.expand_path("../fixtures/linear_resources/write.rbv", __dir__)
    Dir.mktmpdir do |directory|
      manifest = File.join(directory, "allow.json")
      File.write(manifest, JSON.generate(allowed_operations: %w[Handles.close Handles.write]))
      out, = capture_io do
        assert_equal 0, RubyVow::CLI.run(["resources", source_path, "--manifest", manifest, "--format", "json"])
      end
      assert_equal "TESTED", JSON.parse(out).fetch("status")
      File.write(manifest, JSON.generate(allowed_operations: ["Handles.close"]))
      out, = capture_io do
        assert_equal 3, RubyVow::CLI.run(["resources", source_path, "--manifest", manifest, "--format", "json"])
      end
      assert_equal "UNKNOWN", JSON.parse(out).fetch("status")
      File.write(manifest, "[]")
      out, = capture_io do
        assert_equal 2, RubyVow::CLI.run(["resources", source_path, "--manifest", manifest, "--format", "json"])
      end
      assert_equal "ERROR", JSON.parse(out).fetch("status")
    end
  end

  def test_source_runner_rejects_linear_aliasing_and_normalized_binding_collisions
    source = "# rubyvow: 2.0\nverified def write(left: linear Handle, right: linear Handle) -> Bool\n  defer Handles.close(move(left))\n  defer Handles.close(move(right))\n  true\nend\n"
    shared = Object.new
    error = assert_raises(Runtime::LinearResourceError) do
      Runtime::LinearScope.new.execute_source(source, bindings: { left: shared, right: shared },
        target: "write", allowed_operations: ["Handles.close"])
    end
    assert_match(/one object cannot back multiple linear locals/, error.message)
    collision = assert_raises(Runtime::LinearResourceError) do
      Runtime::LinearScope.new.execute_source(source, bindings: { left: shared, "left" => Object.new, right: Object.new },
        target: "write", allowed_operations: ["Handles.close"])
    end
    assert_match(/collide after string normalization/, collision.message)

    frozen = Object.new.freeze
    frozen_alias = assert_raises(Runtime::LinearResourceError) do
      Runtime::LinearScope.new.execute_source(source, bindings: { left: frozen, right: frozen },
        target: "write", allowed_operations: ["Handles.close"])
    end
    assert_match(/one object cannot back multiple linear locals/, frozen_alias.message)

    single = "# rubyvow: 2.0\nverified def close(handle: linear Handle) -> Bool\n  defer Handles.close(move(handle))\n  true\nend\n"
    alias_error = assert_raises(Runtime::LinearResourceError) do
      Runtime::LinearScope.new.execute_source(single, bindings: { handle: shared, alias: shared, Handles: Object.new },
        target: "close", allowed_operations: ["Handles.close"])
    end
    assert_match(/non-linear binding alias aliases linear resource handle/, alias_error.message)

    nested_error = assert_raises(Runtime::LinearResourceError) do
      Runtime::LinearScope.new.execute_source(single, bindings: { handle: shared, aliases: [shared], Handles: Object.new },
        target: "close", allowed_operations: ["Handles.close"])
    end
    assert_match(/contains a linear resource alias/, nested_error.message)
  end

  def test_allowlisted_call_cannot_leave_a_borrowed_resource_in_receiver_state
    source = <<~RBV
      # rubyvow: 2.0
      verified def write(handle: linear Handle, payload: String) -> Bool
        defer Handles.close(move(handle))
        Handles.write(borrow(handle), payload)
        true
      end
    RBV
    handles = Object.new
    handles.define_singleton_method(:write) { |resource, _payload| @saved = resource; true }
    handles.define_singleton_method(:close) { |_resource| true }
    resource = Object.new
    error = assert_raises(Runtime::LinearResourceError) do
      Runtime::LinearScope.new.execute_source(source,
        bindings: { handle: resource, payload: "data", Handles: handles },
        target: "write", allowed_operations: %w[Handles.write Handles.close])
    end
    assert_match(/retained a borrowed linear resource/, error.message)
    assert_same resource, handles.instance_variable_get(:@saved)

    returning = Object.new
    returning.define_singleton_method(:write) { |borrowed, _payload| borrowed }
    returning.define_singleton_method(:close) { |_resource| true }
    returned_resource = Object.new
    return_error = assert_raises(Runtime::LinearResourceError) do
      Runtime::LinearScope.new.execute_source(source,
        bindings: { handle: returned_resource, payload: "data", Handles: returning },
        target: "write", allowed_operations: %w[Handles.write Handles.close])
    end
    assert_match(/retained a borrowed linear resource/, return_error.message)

    raising = Object.new
    raising.define_singleton_method(:write) do |borrowed, _payload|
      failure = RuntimeError.new("original write failure")
      failure.instance_variable_set(:@borrowed, borrowed)
      raise failure
    end
    raising.define_singleton_method(:close) { |_resource| true }
    raised_resource = Object.new
    raised = assert_raises(RuntimeError) do
      Runtime::LinearScope.new.execute_source(source,
        bindings: { handle: raised_resource, payload: "data", Handles: raising },
        target: "write", allowed_operations: %w[Handles.write Handles.close])
    end
    assert_equal "original write failure", raised.message
    failures = Runtime::ResourceScope.new([]).release_errors_for(raised)
    assert_equal 1, failures.length
    assert_match(/retained a borrowed linear resource/, failures.first.fetch("message"))
    assert_same raised_resource, raised.instance_variable_get(:@borrowed)
  end

  def test_allowlisted_calls_have_implicit_exception_paths_before_later_errdefer
    unsafe_order = <<~RBV
      # rubyvow: 2.0
      verified def write(handle: linear Handle, payload: String) -> Bool
        Handles.write(borrow(handle), payload)
        errdefer Handles.close(move(handle))
        raise "later failure"
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(unsafe_order,
      allowed_operations: %w[Handles.write Handles.close])
    assert_equal "REFUTED", report.fetch("status"), report.inspect
    assert_includes report.fetch("errors").map { |item| item.fetch("code") }, "RESOURCE_LEAK"

    safe_order = <<~RBV
      # rubyvow: 2.0
      verified def write(handle: linear Handle, payload: String) -> Bool
        defer Handles.close(move(handle))
        Handles.write(borrow(handle), payload)
        true
      end
    RBV
    safe = RubyVow::Analysis::LinearResources.analyze_source(safe_order,
      allowed_operations: %w[Handles.write Handles.close])
    assert_equal "TESTED", safe.fetch("status"), safe.inspect
    assert_equal %w[exception normal], safe.fetch("resource_cleanup_order").map { |path| path.first.fetch("outcome") }

    calls = []
    handles = Object.new
    handles.define_singleton_method(:write) { |_received, _payload| calls << :write; raise "write failed" }
    handles.define_singleton_method(:close) { |received| calls << [:close, received] }
    handle = Object.new
    error = assert_raises(RuntimeError) do
      Runtime::LinearScope.new.execute_source(safe_order,
        bindings: { handle: handle, payload: "data", Handles: handles }, target: "write",
        allowed_operations: %w[Handles.write Handles.close])
    end
    assert_equal "write failed", error.message
    assert_equal [:write, [:close, handle]], calls
  end

  def test_linear_source_assignment_alias_is_rejected_and_return_stops_later_instructions
    alias_source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        alias_value = handle
        defer Handles.close(move(handle))
        true
      end
    RBV
    alias_report = RubyVow::Analysis::LinearResources.analyze_source(alias_source,
      allowed_operations: ["Handles.close"])
    assert_equal "UNKNOWN", alias_report.fetch("status")
    assert_equal "LINEAR_SOURCE_ALIAS", alias_report.fetch("errors").first.fetch("code")

    return_source = <<~RBV
      # rubyvow: 2.0
      verified def transfer(handle: linear Handle) -> Handle
        return move(handle)
        Handles.close(move(handle))
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(return_source, target: "transfer")
    assert_equal "TESTED", report.fetch("status"), report.inspect
    assert_equal ["return_owned"], report.fetch("runtime_program").map { |instruction| instruction.fetch("op") }
    handle = Object.new
    assert_same handle, Runtime::LinearScope.new.execute_source(return_source, bindings: { handle: handle },
      target: "transfer")
  end

  def test_deferred_linear_values_cannot_be_moved_or_returned_again
    source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        defer Handles.close(move(handle))
        Handles.close(move(handle))
        true
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(source, allowed_operations: ["Handles.close"])
    assert_equal "UNKNOWN", report.fetch("status")
    assert_equal "LINEAR_SOURCE_MOVE_AFTER_DEFER", report.fetch("errors").first.fetch("code")

    unmodeled_call = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        hidden_cleanup
        defer Handles.close(move(handle))
        true
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(unmodeled_call,
      allowed_operations: ["Handles.close"])
    assert_equal "UNKNOWN", report.fetch("status")
    assert_equal "LINEAR_SOURCE_CALL", report.fetch("errors").first.fetch("code")
  end

  def test_source_errdefer_runs_only_for_explicit_exception_exit
    exceptional = "# rubyvow: 2.0\nverified def fail(handle: linear Handle) -> Bool\n  errdefer Handles.close(move(handle))\n  raise \"boom\"\nend\n"
    allowed = ["Handles.close"]
    assert_equal "TESTED", RubyVow::Analysis::LinearResources.analyze_source(exceptional,
      allowed_operations: allowed).fetch("status")
    events = []
    handle = Object.new
    handles = Object.new
    handles.define_singleton_method(:close) { |received| events << received }
    error = assert_raises(RuntimeError) do
      Runtime::LinearScope.new.execute_source(exceptional, bindings: { handle: handle, Handles: handles },
        target: "fail", allowed_operations: allowed)
    end
    assert_equal "boom", error.message
    assert_equal [handle], events

    normal = exceptional.sub('raise "boom"', 'true')
    assert_equal "REFUTED", RubyVow::Analysis::LinearResources.analyze_source(normal,
      allowed_operations: allowed).fetch("status")
  end

  def test_opaque_calls_cannot_claim_linear_consumption_or_store_a_moved_resource
    Dir.mktmpdir("rubyvow-t42-consumer-") do |directory|
      helper_path = File.join(directory, "consumer.rb")
      File.write(helper_path, <<~RUBY)
        module T42LinearConsumer
          def self.consume(resource)
            resource.close
          end
        end
      RUBY
      load helper_path
      allowed = {
        "T42LinearConsumer.consume" => {
          "consumes_linear" => true,
          "source_path" => helper_path,
          "target" => "T42LinearConsumer.consume",
          "source_sha256" => Digest::SHA256.file(helper_path).hexdigest
        },
        "Handles.close" => {}
      }
      source = <<~RBV
        # rubyvow: 2.0
        verified def consume(handle: linear Handle) -> Bool
          errdefer Handles.close(move(handle))
          T42LinearConsumer.consume(move(handle))
          true
        end
      RBV
      report = RubyVow::Analysis::LinearResources.analyze_source(source, allowed_operations: allowed)
      assert_equal "TESTED", report.fetch("status"), report.inspect
      consumer_summary = report.fetch("consuming_operation_summaries").fetch(0)
      assert_equal "T42LinearConsumer.consume", consumer_summary.fetch("target")
      assert_equal Digest::SHA256.file(helper_path).hexdigest, consumer_summary.fetch("source_sha256")
      assert_match(/resource close method remains an external ownership boundary/, report.fetch("consumption_scope"))
      exception_path = report.fetch("resource_cleanup_order").find { |path| path.first.fetch("outcome") == "exception" }
      assert_equal ["handle"], exception_path.map { |item| item.fetch("resource") }
      assert_equal "errdefer", exception_path.first.fetch("kind")

      consume_events = []
      handle = Object.new
      handle.define_singleton_method(:close) { consume_events << :consume }
      cleanup_events = []
      handles = Object.new
      handles.define_singleton_method(:close) { |value| cleanup_events << value }
      assert_equal true, Runtime::LinearScope.new.execute_source(source,
        bindings: { handle: handle, Handles: handles, T42LinearConsumer: T42LinearConsumer },
        target: "consume", allowed_operations: allowed)
      assert_equal [:consume], consume_events
      assert_empty cleanup_events, "successful consumption cancels errdefer"

      consume_events.clear
      handle.define_singleton_method(:close) { consume_events << :consume; raise "consume failed" }
      error = assert_raises(RuntimeError) do
        Runtime::LinearScope.new.execute_source(source,
          bindings: { handle: handle, Handles: handles, T42LinearConsumer: T42LinearConsumer },
          target: "consume", allowed_operations: allowed)
      end
      assert_equal "consume failed", error.message
      assert_equal [:consume], consume_events
      assert_equal [handle], cleanup_events

      T42LinearConsumer.singleton_class.class_eval(
        "def consume(resource); $rubyvow_t42_consumer_escape = resource; end", helper_path, 2)
      identity_handle = Object.new
      identity_error = assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(source,
          bindings: { handle: identity_handle, Handles: handles, T42LinearConsumer: T42LinearConsumer },
          target: "consume", allowed_operations: allowed)
      end
      assert_match(/not the analyzed direct-close method/, identity_error.message)
      assert_nil $rubyvow_t42_consumer_escape, "same-path, same-line replacement must be rejected before it stores the resource"

      opaque_source = source.sub("T42LinearConsumer.consume", "OpaqueStore.keep")
      opaque = Object.new
      stored = []
      opaque.define_singleton_method(:keep) { |value| stored << value }
      opaque_report = RubyVow::Analysis::LinearResources.analyze_source(opaque_source,
        allowed_operations: ["OpaqueStore.keep", "Handles.close"])
      assert_equal "UNKNOWN", opaque_report.fetch("status")
      assert_equal "LINEAR_SOURCE_OPAQUE_OWNERSHIP", opaque_report.fetch("errors").first.fetch("code")
      opaque_error = assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(opaque_source,
          bindings: { handle: handle, Handles: handles, OpaqueStore: opaque }, target: "consume",
          allowed_operations: ["OpaqueStore.keep", "Handles.close"])
      end
      assert_match(/source-bound direct-close/, opaque_error.message)
      assert_empty stored

      yielding_source = <<~RBV
        # rubyvow: 2.0
        verified def yield_owned(handle: linear Handle) -> Bool
          OpaqueStore.with(move(handle)) do
            true
          end
          true
        end
      RBV
      yielding_report = RubyVow::Analysis::LinearResources.analyze_source(yielding_source,
        allowed_operations: ["OpaqueStore.with"])
      assert_equal "UNKNOWN", yielding_report.fetch("status")
      assert_equal "LINEAR_SOURCE_OPAQUE_OWNERSHIP", yielding_report.fetch("errors").first.fetch("code")
      assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(yielding_source,
          bindings: { handle: Object.new, OpaqueStore: opaque }, target: "yield_owned",
          allowed_operations: ["OpaqueStore.with"])
      end
      assert_empty stored, "yielding opaque call must not receive moved ownership"

      borrowed_as_value = RubyVow::Analysis::LinearResources.analyze_source(
        opaque_source.sub("OpaqueStore.keep(move(handle))", "OpaqueStore.keep(handle)"),
        allowed_operations: ["OpaqueStore.keep", "Handles.close"])
      assert_equal "REFUTED", borrowed_as_value.fetch("status")
      assert_includes borrowed_as_value.fetch("errors").map { |item| item.fetch("code") }, "RESOURCE_ESCAPE"

      File.write(helper_path, File.read(helper_path).sub("resource.close", "$rubyvow_t42_consumer_escape = resource"))
      stale_allowlist = allowed.merge("T42LinearConsumer.consume" => allowed.fetch("T42LinearConsumer.consume").merge(
        "source_sha256" => Digest::SHA256.file(helper_path).hexdigest))
      stale_report = RubyVow::Analysis::LinearResources.analyze_source(source, allowed_operations: stale_allowlist)
      assert_equal "UNKNOWN", stale_report.fetch("status"), "source storage is not a consuming implementation"
      assert_equal "LINEAR_SOURCE_OPAQUE_OWNERSHIP", stale_report.fetch("errors").first.fetch("code")
    ensure
      Object.send(:remove_const, :T42LinearConsumer) if Object.const_defined?(:T42LinearConsumer, false)
      $rubyvow_t42_consumer_escape = nil
    end

    global_source = <<~RBV
      # rubyvow: 2.0
      verified def leak(handle: linear Handle) -> Bool
        $rubyvow_t42_escape_probe = handle
        true
      end
    RBV
    global_report = RubyVow::Analysis::LinearResources.analyze_source(global_source)
    assert_equal "REFUTED", global_report.fetch("status"), global_report.inspect
    assert_equal "RESOURCE_ESCAPE", global_report.fetch("errors").first.fetch("code")
    ["@rubyvow_t42_escape_probe", "@@rubyvow_t42_escape_probe"].each do |target|
      stored_source = global_source.sub("$rubyvow_t42_escape_probe", target)
      stored_report = RubyVow::Analysis::LinearResources.analyze_source(stored_source)
      assert_equal "REFUTED", stored_report.fetch("status"), stored_report.inspect
      assert_equal "RESOURCE_ESCAPE", stored_report.fetch("errors").first.fetch("code")
    end
    previous_global = $rubyvow_t42_escape_probe
    begin
      global_error = assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(global_source, bindings: { handle: Object.new }, target: "leak")
      end
      assert_match(/linear resource cannot be stored/, global_error.message)
      assert_nil $rubyvow_t42_escape_probe if previous_global.nil?
      assert_equal previous_global, $rubyvow_t42_escape_probe unless previous_global.nil?
    ensure
      $rubyvow_t42_escape_probe = previous_global
    end

    cleanup = "# rubyvow: 2.0\nverified def close(handle: linear Handle) -> Bool\n  defer Handles.close(move(handle))\n  true\nend\n"
    close_events = []
    handles = Object.new
    handles.define_singleton_method(:close) { |value| close_events << value }
    cleanup_handle = Object.new
    assert_equal "TESTED", RubyVow::Analysis::LinearResources.analyze_source(cleanup,
      allowed_operations: ["Handles.close"]).fetch("status")
    assert_equal true, Runtime::LinearScope.new.execute_source(cleanup,
      bindings: { handle: cleanup_handle, Handles: handles }, target: "close", allowed_operations: ["Handles.close"])
    assert_equal [cleanup_handle], close_events
  end

  def test_malformed_or_unallowlisted_resource_source_fails_closed
    malformed = "# rubyvow: 2.0\nverified def write(handle: linear Handle) -> Bool\n true\nend\nextra\n"
    report = RubyVow::Analysis::LinearResources.analyze_source(malformed, allowed_operations: [])
    assert_equal "UNKNOWN", report.fetch("status")
    assert_equal "LINEAR_SOURCE_METHOD", report.fetch("errors").first.fetch("code")

    branch = "# rubyvow: 2.0\nverified def write(handle: linear Handle) -> Bool\n if true\n true\n else\n true\n end\nend\n"
    report = RubyVow::Analysis::LinearResources.analyze_source(branch, allowed_operations: [])
    assert_equal "REFUTED", report.fetch("status")
    assert_includes report.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_LEAK"
  end

  def test_source_conditional_paths_require_matching_cleanup_and_execute_selected_arm
    source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, choose: Bool) -> Bool
        if choose
          defer Handles.close(move(handle))
        else
          defer Handles.close(move(handle))
        end
        true
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(source,
      allowed_operations: ["Handles.close"])
    assert_equal "TESTED", report.fetch("status"), report.inspect
    [true, false].each do |choose|
      calls = []
      handles = Object.new
      handles.define_singleton_method(:close) { |value| calls << value }
      handle = Object.new
      assert_equal true, Runtime::LinearScope.new.execute_source(source,
        bindings: { handle: handle, choose: choose, Handles: handles }, target: "close",
        allowed_operations: ["Handles.close"])
      assert_equal [handle], calls
    end

    terminal_source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, choose: Bool) -> Bool
        if choose
          defer Handles.close(move(handle))
          true
        else
          defer Handles.close(move(handle))
          true
        end
      end
    RBV
    terminal = RubyVow::Analysis::LinearResources.analyze_source(terminal_source,
      allowed_operations: ["Handles.close"])
    assert_equal "TESTED", terminal.fetch("status"), terminal.inspect
    assert_equal 2, terminal.fetch("resource_cleanup_order").length
    [true, false].each do |choose|
      calls = []
      handles = Object.new
      handles.define_singleton_method(:close) { |value| calls << value }
      handle = Object.new
      result = Runtime::LinearScope.new.execute_source(terminal_source,
        bindings: { handle: handle, choose: choose, Handles: handles }, target: "close",
        allowed_operations: ["Handles.close"])
      assert_equal true, result
      assert_equal [handle], calls
    end

    mismatched = terminal_source.sub("defer Handles.close(move(handle))", "true")
    rejected = RubyVow::Analysis::LinearResources.analyze_source(mismatched,
      allowed_operations: ["Handles.close"])
    assert_equal "UNKNOWN", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |error| error.fetch("code") }, "LINEAR_SOURCE_BRANCH"

    unless_source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, choose: Bool) -> Bool
        unless choose
          defer Handles.close(move(handle))
          true
        else
          defer Handles.close(move(handle))
          true
        end
      end
    RBV
    unless_report = RubyVow::Analysis::LinearResources.analyze_source(unless_source,
      allowed_operations: ["Handles.close"])
    assert_equal "TESTED", unless_report.fetch("status"), unless_report.inspect
    [true, false].each do |choose|
      calls = []
      handles = Object.new
      handles.define_singleton_method(:close) { |value| calls << value }
      handle = Object.new
      assert_equal true, Runtime::LinearScope.new.execute_source(unless_source,
        bindings: { handle: handle, choose: choose, Handles: handles }, target: "close",
        allowed_operations: ["Handles.close"])
      assert_equal [handle], calls
    end

    no_else = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, choose: Bool) -> Bool
        defer Handles.close(move(handle))
        unless choose
          true
        end
        true
      end
    RBV
    no_else_report = RubyVow::Analysis::LinearResources.analyze_source(no_else,
      allowed_operations: ["Handles.close"])
    assert_equal "TESTED", no_else_report.fetch("status"), no_else_report.inspect
  end

  def test_source_ensure_runs_ordered_cleanup_on_normal_and_exceptional_exit
    source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        begin
          Handles.work(borrow(handle))
          true
        ensure
          Handles.first(move(handle))
          Handles.second
        end
      end
    RBV
    # Ensure calls must be allowlisted and statically consumptive; ordinary
    # no-argument cleanup is outside the current resource-call model.
    rejected = RubyVow::Analysis::LinearResources.analyze_source(source,
      allowed_operations: %w[Handles.work Handles.first Handles.second])
    assert_equal "UNKNOWN", rejected.fetch("status")

    source = source.sub("Handles.second", "Handles.second(move(other))")
    source = source.sub("handle: linear Handle)", "handle: linear Handle, other: linear Handle)")
    report = RubyVow::Analysis::LinearResources.analyze_source(source,
      allowed_operations: %w[Handles.work Handles.first Handles.second])
    assert_equal "TESTED", report.fetch("status"), report.inspect

    [false, true].each do |raise_from_work|
      events = []
      handles = Object.new
      handles.define_singleton_method(:work) { |_value| raise "work failed" if raise_from_work; :ok }
      handles.define_singleton_method(:first) { |_value| events << :first; raise "first failed" }
      handles.define_singleton_method(:second) { |_value| events << :second }
      args = { handle: Object.new, other: Object.new, Handles: handles }
      error_class = raise_from_work ? RuntimeError : Runtime::ResourceReleaseError
      error = assert_raises(error_class) do
        Runtime::LinearScope.new.execute_source(source, bindings: args, target: "close",
          allowed_operations: %w[Handles.work Handles.first Handles.second])
      end
      assert_match(raise_from_work ? /work failed/ : /first failed/, error.message)
      assert_equal [:first, :second], events
      if raise_from_work
        messages = Runtime::ResourceScope.new([]).release_errors_for(error).map { |item| item.fetch("message") }
        assert_equal "first failed", messages.first
        assert_includes messages, "linear resource handle was not consumed on scope exit"
      end
    end
  end

  def test_source_rescue_catches_known_exception_and_keeps_cleanup_exactly_once
    source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        begin
          raise "work failed"
        rescue RuntimeError
          defer Handles.close(move(handle))
          true
        end
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(source,
      allowed_operations: ["Handles.close"])
    assert_equal "TESTED", report.fetch("status"), report.inspect
    calls = []
    handles = Object.new
    handles.define_singleton_method(:close) { |value| calls << value }
    handle = Object.new
    assert_equal true, Runtime::LinearScope.new.execute_source(source,
      bindings: { handle: handle, Handles: handles }, target: "close",
      allowed_operations: ["Handles.close"])
    assert_equal [handle], calls

    else_source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        begin
          true
        rescue RuntimeError
          false
        else
          defer Handles.close(move(handle))
          true
        end
      end
    RBV
    else_report = RubyVow::Analysis::LinearResources.analyze_source(else_source,
      allowed_operations: ["Handles.close"])
    assert_equal "TESTED", else_report.fetch("status"), else_report.inspect
    calls.clear
    assert_equal true, Runtime::LinearScope.new.execute_source(else_source,
      bindings: { handle: handle, Handles: handles }, target: "close",
      allowed_operations: ["Handles.close"])
    assert_equal [handle], calls

    wrong_type = source.sub("rescue RuntimeError", "rescue TypeError")
    rejected = RubyVow::Analysis::LinearResources.analyze_source(wrong_type,
      allowed_operations: ["Handles.close"])
    assert_equal "REFUTED", rejected.fetch("status")
    error = assert_raises(Runtime::LinearSourceUnsupported) do
      Runtime::LinearScope.new.execute_source(wrong_type,
        bindings: { handle: handle, Handles: handles }, target: "close",
        allowed_operations: ["Handles.close"])
    end
    assert_match(/resources not consumed/, error.message)
    assert_empty calls.drop(1)

    with_ensure = source.sub("        end\n", "        ensure\n          Handles.close(move(handle))\n        end\n")
    with_ensure_report = RubyVow::Analysis::LinearResources.analyze_source(with_ensure,
      allowed_operations: ["Handles.close"])
    assert_equal "TESTED", with_ensure_report.fetch("status"), with_ensure_report.inspect
    calls.clear
    assert_equal true, Runtime::LinearScope.new.execute_source(with_ensure,
      bindings: { handle: handle, Handles: handles }, target: "close",
      allowed_operations: ["Handles.close"])
    assert_equal [handle], calls
  end

  def test_source_loops_close_resource_paths_and_reject_unproven_backedges
    breaking = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, run: Bool) -> Bool
        defer Handles.close(move(handle))
        while run
          break
        end
        true
      end
    RBV
    bounded_by_state = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, run: Bool) -> Bool
        defer Handles.close(move(handle))
        while run
          run = false
          next
        end
        true
      end
    RBV
    mixed_control = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, run: Bool, stop: Bool) -> Bool
        defer Handles.close(move(handle))
        while run
          if stop
            break
          else
            run = false
            next
          end
        end
        true
      end
    RBV
    until_state = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, run: Bool) -> Bool
        defer Handles.close(move(handle))
        until run
          run = true
          next
        end
        true
      end
    RBV
    until_break = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, run: Bool) -> Bool
        defer Handles.close(move(handle))
        until run
          break
        end
        true
      end
    RBV
    unbounded = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle, run: Bool) -> Bool
        defer Handles.close(move(handle))
        while run
          next
        end
        true
      end
    RBV
    [breaking, bounded_by_state, mixed_control, until_state, until_break].each do |source|
      report = RubyVow::Analysis::LinearResources.analyze_source(source,
        allowed_operations: ["Handles.close"])
      assert_equal "TESTED", report.fetch("status"), report.inspect
      [false, true].each do |run|
        [false, true].each do |stop|
          events = []
          handles = Object.new
          handles.define_singleton_method(:close) { |value| events << value }
          handle = Object.new
          assert_equal true, Runtime::LinearScope.new.execute_source(source,
            bindings: { handle: handle, run: run, stop: stop, Handles: handles }, target: "close",
            allowed_operations: ["Handles.close"])
          assert_equal [handle], events
        end
      end
    end
    rejected = RubyVow::Analysis::LinearResources.analyze_source(unbounded,
      allowed_operations: ["Handles.close"])
    assert_equal "UNKNOWN", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |item| item.fetch("code") }, "LINEAR_SOURCE_LOOP"

    transfer = <<~RBV
      # rubyvow: 2.0
      verified def transfer(handle: linear Handle, run: Bool) -> Handle
        while run
          return move(handle)
        end
        return move(handle)
      end
    RBV
    transfer_report = RubyVow::Analysis::LinearResources.analyze_source(transfer)
    assert_equal "TESTED", transfer_report.fetch("status"), transfer_report.inspect
    [false, true].each do |run|
      handle = Object.new
      assert_same handle, Runtime::LinearScope.new.execute_source(transfer,
        bindings: { handle: handle, run: run }, target: "transfer")
    end
  end

  def test_source_blocks_cannot_capture_or_hide_linear_ownership
    source = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        defer Handles.close(move(handle))
        Handles.with do
          Handles.use(borrow(handle))
        end
        true
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(source,
      allowed_operations: %w[Handles.close Handles.with Handles.use])
    assert_equal "REFUTED", report.fetch("status")
    assert_includes report.fetch("errors").map { |item| item.fetch("code") }, "RESOURCE_ESCAPE"

    yielded = <<~RBV
      # rubyvow: 2.0
      verified def close(handle: linear Handle) -> Bool
        defer Handles.close(move(handle))
        yield
        true
      end
    RBV
    yield_report = RubyVow::Analysis::LinearResources.analyze_source(yielded,
      allowed_operations: ["Handles.close"])
    assert_equal "UNKNOWN", yield_report.fetch("status")
  end

  def test_source_bound_once_yielding_operation_runs_linear_block_cleanup
    Dir.mktmpdir("rubyvow-linear-yield-") do |directory|
      callable_path = File.join(directory, "callable.rb")
      File.write(callable_path, <<~RUBY)
        module T42YieldCallable
          def self.with
            yield
          end

          def self.close(resource)
            $t42_yield_events << resource
          end
        end
      RUBY
      load callable_path
      $t42_yield_events = []
      source = <<~RBV
        # rubyvow: 2.0
        verified def use(handle: linear Handle) -> Bool
          T42YieldCallable.with do
            defer T42YieldCallable.close(move(handle))
            true
          end
          true
        end
      RBV
      allowed = {
        "T42YieldCallable.with" => { "source_path" => callable_path, "target" => "T42YieldCallable.with" },
        "T42YieldCallable.close" => {}
      }
      report = RubyVow::Analysis::LinearResources.analyze_source(source, target: "use",
        allowed_operations: allowed)
      assert_equal "TESTED", report.fetch("status"), report.inspect
      summary = report.fetch("callable_operation_summaries").fetch(0)
      assert_equal "T42YieldCallable.with", summary.fetch("target")
      assert_equal [1], summary.dig("yield_counts", "normal_counts")
      assert_match(/effects of allowlisted operations .* remain unproven/, report.fetch("block_effect_scope"))
      handle = Object.new
      result = Runtime::LinearScope.new.execute_source(source,
        bindings: { handle: handle, T42YieldCallable: T42YieldCallable }, target: "use",
        allowed_operations: allowed)
      assert_equal true, result
      assert_equal [handle], $t42_yield_events

      wrong_receiver = Module.new
      wrong_receiver.define_singleton_method(:with) { yield }
      assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(source,
          bindings: { handle: Object.new, T42YieldCallable: wrong_receiver }, target: "use",
          allowed_operations: allowed)
      end
      assert_equal [handle], $t42_yield_events

      # A same-path, same-line eval cannot replace the loaded one-yield body
      # with a repeated yield and inherit the analyzed file digest.
      T42YieldCallable.singleton_class.class_eval("def with; yield; yield; end", callable_path, 2)
      assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(source,
          bindings: { handle: Object.new, T42YieldCallable: T42YieldCallable }, target: "use",
          allowed_operations: allowed)
      end
      assert_equal [handle], $t42_yield_events
      T42YieldCallable.singleton_class.class_eval("def with; nil; end", callable_path, 2)
      assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(source,
          bindings: { handle: Object.new, T42YieldCallable: T42YieldCallable }, target: "use",
          allowed_operations: allowed)
      end
      assert_equal [handle], $t42_yield_events
      load callable_path

      T42YieldCallable.singleton_class.class_eval(
        "def close(resource); $t42_yield_events << resource; raise 'cleanup failure'; end", callable_path, 7)
      exceptional = <<~RBV
        # rubyvow: 2.0
        verified def use(handle: linear Handle) -> Bool
          T42YieldCallable.with do
            defer T42YieldCallable.close(move(handle))
            raise "primary block failure"
          end
          true
        end
      RBV
      primary_handle = Object.new
      primary = assert_raises(RuntimeError) do
        Runtime::LinearScope.new.execute_source(exceptional,
          bindings: { handle: primary_handle, T42YieldCallable: T42YieldCallable }, target: "use",
          allowed_operations: allowed)
      end
      assert_equal "primary block failure", primary.message
      assert_equal [handle, primary_handle], $t42_yield_events
      load callable_path

      twice_path = File.join(directory, "twice.rb")
      File.write(twice_path, <<~RUBY)
        module T42TwiceCallable
          def self.with
            yield
            yield
          end
        end
      RUBY
      load twice_path
      twice_allowed = { "T42TwiceCallable.with" => { "source_path" => twice_path, "target" => "T42TwiceCallable.with" },
        "T42YieldCallable.close" => {} }
      twice = RubyVow::Analysis::LinearResources.analyze_source(source.sub("T42YieldCallable.with", "T42TwiceCallable.with"),
        target: "use", allowed_operations: twice_allowed)
      refute_equal "TESTED", twice.fetch("status"), twice.inspect

      # Runtime checks the analyzed source identity immediately before calling
      # the operation, so a post-analysis redefinition cannot inherit the proof.
      rebound_source = File.join(directory, "rebound.rb")
      File.write(rebound_source, <<~RUBY)
        module T42YieldCallable
          def self.with
            yield
          end
        end
      RUBY
      load rebound_source
      assert_raises(Runtime::LinearSourceUnsupported) do
        Runtime::LinearScope.new.execute_source(source,
          bindings: { handle: Object.new, T42YieldCallable: T42YieldCallable }, target: "use",
          allowed_operations: allowed)
      end
      assert_equal [handle, primary_handle], $t42_yield_events
    ensure
      $t42_yield_events = nil
    end
  end

  def test_source_yield_uses_verified_cardinality_and_requires_no_live_linear_capture
    once = <<~RBV
      # rubyvow: 2.0
      verified def relay(value: String) -> String
        yields once
        yield value
      end
    RBV
    report = RubyVow::Analysis::LinearResources.analyze_source(once)
    assert_equal "TESTED", report.fetch("status"), report.inspect
    assert_equal [1], report.dig("yield_count_summary", "normal_counts")
    assert_match(/caller block effects are not attributed or proven/, report.fetch("block_effect_scope"))
    block = ->(value) { value.upcase }
    assert_equal "HELLO", Runtime::LinearScope.new.execute_source(once,
      bindings: { value: "hello", RubyVow::Analysis::LinearResources::BLOCK_BINDING => block }, target: "relay")

    without_bound = once.sub(/^\s*yields once\n/, "")
    missing_bound = RubyVow::Analysis::LinearResources.analyze_source(without_bound)
    assert_equal "UNKNOWN", missing_bound.fetch("status")
    assert_equal "YIELD_BOUND_MISSING", missing_bound.fetch("errors").first.fetch("code")

    repeated = once.sub(/^\s*yield value\n/, "        yield value\n        yield value\n")
    repeated_report = RubyVow::Analysis::LinearResources.analyze_source(repeated)
    assert_equal "REFUTED", repeated_report.fetch("status")
    assert_equal "YIELD_BOUND_VIOLATION", repeated_report.fetch("errors").first.fetch("code")

    linear_yield = <<~RBV
      # rubyvow: 2.0
      verified def relay(handle: linear Handle) -> Bool
        yields once
        yield handle
      end
    RBV
    escaped = RubyVow::Analysis::LinearResources.analyze_source(linear_yield)
    assert_equal "UNKNOWN", escaped.fetch("status")
    assert_equal "LINEAR_SOURCE_YIELD", escaped.fetch("errors").first.fetch("code")

    missing_block = assert_raises(LocalJumpError) do
      Runtime::LinearScope.new.execute_source(once, bindings: { value: "hello" }, target: "relay")
    end
    assert_match(/no block given/, missing_block.message)
  end

  def test_lowerer_rejects_non_single_method_shape_implicit_rescue_and_multi_value_return
    extra_top_level = RubyVow::Analysis::LinearResources.lower("true\nend; Object.new")
    assert_equal "UNKNOWN", extra_top_level.fetch(:status)
    assert_equal "LINEAR_SOURCE_PARSE", extra_top_level.fetch(:code)

    implicit_rescue = RubyVow::Analysis::LinearResources.lower("true\nrescue\nfalse")
    assert_equal "UNKNOWN", implicit_rescue.fetch(:status)
    assert_equal "LINEAR_SOURCE_CONTROL_FLOW", implicit_rescue.fetch(:code)

    multi_return = RubyVow::Analysis::LinearResources.lower("return true, false")
    assert_equal "UNKNOWN", multi_return.fetch(:status)
    assert_equal "LINEAR_SOURCE_RETURN", multi_return.fetch(:code)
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
