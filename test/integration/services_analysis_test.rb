# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "pathname"
require_relative "../../lib/rubyvow/analysis/services"

class ServicesAnalysisTest < Minitest::Test
  A = RubyVow::Analysis::Services

  def service_manifest
    {
      services: [{ name: "App::Store", operations: {
        "put" => { requires: "key != nil", ensures: "result == true",
                   effects: { needs: [], reads: [], writes: ["records"], fails: [] } }
      } }],
      providers: [
        { name: "App::Store", needs: ["App::Database"], root: "rails_boot",
          effects: { needs: [], reads: [], writes: [], fails: [] },
          operations: { "put" => { requires: "key != nil", ensures: "result == true",
                                    effects: { needs: [], reads: [], writes: ["records"], fails: [] } } } },
        { name: "App::Database", needs: [], root: "rails_boot",
          effects: { needs: [], reads: [], writes: ["records"], fails: [] }, operations: {} }
      ],
      scopes: [{ bindings: [{ service: "App::Store" }],
                 allowed_roots: ["rails_boot"],
                 declared_effects: { needs: ["App::Database"], reads: [], writes: ["records"], fails: [] } }]
    }
  end

  def test_service_refinement_and_transitive_provider_effects_are_checked
    result = A.analyze(service_manifest)
    assert_equal "TESTED", result.fetch("status")
    assert result.fetch("obligations").all? { |obligation| obligation.fetch("status") == "TESTED" }
  end

  def test_indirect_undeclared_write_is_refuted_but_unknown_effect_is_unknown
    manifest = service_manifest
    manifest[:providers][1][:effects][:writes] = ["records", "audit"]
    assert_equal "REFUTED", A.analyze(manifest).fetch("status")

    manifest = service_manifest
    manifest[:providers][1][:effects][:unknown] = true
    assert_equal "UNKNOWN", A.analyze(manifest).fetch("status")
  end

  def test_provider_cycle_duplicate_binding_and_acquire_release_mismatch_are_rejected
    manifest = service_manifest
    manifest[:providers][0][:needs] = ["App::Database"]
    manifest[:providers][1][:needs] = ["App::Store"]
    manifest[:providers][0][:acquire] = true
    manifest[:scopes][0][:bindings] << { service: "App::Store" }
    result = A.analyze(manifest)
    assert_equal "REFUTED", result.fetch("status")
    codes = result.fetch("errors").map { |error| error.fetch("code") }
    assert_includes codes, "PROVIDER_CYCLE"
    assert_includes codes, "RESOURCE_PAIR"
    assert_includes codes, "PROVIDE_DUPLICATE"
  end

  def test_provider_order_is_stable_and_wrappers_require_declared_lifecycle_effects
    manifest = service_manifest
    manifest[:providers][0].merge!(wrapper: true, wrapper_for: "App::Database",
                                  acquire: true, release: true,
                                  acquire_effects: { needs: [], reads: [], writes: [], fails: [] },
                                  release_effects: { needs: [], reads: [], writes: [], fails: [] })
    result = A.analyze(manifest)
    assert_equal ["App::Database", "App::Store"], result.fetch("provider_order")

    manifest[:providers][0].delete(:release_effects)
    assert_equal "UNKNOWN", A.analyze(manifest).fetch("status")
  end

  def test_resource_paths_require_single_consumption_and_model_defer_exit
    good = { resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "db" }, { op: "defer", name: "db" }, { op: "borrow", name: "db" }, { op: "scope_exit" }
    ] }] }
    assert_equal "TESTED", A.analyze(good).fetch("status")

    consuming_after_defer = { resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "db" }, { op: "defer", name: "db" }, { op: "use", name: "db" }, { op: "scope_exit" }
    ] }] }
    rejected = A.analyze(consuming_after_defer)
    assert_equal "REFUTED", rejected.fetch("status")
    assert_includes rejected.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_USE_AFTER_DEFER"

    bad = { resource_paths: [{ events: [
      { op: "acquire", name: "db" }, { op: "release", name: "db" }, { op: "release", name: "db" }, { op: "scope_exit" }
    ] }] }
    result = A.analyze(bad)
    assert_equal "REFUTED", result.fetch("status")
    assert_includes result.fetch("errors").map { |error| error.fetch("code") }, "RESOURCE_DOUBLE_CONSUME"
  end

  def test_move_transfers_obligation_and_errdefer_does_not_consume_on_success
    moved = { resource_paths: [{ events: [
      { op: "acquire", name: "a" }, { op: "move", name: "a", target: "b" }, { op: "release", name: "b" }, { op: "scope_exit" }
    ] }] }
    assert_equal "TESTED", A.analyze(moved).fetch("status")

    moved_with_defer = { resource_paths: [{ events: [
      { op: "acquire", name: "a" }, { op: "defer", name: "a" },
      { op: "move", name: "a", target: "b" }, { op: "scope_exit" }
    ] }] }
    assert_equal "TESTED", A.analyze(moved_with_defer).fetch("status")

    errdefer = { resource_paths: [{ outcome: "normal", events: [
      { op: "acquire", name: "a" }, { op: "errdefer", name: "a" }, { op: "scope_exit" }
    ] }] }
    assert_equal "REFUTED", A.analyze(errdefer).fetch("status")
  end

  def test_task_scope_detects_double_await_escape_and_unjoined_handles
    valid = { task_scopes: [{ limit: 2, events: [
      { op: "fork", task: "a" }, { op: "fork", task: "b" }, { op: "await", task: "a" },
      { op: "join", task: "b" }, { op: "scope_exit" }
    ] }] }
    assert_equal "TESTED", A.analyze(valid).fetch("status")

    invalid = { task_scopes: [{ limit: 1, events: [
      { op: "fork", task: "a", escapes: true }, { op: "fork", task: "b" },
      { op: "await", task: "a" }, { op: "await", task: "a" }, { op: "scope_exit" }
    ] }] }
    result = A.analyze(invalid)
    assert_equal "REFUTED", result.fetch("status")
    codes = result.fetch("errors").map { |error| error.fetch("code") }
    assert_includes codes, "TASK_LIMIT"
    assert_includes codes, "TASK_ESCAPE"
    assert_includes codes, "TASK_AWAIT"
  end

  def test_negative_json_fixtures_remain_refuted
    fixture_dir = Pathname(__dir__).join("../fixtures/services_analysis")
    fixture_dir.glob("*.json").sort.each do |path|
      result = A.analyze(JSON.parse(path.read))
      assert_equal "REFUTED", result.fetch("status"), path.basename.to_s
    end
  end
end
