# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "rubyvow/evidence_checker"
require "rubyvow/dependency_closure"

class EvidenceCheckerTimeoutTest < Minitest::Test
  Runner = RubyVow::Verification::ProcessRunner
  Status = Struct.new(:ok) { def success? = ok }

  def test_explicit_lean_budget_gives_isolated_child_time_to_finish
    observed = []
    with_env("RUBYVOW_LEAN_TIMEOUT_SECONDS" => "93") do
      with_runner(->(argv, input:, timeout_seconds:, env:) do
        observed << { argv: argv, input: input, timeout: timeout_seconds, env: env }
        { out: JSON.generate("valid" => true, "errors" => []), err: "C:/private/lean.exe",
          status: Status.new(true), timeout: false }
      end) do
        original = { "target" => ["A#b"], "candidate" => { "pin" => "fixed" }, "require_full_k" => false }
        result = RubyVow::EvidenceChecker.verify_isolated("input.rbv", original)
        assert result.fetch(:valid)
        required = RubyVow::EvidenceChecker.verify_isolated("input.rbv", original, require_full_k: true)
        assert required.fetch(:valid)
        assert_equal 123, result.fetch(:timeout_budget_seconds)
        assert_equal 93, result.fetch(:lean_timeout_seconds)
        assert_equal "explicit_lean_plus_grace", result.fetch(:timeout_source)
        assert_equal "93", observed.first.fetch(:env).fetch("RUBYVOW_LEAN_TIMEOUT_SECONDS")
        assert_equal 123, observed.first.fetch(:timeout)
        assert_equal File.expand_path("input.rbv"), observed.first.fetch(:argv).last
        envelopes = observed.map { |call| JSON.parse(call.fetch(:input)) }
        assert_equal 2, envelopes.length
        assert_equal original, envelopes[0].fetch("report")
        assert_equal false, envelopes[0].fetch("require_full_k")
        assert_equal original, envelopes[1].fetch("report")
        assert_equal true, envelopes[1].fetch("require_full_k"), "caller policy must override an untrusted report field"
        assert_equal({ "target" => ["A#b"], "candidate" => { "pin" => "fixed" }, "require_full_k" => false }, original)
      end
    end
  end

  def test_explicit_outer_test_timeout_is_retained_and_timeout_fails_closed
    with_env("RUBYVOW_LEAN_TIMEOUT_SECONDS" => "120") do
      with_runner(->(_argv, **_options) do
        { out: "", err: "C:/private/lean.exe", status: Status.new(false), timeout: true }
      end) do
        result = RubyVow::EvidenceChecker.verify_isolated("input.rbv", {}, timeout_seconds: 7)
        refute result.fetch(:valid)
        assert_equal 7, result.fetch(:timeout_budget_seconds)
        assert_equal 120, result.fetch(:lean_timeout_seconds)
        assert_includes result.fetch(:errors).join, "timed out"
        refute_includes result.fetch(:errors).join, "C:/private"
      end
    end
  end

  def test_unconfigured_isolated_timeout_keeps_thirty_second_default
    with_env("RUBYVOW_LEAN_TIMEOUT_SECONDS" => nil) do
      observed_timeout = nil
      with_runner(->(_argv, timeout_seconds:, **_options) do
        observed_timeout = timeout_seconds
        { out: JSON.generate("valid" => true, "errors" => []), err: "",
          status: Status.new(true), timeout: false }
      end) do
        result = RubyVow::EvidenceChecker.verify_isolated("input.rbv", {})
        assert result.fetch(:valid)
        assert_equal 30, observed_timeout
        assert_equal 30, result.fetch(:timeout_budget_seconds)
        assert_equal 90, result.fetch(:lean_timeout_seconds)
        assert_equal "default", result.fetch(:timeout_source)
      end
    end
  end

  def test_dependency_bridge_uses_trusted_budget_not_candidate_timeout
    observed = []
    coverage = { "schema" => 1 }
    evidence = {
      "translation_source_ruby" => "def self.run; 1; end", "emitted_ruby" => "def self.run; 1; end",
      "emitted_target" => { "class_name" => "A", "method_name" => "run", "singleton" => true },
      "translation_node_certificate" => [{ "path" => [] }],
      "translation_coverage_certificate" => coverage,
      "translation_coverage_certificate_digest" => Digest::SHA256.hexdigest(JSON.generate(coverage)),
      "source_k_tree" => [], "reparsed_ir_tree" => [], "lean_timeout_seconds" => 600
    }
    checks = [{ "target" => "A.run", "obligations" => [{ "evidence" => evidence }] }]
    bridge = RubyVow::Verification::PrismBridge
    original = bridge.method(:check_artifacts)
    bridge.define_singleton_method(:check_artifacts) do |**kwargs|
      observed << kwargs.fetch(:timeout_seconds)
      { status: "KERNEL_CHECKED", valid: true, candidate_only: true, promotion_eligible: false }
    end
    begin
      RubyVow::DependencyClosure.verify_translation_bridges(checks, timeout_seconds: 90)
      RubyVow::DependencyClosure.verify_translation_bridges(checks, timeout_seconds: 480)
    ensure
      bridge.define_singleton_method(:check_artifacts, original)
    end
    assert_equal [90, 480], observed
  end

  def test_dependency_bridge_defaults_to_local_ninety_second_budget
    with_env("RUBYVOW_LEAN_TIMEOUT_SECONDS" => nil) do
      assert_equal 90, RubyVow::DependencyClosure.trusted_lean_timeout(nil)
    end
    with_env("RUBYVOW_LEAN_TIMEOUT_SECONDS" => "600") do
      assert_equal 600, RubyVow::DependencyClosure.trusted_lean_timeout(nil)
      assert_equal 90, RubyVow::DependencyClosure.trusted_lean_timeout(90), "trusted explicit override takes precedence over local env"
      assert_equal :invalid, RubyVow::DependencyClosure.trusted_lean_timeout(89)
    end
  end

  def test_canonical_translation_replay_ignores_only_local_timeout_metadata
    old = [{ "obligations" => [{ "evidence" => { "emitted_ruby" => "def x; 1; end", "lean_timeout_seconds" => 600,
                                                  "lean_timeout_source" => "environment" } }] }]
    replayed = [{ "obligations" => [{ "evidence" => { "emitted_ruby" => "def x; 1; end", "lean_timeout_seconds" => 90,
                                                      "lean_timeout_source" => "explicit" } }] }]
    assert_empty RubyVow::DependencyClosure.translation_mismatch_paths(old, replayed)
    replayed.first.fetch("obligations").first.fetch("evidence")["emitted_ruby"] = "def x; 2; end"
    assert_equal ["[0].obligations[0].evidence.emitted_ruby"], RubyVow::DependencyClosure.translation_mismatch_paths(old, replayed)
    assert_equal ["lean_timeout_seconds"], RubyVow::DependencyClosure.translation_mismatch_paths(
      { "lean_timeout_seconds" => 90 }, { "lean_timeout_seconds" => 480 })
    assert_equal ["nullable"], RubyVow::DependencyClosure.translation_mismatch_paths(
      {}, { "nullable" => nil })
    assert_equal ["count"], RubyVow::DependencyClosure.translation_mismatch_paths(
      { "count" => 1 }, { "count" => 1.0 })
    assert_equal ["fake.evidence.lean_timeout_seconds"], RubyVow::DependencyClosure.translation_mismatch_paths(
      { "fake.evidence" => { "lean_timeout_seconds" => 90 } },
      { "fake.evidence" => { "lean_timeout_seconds" => 480 } })
  end

  def test_full_k_replay_comparison_ignores_only_local_proof_environment
    produced = { "proof_digest" => "stable", "proof_environment" => { "seconds" => 480, "source" => "environment", "engine" => "Lean" },
                 "methods" => [{ "target" => "A.run", "proof_digest" => "same",
                                 "proof_environment" => { "seconds" => 480, "source" => "environment", "engine" => "Lean" } }] }
    replayed = { "proof_digest" => "stable", "proof_environment" => { "seconds" => 90, "source" => "explicit", "engine" => "Lean" },
                 "methods" => [{ "target" => "A.run", "proof_digest" => "same",
                                 "proof_environment" => { "seconds" => 90, "source" => "explicit", "engine" => "Lean" } }] }
    assert_equal RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(produced)),
      RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(replayed))
    replayed.fetch("methods").first["proof_digest"] = "changed"
    refute_equal RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(produced)),
      RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(replayed))
    replayed.fetch("methods").first["proof_digest"] = "same"
    replayed.fetch("proof_environment")["engine"] = "OtherLean"
    refute_equal RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(produced)),
      RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(replayed))
    unexpected = { "certificate_payload" => { "proof_environment" => { "seconds" => 480 } } }
    altered = { "certificate_payload" => { "proof_environment" => { "seconds" => 90 } } }
    refute_equal RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(unexpected)),
      RubyVow::DependencyClosure.canonical_json(RubyVow::DependencyClosure.full_k_replay_value(altered))
  end

  def test_invalid_explicit_lean_budget_fails_before_spawning
    with_env("RUBYVOW_LEAN_TIMEOUT_SECONDS" => "89") do
      result = RubyVow::EvidenceChecker.verify_isolated("input.rbv", {})
      refute result.fetch(:valid)
      assert_equal "invalid", result.fetch(:timeout_source)
      assert_includes result.fetch(:errors).join, "invalid Lean timeout"
    end
  end

  def test_core_summary_records_only_local_budget_and_stays_nonpromoting
    summary = RubyVow::Core.send(:candidate_replay_summary,
      valid: true, errors: [], timeout_budget_seconds: 123, lean_timeout_seconds: 93,
      timeout_source: "explicit_lean_plus_grace", promotion_eligible: true)
    assert_equal "CANDIDATE_REPLAYED", summary.fetch(:status)
    assert_equal 123, summary.fetch(:timeout_budget_seconds)
    assert_equal 93, summary.fetch(:lean_timeout_seconds)
    assert_equal "explicit_lean_plus_grace", summary.fetch(:timeout_source)
    refute summary.key?(:promotion_eligible)

    rejected = RubyVow::Core.send(:candidate_replay_summary,
      valid: false, errors: ["ISOLATED_CHECKER_FAILURE:independent checker timed out"],
      timeout_budget_seconds: 999, lean_timeout_seconds: "600", timeout_source: "caller_claim")
    assert_equal "CANDIDATE_REJECTED", rejected.fetch(:status)
    refute rejected.fetch(:valid)
    refute rejected.key?(:timeout_budget_seconds)
    refute rejected.key?(:lean_timeout_seconds)
    refute rejected.key?(:timeout_source)
    refute rejected.key?(:promotion_eligible)
  end

  private

  def with_runner(implementation)
    singleton = Runner.singleton_class
    original = singleton.instance_method(:run)
    singleton.define_method(:run, &implementation)
    yield
  ensure
    singleton.define_method(:run, original)
  end

  def with_env(values)
    previous = values.to_h { |key, _| [key, ENV[key]] }
    values.each { |key, value| ENV[key] = value }
    yield
  ensure
    previous.each { |key, value| value.nil? ? ENV.delete(key) : ENV[key] = value }
  end
end
