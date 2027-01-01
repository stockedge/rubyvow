# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "fileutils"
require_relative "../../lib/rubyvow/analysis/provenance_bound_synthesis"

class T36ProvenanceBoundSynthesisTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)

  def setup
    @runner = RubyVow::Analysis::ProvenanceBoundSynthesis.new(root: ROOT,
      z3_path: ENV["RUBYVOW_Z3"], gem_home: ENV["RUBYVOW_T36_GEM_HOME"])
  end

  def test_binds_real_rspec_rbs_schema_trace_and_contract_reruns_but_never_accepts
    skip "set RUBYVOW_Z3 and RUBYVOW_T36_GEM_HOME for the pinned RSpec/solver replay" unless
      ENV["RUBYVOW_Z3"] && File.file?(ENV["RUBYVOW_Z3"]) &&
      ENV["RUBYVOW_T36_GEM_HOME"] && File.directory?(ENV["RUBYVOW_T36_GEM_HOME"])

    first = @runner.propose
    assert_equal "PROPOSED_REPAIR", first.fetch("status"), first.inspect
    trace = JSON.parse(File.read(File.join(ROOT, RubyVow::Analysis::ProvenanceBoundSynthesis::TRACE_PATH)))
    examples = trace.fetch("truth_table").map do |row|
      { input: { same_tenant: row.fetch("same_tenant"), admin: row.fetch("admin"), owner: row.fetch("owner") },
        expected: row.fetch("allowed") }
    end
    source = File.read(File.join(ROOT, "test/fixtures/t12_rails_policy/app/policies/mutated_document_policy.rb"))
      .sub("class MutatedDocumentPolicy", "class DocumentPolicy")
    synth = RubyVow::Analysis::OfflineSynthesis.new
    deterministic = 2.times.map do
      synth.propose_boolean_repair(source: source,
        old_expression: "actor.admin || (actor.tenant_id == document.tenant_id && actor.id == document.owner_id)",
        examples: examples, max_candidates: RubyVow::Analysis::ProvenanceBoundSynthesis::BUDGET)
        .fetch(:candidate_expression)
    end
    assert_equal deterministic.first, deterministic.last
    assert_equal deterministic.first, first.fetch("candidate_expression")
    assert_equal false, first.fetch("approved")
    assert_equal false, first.fetch("diff_accepted")
    assert_equal "NOT_PROVED", first.fetch("proof_status")
    assert_equal "FAILED", first.dig("reruns", "mutated_source_rspec", "status")
    assert_equal 2, first.dig("reruns", "mutated_source_rspec", "failure_count")
    assert_equal "PASSED", first.dig("reruns", "candidate_source_rspec", "status")
    assert_equal 8, first.dig("reruns", "candidate_source_rspec", "example_count")
    assert_equal "3.13.7", first.dig("reruns", "candidate_source_rspec", "dependency_versions", "rspec-core")
    assert_equal "SMT_VALID", first.dig("reruns", "contract_obligations", 0, "status")
    assert_equal "PASSED", first.dig("reruns", "security_properties", "status")
    assert_equal "VALID", first.dig("provenance_checks", "rbs_validation_status")
    assert_equal true, first.dig("provenance_checks", "rspec_runtime_matches_lock")
    assert first.dig("provenance_checks", "rbs_runtime_matches_lock")
    assert first.dig("provenance_checks", "prism_runtime_matches_lock")
    assert_match(/\A[0-9a-f]{64}\z/, first.dig("provenance_checks", "candidate_workflow_sha256"))
    assert_equal "AMBIGUOUS_TIE_BROKEN_DETERMINISTICALLY",
      first.dig("determinism", "candidate_set_status")
  end

  def test_contradictory_trace_and_security_mutation_fail_closed
    trace_path = File.join(ROOT, RubyVow::Analysis::ProvenanceBoundSynthesis::TRACE_PATH)
    trace = JSON.parse(File.read(trace_path))
    trace.fetch("truth_table").find { |row| row.fetch("same_tenant") && row.fetch("admin") }["allowed"] = false
    assert_raises(ArgumentError) { @runner.send(:parse_trace, JSON.generate(trace)) }

    examples = [
      { input: { same_tenant: false, admin: true, owner: false }, expected: false },
      { input: { same_tenant: true, admin: false, owner: true }, expected: true }
    ]
    check = @runner.send(:replay_security_properties, "(admin || owner)", examples)
    assert_equal "FAILED", check.fetch("status")
    refute check.fetch("cross_tenant_denied")
  end

  def test_schema_mutation_is_rejected
    schema_path = File.join(ROOT, "test/fixtures/t12_rails_policy/db/migrate/20261230000000_create_policy_records.rb")
    source = File.read(schema_path).sub("table.boolean :admin, null: false, default: false", "table.string :admin, null: false")
    assert_raises(ArgumentError) { @runner.send(:validate_schema, source) }
  end

  def test_rbs_signature_mutation_is_rejected
    rbs_path = File.join(ROOT, "test/fixtures/t12_rails_policy/sig/document_policy.rbs")
    source = File.read(rbs_path).sub("_PolicyDocument document) -> bool", "_PolicyDocument document) -> Integer")
    require "rbs"
    lock = { "prism_version" => Prism::VERSION, "prism" => "#{Prism::VERSION}-#{Gem.loaded_specs.fetch('prism').platform}",
      "rbs" => RBS::VERSION }
    assert_raises(ArgumentError) { @runner.send(:parse_rbs, source, lock) }
  end

  def test_rbs_rejects_invalid_locked_versions_before_runtime_activation
    source = File.binread(File.join(ROOT, "test/fixtures/t12_rails_policy/sig/document_policy.rbs"))
    lock = { "prism_version" => "1.0.0'; raise 'injected' #", "rbs" => "4.1.3" }
    error = assert_raises(ArgumentError) { @runner.send(:parse_rbs, source, lock) }
    assert_match(/invalid Prism or RBS version/, error.message)
  end

  def test_contract_replay_rejects_a_solver_other_than_the_configured_runtime
    contract = File.binread(File.join(ROOT, "test/fixtures/t12_rails_policy/specs/document_policy.rbv"))
    weakened = contract.sub("ensures result == (same_tenant && (admin || owner))", "ensures true")
    error = assert_raises(ArgumentError) { @runner.send(:check_contract, weakened) }
    assert_match(/approved contract bytes changed/, error.message)

    Dir.mktmpdir("rubyvow-t36-solver") do |directory|
      supplied_solver = File.join(directory, "z3.exe")
      configured_solver = File.join(directory, "other-z3.exe")
      File.binwrite(supplied_solver, "not an executable")
      File.binwrite(configured_solver, "different executable")
      old_solver = ENV["RUBYVOW_Z3"]
      ENV["RUBYVOW_Z3"] = configured_solver
      runner = RubyVow::Analysis::ProvenanceBoundSynthesis.new(root: ROOT, z3_path: supplied_solver)

      error = assert_raises(ArgumentError) do
        runner.send(:check_contract, contract)
      end
      assert_match(/differs from the solver executable/, error.message)
    ensure
      old_solver ? ENV["RUBYVOW_Z3"] = old_solver : ENV.delete("RUBYVOW_Z3")
    end
  end

  def test_search_budget_exhaustion_remains_unknown
    synthesis = RubyVow::Analysis::OfflineSynthesis.new.propose_boolean_repair(
      source: "admin || active", old_expression: "admin || active",
      examples: [
        { input: { admin: false, active: false }, expected: false },
        { input: { admin: false, active: true }, expected: true },
        { input: { admin: true, active: false }, expected: true },
        { input: { admin: true, active: true }, expected: true }
      ], max_candidates: 1)
    assert_equal "UNKNOWN", synthesis.fetch(:status)
    assert_includes synthesis.fetch(:reason_codes), "REPAIR_SEARCH_LIMIT"
    refute synthesis.fetch(:approved)
  end
end
