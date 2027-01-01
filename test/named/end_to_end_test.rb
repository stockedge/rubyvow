# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "open3"
require "rbconfig"
require "digest"
require "fileutils"
require "securerandom"
require "openssl"
require "stringio"
require_relative "../support/installed_rubyvow"
require_relative "../support/t40_repaired_policy_proof"
require_relative "../../lib/rubyvow/dependency_closure"
require_relative "../../lib/rubyvow/ir/expression"

class EndToEndInstalledGemTest < Minitest::Test
  include InstalledRubyVow
  include T40RepairedPolicyProof

  def test_final_scenario_candidates_run_from_installed_gem_and_never_promote_release_claims
    with_installed_rubyvow do |invoke, gem_root, initial_install_receipt|
      Dir.mktmpdir("rubyvow-final-e2e") do |root|
        initial_gem_tree_digest = installed_gem_tree_digest(gem_root)
        assert_match(/\A[0-9a-f]{64}\z/, initial_install_receipt.fetch("package_digest"))
        assert_match(/\A[0-9a-f]{64}\z/, initial_gem_tree_digest)
        assert_equal File.realpath(gem_root), initial_install_receipt.fetch("installed_gem_root")
        # A: the fixture producer's eight-case policy table is fixed, while
        # synthesis only sees a subset and cannot auto-approve its proposal.
        fixture_path = File.expand_path("../fixtures/document_policy_conformance.json", __dir__)
        policy_fixture = JSON.parse(File.read(fixture_path))
        truth_table = policy_fixture.fetch("truth_table")
        assert_equal 8, truth_table.length
        assert_equal 8, truth_table.map { |row| row.values_at("same_tenant", "admin", "owner") }.uniq.length
        truth_table.each do |row|
          expected = row.fetch("same_tenant") && (row.fetch("admin") || row.fetch("owner"))
          assert_equal expected, row.fetch("allowed")
        end
        synthesis = write_json(root, "permission-observations.json", {
          "examples" => [
            { "input" => { "same_tenant" => true, "admin" => false, "owner" => false }, "expected" => false },
            { "input" => { "same_tenant" => true, "admin" => true, "owner" => false }, "expected" => true }
          ], "max_candidates" => 200
        })
        output, error, process = invoke.call("synthesize", synthesis, "--format", "json")
        assert_includes [0, 3], process.exitstatus, error
        proposal = JSON.parse(output)
        assert_includes %w[UNIQUE_CANDIDATE AMBIGUOUS], proposal.fetch("status")
        refute proposal.fetch("approved")
        candidates_before = proposal.fetch("candidates")
        observed_inputs = [
          { "same_tenant" => true, "admin" => false, "owner" => false },
          { "same_tenant" => true, "admin" => true, "owner" => false }
        ]
        query_row = truth_table.find do |row|
          input = row.slice("same_tenant", "admin", "owner")
          next false if observed_inputs.include?(input)
          candidates_before.map { |candidate| RubyVow::IR::Expression.new(candidate).evaluate(input) }.uniq.length > 1
        end
        refute_nil query_row, "the pinned fixture must provide a query that separates current candidates"
        query_input = query_row.slice("same_tenant", "admin", "owner")
        query_response = query_row.fetch("allowed")
        narrowed = write_json(root, "permission-observations-narrowed.json", {
          "examples" => [
            { "input" => observed_inputs[0], "expected" => false },
            { "input" => observed_inputs[1], "expected" => true },
            { "input" => query_input, "expected" => query_response }
          ], "max_candidates" => 200
        })
        narrowed_output, narrowed_error, narrowed_process = invoke.call("synthesize", narrowed, "--format", "json")
        assert_includes [0, 3], narrowed_process.exitstatus, narrowed_error
        narrowed_proposal = JSON.parse(narrowed_output)
        candidates_after = narrowed_proposal.fetch("candidates")
        expected_after = candidates_before.select do |candidate|
          RubyVow::IR::Expression.new(candidate).evaluate(query_input) == query_response
        end
        assert_equal expected_after, candidates_after
        assert_operator candidates_after.length, :<, candidates_before.length
        candidate_narrowing = {
          "response_source" => "trusted_fixed_fixture",
          "fixture_sha256" => Digest::SHA256.file(fixture_path).hexdigest,
          "query_input" => query_input, "fixture_response" => query_response,
          "candidates_before" => candidates_before, "candidates_after" => candidates_after,
          "candidates_before_count" => candidates_before.length,
          "candidates_after_count" => candidates_after.length
        }

        # Repair a deliberately wrong permission expression from the complete
        # eight-row oracle. The installed gem proposes an in-memory candidate;
        # an independent Ruby process executes that candidate on every row.
        old_policy_expression = "admin || (same_tenant && owner)"
        policy_source = <<~RUBY
          class DocumentPolicy
            def self.allowed?(actor, document)
              same_tenant = actor.tenant_id == document.tenant_id
              admin = actor.admin
              owner = actor.id == document.owner_id
              #{old_policy_expression}
            end
          end
        RUBY
        original_policy_path = File.join(root, "document_policy.rb")
        File.write(original_policy_path, policy_source)
        repair_manifest = write_json(root, "permission-repair.json", {
          "source" => File.read(original_policy_path), "old_expression" => old_policy_expression,
          "max_candidates" => 20_000,
          "examples" => truth_table.map do |row|
            { "input" => row.slice("same_tenant", "admin", "owner"), "expected" => row.fetch("allowed") }
          end
        })
        repair_output, repair_error, repair_process = invoke.call("repair", repair_manifest, "--format", "json")
        assert_equal 3, repair_process.exitstatus, repair_error
        repair = JSON.parse(repair_output)
        assert_equal "PROPOSED_REPAIR", repair.fetch("status")
        assert_equal 8, repair.fetch("replayed_rows")
        assert_equal 8, repair.fetch("domain_size")
        refute repair.fetch("approved")
        assert_equal "NOT_PROVED", repair.fetch("proof_status")
        assert_includes repair.fetch("reason_codes"), "NO_APPROVAL"
        assert_equal policy_source, File.read(original_policy_path), "repair must not edit the original file"
        repaired_policy_path = File.join(root, "document_policy_repair_candidate.rb")
        File.write(repaired_policy_path, repair.fetch("repaired_source"))
        repaired_policy_proof = prove_repaired_policy_source(source_path: repaired_policy_path,
          fixture_path: fixture_path)
        assert_equal "PROVED", repaired_policy_proof.fetch("status"), repaired_policy_proof.inspect
        assert repaired_policy_proof.fetch("lean_checked")
        assert repaired_policy_proof.dig("admin_first_mutation", "lean_refutation_checked")
        assert_equal "NOT_PROVIDED", repaired_policy_proof.fetch("external_approval")
        protected_candidate_run = !ENV["RUBYVOW_T40_CANDIDATE_GEM"].to_s.empty?
        contract_approval = if protected_candidate_run
          { "status" => "NOT_PROVIDED", "production_approval" => false }
        else
          issue_test_only_contract_approval(source_path: repaired_policy_path, fixture_path: fixture_path)
        end
        assert_equal(protected_candidate_run ? "NOT_PROVIDED" : "TEST_ONLY_APPROVED", contract_approval.fetch("status"))
        assert_equal false, contract_approval.fetch("production_approval")
        assert contract_approval.fetch("negative_controls").values.all?, contract_approval.inspect unless protected_candidate_run
        repair_child = verify_repaired_policy(gem_root, repaired_policy_path, fixture_path,
          repair.fetch("candidate_expression"))
        assert_equal "TESTED", repair_child.fetch("status"), repair_child.inspect
        assert_equal 8, repair_child.fetch("rows")
        assert_equal 0, repair_child.fetch("mismatches")
        assert_equal "REFUTED", repair_child.dig("k_comparison", "existing_vs_synthesized", "status")
        assert_equal "CONDITIONAL", repair_child.dig("k_comparison", "synthesized_correspondence", "status")
        assert_equal true, repair_child.dig("k_comparison", "synthesized_correspondence", "lean_valid")
        finite_equivalence = repair_child.dig("k_comparison", "finite_domain_lean_equivalence")
        assert_equal "PROVED", finite_equivalence.fetch("status"), finite_equivalence.fetch("lean_output")
        assert_equal 8, finite_equivalence.fetch("assignments")
        assert_equal true, finite_equivalence.fetch("lean_valid")
        assert_match(/\A[0-9a-f]{64}\z/, finite_equivalence.fetch("lean_source_digest"))
        assert_includes finite_equivalence.fetch("theorems"), "repairedPolicy_equivalent"
        assert_includes finite_equivalence.fetch("theorems"), "adminFirstPolicy_counterexample"
        precedence_mutation = repair_child.dig("k_comparison", "admin_precedence_mutation")
        assert_equal "REFUTED", precedence_mutation.fetch("status"), precedence_mutation.inspect
        assert_equal({ "same_tenant" => false, "admin" => true, "owner" => false,
          "source_result" => true, "ir_result" => false },
          precedence_mutation.fetch("counterexample"))
        assert repair_child.dig("k_comparison", "existing_vs_synthesized", "counterexample")
        assert_includes repair_child.dig("k_comparison", "synthesized_correspondence", "assumptions"),
          "Prism-to-K and K-to-Lean encoders preserve source semantics"
        contract_path = File.expand_path("../fixtures/t12_rails_policy/specs/document_policy.rbv", __dir__)
        contract_output, contract_error, contract_process = invoke.call("check", contract_path, "--format", "json")
        contract_only = JSON.parse(contract_output)
        assert_includes [0, 1, 2, 3, 4], contract_process.exitstatus, contract_error
        assert_equal "check", contract_only.fetch("command")
        assert_equal "CHECKED", contract_only.fetch("status"), contract_output
        assert_equal "NOT_RUN", contract_only.fetch("proof_status")
        if ENV["RUBYVOW_Z3"] && File.file?(ENV["RUBYVOW_Z3"])
          verify_output, verify_error, verify_process = invoke.call("verify", contract_path, "--format", "json")
          contract_verified = JSON.parse(verify_output)
          assert_equal 3, verify_process.exitstatus, verify_error
          assert_equal "SMT_VALID", contract_verified.fetch("status"), verify_output
          assert contract_verified.fetch("obligations").all? { |item| item.dig("evidence", "lean_valid") == true }
        end

        # A fresh process on a force-installed revised gem payload must reject
        # the real Core.check report from the earlier payload by checker digest.
        update_invalidation = run_gem_update_invalidation(gem_root, root, initial_install_receipt)
        assert_equal "INVALIDATED", update_invalidation.fetch("status"), update_invalidation.inspect
        assert update_invalidation.fetch("gem_manager_update_performed")
        assert update_invalidation.fetch("second_gem_built")
        assert update_invalidation.dig("build_receipt", "built")
        assert update_invalidation.dig("install_receipt", "installed")
        assert_equal "Gem::Installer#install", update_invalidation.dig("install_receipt", "installer")
        staged_core_digest = update_invalidation.dig("build_receipt", "staged_core_digest")
        installed_core_digest = update_invalidation.dig("install_receipt", "installed_core_digest")
        assert_match(/\A[0-9a-f]{64}\z/, staged_core_digest.to_s)
        assert_match(/\A[0-9a-f]{64}\z/, installed_core_digest.to_s)
        assert_equal staged_core_digest, installed_core_digest
        prior_tree_digest = update_invalidation.fetch("prior_gem_tree_digest")
        updated_tree_digest = update_invalidation.fetch("updated_gem_tree_digest")
        assert_match(/\A[0-9a-f]{64}\z/, prior_tree_digest)
        assert_match(/\A[0-9a-f]{64}\z/, updated_tree_digest)
        refute_equal prior_tree_digest, updated_tree_digest
        prior_core_digest = update_invalidation.fetch("prior_core_digest")
        updated_core_digest = update_invalidation.fetch("updated_core_digest")
        assert_match(/\A[0-9a-f]{64}\z/, prior_core_digest)
        assert_match(/\A[0-9a-f]{64}\z/, updated_core_digest)
        refute_equal prior_core_digest, updated_core_digest
        assert_equal update_invalidation.fetch("installed_gem_root"), update_invalidation.dig("install_receipt", "installed_gem_root")
        assert_operator update_invalidation.fetch("prior_loaded_feature_count"), :>, 0
        assert_operator update_invalidation.fetch("updated_loaded_feature_count"), :>, 0
        if ENV["RUBYVOW_Z3"] && File.file?(ENV["RUBYVOW_Z3"])
          assert_equal "SMT_VALID", update_invalidation.dig("prior_report", "status")
          assert(update_invalidation.dig("prior_report", "obligations").all? { |item|
            item.fetch("status") == "SMT_VALID" && item.dig("evidence", "lean_valid") == true &&
              item.dig("evidence", "z3").to_s.match?(/unsat/i)
          })
        end
        refute_equal update_invalidation.fetch("prior_checker_digest"), update_invalidation.fetch("updated_checker_digest")
        assert_includes update_invalidation.fetch("updated_errors"), "CHECKER_DIGEST_MISMATCH"

        # B: a finite order-state search records its bound and cannot become a proof.
        order_model = write_json(root, "order-model.json", {
          "property" => "state >= 0", "generators" => { "state" => { "type" => "integer", "min" => 0, "max" => 3 } }
        })
        output, error, process = invoke.call("model-check", order_model, "--format", "json")
        assert_equal 3, process.exitstatus, error
        bounded = JSON.parse(output)
        assert_equal "BOUNDED", bounded.fetch("status")
        assert_equal 4, bounded.fetch("explored")
        refute bounded.fetch("complete")
        two_order_schedule = run_two_order_schedule(gem_root)
        assert_equal "TESTED", two_order_schedule.fetch("status"), two_order_schedule.inspect
        assert_equal 20, two_order_schedule.fetch("legal_schedules")
        assert_equal 700, two_order_schedule.fetch("pruned_schedules")
        assert_equal 720, two_order_schedule.fetch("permutations_examined")
        assert_equal 700, two_order_schedule.fetch("pruning_reasons").values.sum
        assert two_order_schedule.fetch("schedule_results").all? { |item| item.fetch("replay_status") == "TESTED" }
        assert_equal 40, two_order_schedule.fetch("schedule_results").sum { |item| item.fetch("notification_failures").length }

        # C: the executable and library come from the installed gem tree.
        source = File.join(root, "ordinary.rb")
        File.write(source, "class Ordinary; def self.call; :ok; end; end\n")
        baseline = Open3.capture3(RbConfig.ruby, "-e", "load ARGV.fetch(0); puts Ordinary.call", source)
        assert baseline[2].success?, baseline[1]
        installed_probe = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), "-e",
          "require 'rubyvow'; load ARGV.fetch(0); puts [RubyVow::Core.respond_to?(:check), Ordinary.call, File.realpath(RubyVow::Core.method(:check).source_location.first)].join(':')", source)
        assert installed_probe[2].success?, installed_probe[1]
        fields = installed_probe[0].strip.split(":", 3)
        assert_equal ["true", "ok"], fields.first(2)
        assert fields.fetch(2).start_with?(File.join(gem_root, "lib") + File::SEPARATOR), fields.fetch(2)
        assert_equal "ok", baseline[0].strip
        second_environment_replay = verify_installed_gem_in_second_environment(
          initial_install_receipt: initial_install_receipt, ordinary_source_path: source,
          baseline_output: baseline[0], repaired_source_path: repaired_policy_path,
          policy_fixture_path: fixture_path
        )
        write_t40_evidence({ "schema" => 1, "kind" => "rubyvow_t40_candidate_evidence",
          "overall_status" => "INCOMPLETE", "complete" => false,
          "second_environment_replay" => second_environment_replay,
          "gaps" => ["finite policy replay is not an external approval or release proof"] })
        assert_equal "TESTED", second_environment_replay.fetch("status"), second_environment_replay.inspect
        assert second_environment_replay.fetch("verified")
        assert second_environment_replay.fetch("second_install_is_distinct")
        assert second_environment_replay.dig("repair_replay", "verified")
        assert_equal 8, second_environment_replay.dig("repair_replay", "rows")
        assert_equal 0, second_environment_replay.dig("repair_replay", "mismatches")
        assert_operator second_environment_replay.dig("repair_replay", "mutation_mismatches"), :>, 0
        assert_match(/\A[0-9a-f]{64}\z/, second_environment_replay.dig("repair_replay", "repaired_source_sha256"))
        assert_match(/\A[0-9a-f]{64}\z/, second_environment_replay.dig("repair_replay", "policy_fixture_sha256"))
        output, error, process = invoke.call("check", source, "--format", "json")
        assert_includes [1, 2, 3, 4], process.exitstatus, error
        check = JSON.parse(output)
        assert_equal "check", check.fetch("command")
        refute_equal "PROVED", check.fetch("status")
        ordinary_check_output = output
        ordinary_check_error = error
        ordinary_check_exit = process.exitstatus

        # D: candidate claims without protected, independently trusted evidence
        # must not create a publication directory.
        evidence = write_json(root, "claimed-proof.json", {
          "schema" => 3, "target" => ["Ordinary.call"], "status" => "UNKNOWN",
          "complete" => false, "independent_checker" => false, "obligations" => []
        })
        manifest = write_json(root, "release-manifest.json", {
          "schema" => 1, "targets" => ["Ordinary.call"], "expected_keys" => [],
          "source_manifest" => [], "artifact_kind" => "release_source"
        })
        destination = File.join(root, "release-candidate")
        output, error, process = invoke.call("build", "--verified", "--evidence", evidence,
          "--manifest", manifest, "--output", destination, "--format", "json")
        assert_equal 3, process.exitstatus, error
        assert_equal "UNKNOWN", JSON.parse(output).fetch("status")
        refute File.exist?(destination)
        build_output = output
        build_error = error
        build_exit = process.exitstatus

        # A free-form human name cannot approve a contract change. The CLI
        # reports the changed claim and untrusted approval source explicitly.
        old_contract = write_contract(root, "before.rbv", "result == x")
        new_contract = write_contract(root, "after.rbv", "result >= x")
        preview_output, preview_error, preview_process = invoke.call("spec-diff", old_contract, new_contract, "--format", "json")
        assert_equal 3, preview_process.exitstatus, preview_error
        preview = JSON.parse(preview_output)
        approval_lock = write_json(root, "approval-lock.json", { "schema" => 1, "approvals" => [
          { "reviewed_by" => "security-reviewer", "change_digest" => preview.fetch("change_digest"),
            "old_digest" => preview.fetch("old_digest"), "new_digest" => preview.fetch("new_digest") }
        ] })
        diff_output, diff_error, diff_process = invoke.call("spec-diff", old_contract, new_contract,
          "--approval-lock", approval_lock, "--format", "json")
        assert_equal 3, diff_process.exitstatus, diff_error
        approval_rejection = JSON.parse(diff_output)
        assert_equal "UNAPPROVED_CHANGE", approval_rejection.fetch("status")
        assert_includes approval_rejection.fetch("reason_codes"), "APPROVAL_REQUIRED"
        assert_includes approval_rejection.fetch("reason_codes"), "APPROVAL_SOURCE_UNTRUSTED"
        refute_includes approval_rejection.fetch("reason_codes"), "APPROVED_CHANGE"
        substitution = run_in_tree_substitution_control(gem_root)
        assert_equal "REJECTED_IN_TREE_RUBYVOW", substitution.fetch("status"), substitution.inspect

        # D: child tasks cancel cooperatively, finish before store release,
        # and a separate installed-gem process replays the virtual trace.
        task_evidence = run_task_replay_evidence(gem_root)
        task_diagnostic = [task_evidence["task_stderr"], task_evidence["task_parse_error"], task_evidence["task_stdout"]].compact.join("\n")
        assert_equal "TESTED", task_evidence.fetch("task_status"), task_diagnostic
        assert_equal "TESTED", task_evidence.fetch("task_process_status"), task_diagnostic
        assert_equal true, task_evidence.fetch("installed_gem_runtime")
        assert_equal 1, task_evidence.fetch("release_count")
        assert_equal 1, task_evidence.fetch("events").count("failing_child")
        assert_equal 1, task_evidence.fetch("events").count("failure_observed:controlled child failure")
        assert_equal 1, task_evidence.fetch("events").count("sibling_cancelled")
        assert_equal 1, task_evidence.fetch("events").count("scope_joined_after_cancellation")
        assert_equal 1, task_evidence.fetch("events").count("store_released")
        assert_operator task_evidence.fetch("cancel_index"), :<, task_evidence.fetch("release_index")
        assert_operator task_evidence.fetch("failure_index"), :<, task_evidence.fetch("cancel_index")
        assert_operator task_evidence.fetch("join_index"), :<, task_evidence.fetch("release_index")
        assert_equal true, task_evidence.fetch("failure_controls").values.all?(true)
        assert_equal "TESTED", task_evidence.fetch("replay_process_status"), task_evidence.fetch("replay_stderr")
        assert_equal "TESTED", task_evidence.fetch("virtual_status")
        assert_equal "TESTED", task_evidence.fetch("replay_status")
        assert_equal "REFUTED", task_evidence.fetch("tamper_status")
        assert_equal "UNKNOWN", task_evidence.fetch("changed_program_status")
        assert_equal "REFUTED", task_evidence.fetch("extra_event_status")
        verified_build = run_test_only_verified_build(gem_root)
        assert_equal "VERIFIED_BUILD_STAGED", verified_build.fetch("status"), verified_build.inspect
        assert_equal false, verified_build.fetch("production_approval")
        assert_equal false, verified_build.fetch("release_promotion")
        assert_equal(protected_candidate_run ? "EXTERNALLY_APPROVED" : "TEST_ONLY_APPROVED",
          verified_build.fetch("approval_scope"))
        assert_equal !protected_candidate_run, verified_build.fetch("approval_key_ephemeral") if verified_build.key?("approval_key_ephemeral")
        assert verified_build.fetch("artifact_mappings").all? { |mapping| mapping.fetch("digest_matches") }, verified_build.inspect
        assert verified_build.fetch("ordinary_ruby_exclusion").fetch("excluded")
        assert verified_build.fetch("ordinary_ruby_exclusion").fetch("did_not_execute")

        # Compose the exact Rails/Rack policy, persisted order/Quint, and
        # PostgreSQL concurrency suites only when their locked tools are
        # explicitly supplied. Missing external services remain visible gaps.
        policy = run_configured_suite("test/conformance/T12_test.rb", %w[RUBYVOW_RUBY RUBYVOW_Z3], gem_root,
          "RUBYVOW_T40_REPAIRED_POLICY" => repaired_policy_path)
        service_observation_lines = policy.fetch("output", "").lines.select do |line|
          line.start_with?("SCENARIO_C_OBSERVATION=")
        end
        assert_equal 1, service_observation_lines.length, "T12 must emit exactly one raw scenario C observation marker" if policy.fetch("executed")
        service_observation_marker = service_observation_lines.first&.strip
        service_observation = if service_observation_marker
          JSON.parse(service_observation_marker.delete_prefix("SCENARIO_C_OBSERVATION="))
        end
        order_sequences = two_order_schedule.fetch("schedule_results").map { |item| item.fetch("events") }
        orders = run_configured_suite("test/integration/rv20_quint_rails_integration_test.rb", %w[RUBYVOW_RUBY RUBYVOW_QUINT], gem_root,
          "RUBYVOW_T40_ORDER_SCHEDULES" => JSON.generate(order_sequences))
        concurrency = run_configured_suite("test/integration/rv22_concurrency_integration_test.rb", %w[RUBYVOW_RUBY RUBYVOW_PG_URL], gem_root)
        write_t40_evidence({ "schema" => 1, "kind" => "rubyvow_t40_candidate_evidence",
          "overall_status" => "INCOMPLETE", "complete" => false,
          "installed_gem" => { "root" => gem_root, "initial_install_receipt" => initial_install_receipt,
            "initial_tree_digest" => initial_gem_tree_digest,
            "tree_digest" => installed_gem_tree_digest(gem_root) },
          "semantic_repair" => { "proposal" => repair, "child" => repair_child,
            "source_bound_universal_semantic_proof" => repaired_policy_proof },
          "contract_only" => { "report" => contract_only, "output" => contract_output,
            "error" => contract_error, "exit_code" => contract_process.exitstatus },
          "two_order_schedule" => two_order_schedule,
          "gem_update_invalidation" => update_invalidation,
          "configured_children" => [policy, orders, concurrency],
          "note" => "pre-assertion snapshot preserves child outputs when a scenario fails" })
        [policy, orders, concurrency].each do |evidence|
          assert_includes %w[TESTED UNSUPPORTED], evidence.fetch("status"), JSON.pretty_generate(evidence)
          assert_equal "TESTED", evidence.fetch("status") if evidence["executed"]
          assert_operator evidence.fetch("missing").length, :>, 0 if evidence.fetch("status") == "UNSUPPORTED"
        end
        assert_includes policy.fetch("test"), "T12_test.rb"
        assert_includes orders.fetch("test"), "rv20_quint_rails_integration_test.rb"
        assert_includes concurrency.fetch("test"), "rv22_concurrency_integration_test.rb"
        if policy.fetch("executed")
          assert_includes policy.fetch("output"), "RUBYVOW_LOAD_AUDIT=PASS"
          assert_includes policy.fetch("output"), "T40_REPAIRED_POLICY_LOADED="
          assert_includes policy.fetch("output"), "T40_REPAIRED_RACK=8:PASS"
          assert_includes policy.fetch("output"), "T40_PHASE=language BOOL_ROWS=8"
          assert_includes policy.fetch("output"), "DENIED_UPDATES=0 MUTANT_UPDATES=1"
          assert_includes policy.fetch("output"), "BOOL_ROWS=8"
          assert_includes policy.fetch("output"), "MUTANT=204:approved"
          assert_includes policy.fetch("output"), "GEM_REMOVED=403:pending"
        end
        if orders.fetch("executed")
          assert_includes orders.fetch("output"), "RUBYVOW_LOAD_AUDIT=PASS"
          assert_includes orders.fetch("output"), "GRID=12"
          assert_includes orders.fetch("output"), "DB_ORDER_SCHEDULES=20"
          assert_includes orders.fetch("output"), "DB_NOTIFICATION_FAILURES=40"
          database_line = orders.fetch("output").lines.find { |line| line.start_with?("DB_ORDER_HISTORIES=") }
          refute_nil database_line
          database_histories = JSON.parse(database_line.delete_prefix("DB_ORDER_HISTORIES="))
          assert_equal order_sequences, database_histories.map { |item| item.fetch("events") }
          assert database_histories.all? { |item| item.fetch("connection_ids").uniq.length == 2 }
          assert_equal 40, database_histories.sum { |item| item.fetch("notification_failures").length }
          expected_histories = two_order_schedule.fetch("schedule_results")
          assert_equal expected_histories.length, database_histories.length
          database_histories.zip(expected_histories).each do |database, model|
            assert_equal model.fetch("events"), database.fetch("history").map { |event| event.fetch("event") }
            assert_equal model.fetch("history").map { |event|
              event.slice("event", "before", "persisted_state", "ever_paid")
            }, database.fetch("history").map { |event|
              event.slice("event", "before", "persisted_state", "ever_paid")
            }
            assert_equal model.fetch("notification_failures").map { |event| event.fetch("order") },
              database.fetch("notification_failures").map { |event| event.fetch("event").split("_", 2).first }
            assert database.fetch("notification_failures").all? { |event|
              event.fetch("failed") && event.fetch("exception") == "T40NotificationFailure" &&
                event.fetch("persisted_state") == "shipped"
            }, database.fetch("notification_failures").inspect
          end
        end
        assert_includes concurrency.fetch("output"), "RUBYVOW_LOAD_AUDIT=PASS" if concurrency.fetch("executed")
        policy_output = policy.fetch("output", "")

        t40 = {
          "schema" => 1, "kind" => "rubyvow_t40_candidate_evidence", "overall_status" => "INCOMPLETE",
          "complete" => false, "run_id" => "local-#{Process.pid}-#{Time.now.utc.strftime('%Y%m%dT%H%M%SZ')}",
          "installed_gem" => { "name" => "rubyvow", "internal_package_version" => initial_install_receipt.fetch("package_version"),
            "version_is_public_product_version" => false, "root" => gem_root,
            "initial_install_receipt" => initial_install_receipt,
            "core_source_digest" => Digest::SHA256.file(File.join(gem_root, "lib", "rubyvow", "core.rb")).hexdigest,
            "initial_tree_digest" => initial_gem_tree_digest,
            "installed_tree_digest" => installed_gem_tree_digest(gem_root) },
          "scenarios" => {
            "A_permission" => { "status" => (policy.fetch("status") == "TESTED" ? "TESTED" : "PARTIAL"),
              "finite_semantics_status" => "TESTED",
              **(protected_candidate_run ? {} : { "test_only_contract_approval" => contract_approval }),
              "proof_status" => repaired_policy_proof.fetch("status"),
              "proof_scope" => repaired_policy_proof.fetch("scope"),
              "approval_status" => repair.fetch("approved") ? "APPROVED" : "NOT_APPROVED",
              "truth_table_rows" => truth_table.length,
              "candidate_status" => proposal.fetch("status"), "approved" => proposal.fetch("approved"),
              "repair" => repair, "repair_child" => repair_child, "repair_output" => repair_output,
              "repair_error" => repair_error, "repair_exit" => repair_process.exitstatus,
              "source_bound_universal_semantic_proof" => repaired_policy_proof,
              "candidate_narrowing" => candidate_narrowing,
              "child" => policy, "gaps" => ["no production or human approval was supplied",
                "proof scope excludes Rails authorization lifecycle and production deployment"] },
            "B_orders" => { "status" => (orders.fetch("status") == "TESTED" && concurrency.fetch("status") == "TESTED" ? "TESTED" : "PARTIAL"),
              "two_order_schedule" => two_order_schedule, "quint_rails_child" => orders,
              "concurrency_child" => concurrency },
            "C_install_remove" => { "status" => (policy.fetch("status") == "TESTED" && update_invalidation.fetch("status") == "INVALIDATED" && second_environment_replay.fetch("verified") ? "TESTED" : "PARTIAL"), "ordinary_ruby_before" => baseline[0],
            "ordinary_ruby_with_gem" => installed_probe[0], "ordinary_check" => ordinary_check_output,
              "ordinary_check_error" => ordinary_check_error, "ordinary_check_exit" => ordinary_check_exit,
              "child" => policy, "substitution_control" => substitution,
              "gem_update_invalidation" => update_invalidation,
              "second_environment_replay" => second_environment_replay,
              "service_observation_child_output" => policy.fetch("output", ""),
              "service_observation_marker" => service_observation_marker,
              "service_observation" => service_observation,
              "phases" => [
                { "phase" => "contract-only", "evidence" => contract_only },
                { "phase" => "language", "evidence" => policy_output.lines.find { |line| line.include?("T40_PHASE=language") }.to_s.strip },
                { "phase" => "gem-only", "evidence" => policy_output.lines.select { |line| line.include?("RUBYVOW_LOAD_AUDIT=PASS") }.map(&:strip) },
                { "phase" => "generated-ruby+required-runtime-only", "evidence" => repair_child },
                { "phase" => "second-installed-gem-policy-replay", "evidence" => second_environment_replay.fetch("repair_replay") },
                { "phase" => "removed-gem", "evidence" => policy_output.lines.find { |line| line.include?("GEM_REMOVED=") }.to_s.strip }
              ] },
            "D_tasks_replay" => task_evidence.merge("status" => (task_evidence.fetch("task_status") == "TESTED" &&
                task_evidence.fetch("replay_process_status") == "TESTED" && verified_build.fetch("status") == "VERIFIED_BUILD_STAGED" ? "TESTED" : "PARTIAL"),
              "verified_build" => verified_build, "build_output" => build_output, "build_error" => build_error,
              "build_exit" => build_exit, "build_status" => JSON.parse(build_output).fetch("status"),
              "approval_rejection" => approval_rejection, "approval_rejection_output" => diff_output,
              "approval_preview_output" => preview_output, "approval_preview_error" => preview_error,
              "approval_preview_exit" => preview_process.exitstatus,
              "approval_rejection_error" => diff_error, "approval_rejection_exit" => diff_process.exitstatus)
          },
          "required_child_results" => { "A_permission" => policy.fetch("status"),
            "B_orders" => orders.fetch("status"), "B_concurrency" => concurrency.fetch("status"),
            "C_install_remove" => (policy.fetch("status") == "TESTED" && update_invalidation.fetch("status") == "INVALIDATED" ? "TESTED" : "PARTIAL"),
            "D_tasks_replay" => (task_evidence.fetch("replay_process_status") == "TESTED" && verified_build.fetch("status") == "VERIFIED_BUILD_STAGED" ? "TESTED" : "PARTIAL") },
          "all_required_child_results_tested" => [policy, orders, concurrency].all? { |item| item.fetch("status") == "TESTED" } &&
            task_evidence.fetch("replay_process_status") == "TESTED" && verified_build.fetch("status") == "VERIFIED_BUILD_STAGED",
          "gaps" => ["source-bound permission proof covers the accepted unbounded identity model, not the Rails authorization lifecycle; no production approval is provided",
            ("RV20 Quint/Rails unavailable: #{orders.fetch('missing').join(', ')}" unless orders.fetch("executed")),
            ("RV22 PostgreSQL concurrency unavailable: #{concurrency.fetch('missing').join(', ')}" unless concurrency.fetch("executed")),
            ("second installed-gem replay incomplete" unless second_environment_replay.fetch("verified")),
            "protected independent release proof is unavailable"].compact,
          "child_outputs" => [policy, orders, concurrency,
            { "test" => "installed-gem-contract-only", "output" => contract_output,
              "error" => contract_error, "exit_code" => contract_process.exitstatus },
            { "test" => "installed-gem-two-order-schedule", "output" => two_order_schedule.fetch("stdout"), "error" => two_order_schedule.fetch("stderr") },
            { "test" => "installed-gem-task-child", "output" => task_evidence.fetch("task_stdout"), "error" => task_evidence.fetch("task_stderr") },
            { "test" => "installed-gem-replay-child", "output" => task_evidence.fetch("replay_stdout"), "error" => task_evidence.fetch("replay_stderr") },
            { "test" => "installed-gem-check", "output" => ordinary_check_output, "error" => ordinary_check_error, "exit_code" => ordinary_check_exit },
            { "test" => "second-installed-gem-policy-replay", "evidence" => second_environment_replay },
            { "test" => "installed-gem-build-verified-rejection", "output" => build_output, "error" => build_error, "exit_code" => build_exit },
            { "test" => "installed-gem-build-verified-test-only-approval", "evidence" => verified_build },
            { "test" => "installed-gem-approval-rejection", "output" => diff_output, "error" => diff_error, "exit_code" => diff_process.exitstatus },
            { "test" => "installed-gem-semantic-repair", "output" => repair_output, "error" => repair_error, "exit_code" => repair_process.exitstatus },
            { "test" => "repair-policy-independent-child", "output" => repair_child.fetch("stdout"), "error" => repair_child.fetch("stderr") },
            { "test" => "gem-update-invalidation-before", "output" => update_invalidation.fetch("prior_stdout"), "error" => update_invalidation.fetch("prior_stderr") },
            { "test" => "gem-update-invalidation-after", "output" => update_invalidation.fetch("updated_stdout"), "error" => update_invalidation.fetch("updated_stderr") }]
        }
        write_t40_evidence(t40)
      end
    end
  end

  private

  def write_json(root, name, value)
    path = File.join(root, name)
    File.write(path, JSON.pretty_generate(value))
    path
  end

  def write_contract(root, name, claim)
    path = File.join(root, name)
    File.write(path, <<~RBV)
      # rubyvow: 1
      class DiffExample
        verified def self.call(x: Integer) -> Integer
          ensures #{claim}
          x
        end
      end
    RBV
    path
  end

  def run_test_only_verified_build(gem_root)
    source_root = File.join(gem_root, "work")
    FileUtils.mkdir_p(source_root)
    source_path = File.join(source_root, "t40_verified_withdraw.rbv")
    fixture_source = File.expand_path("../../examples/verified_withdraw.rbv", __dir__)
    File.binwrite(source_path, File.binread(fixture_source))
    report_stdout, report_stderr, report_process = Open3.capture3(RbConfig.ruby,
      "-I", File.join(gem_root, "lib"), File.join(gem_root, "exe", "rubyvow"),
      "proof-report", source_path, "--format", "json", chdir: gem_root)
    raise "installed-gem proof-report failed: #{report_stderr}\n#{report_stdout}" unless report_process.success?
    report = JSON.parse(report_stdout)
    raise "installed-gem FullK report was not PROVED" unless report.fetch("status") == "PROVED" &&
      report.fetch("translation_checks").all? { |item| item["status"] == "PROVED" && item["bridge_status"] == "KERNEL_CHECKED" }

    generated = report.fetch("translation_checks").flat_map do |check|
      check.fetch("obligations").map do |obligation|
        evidence = obligation.fetch("evidence")
        { "target" => check.fetch("target"),
          "path" => "generated/#{Digest::SHA256.hexdigest(check.fetch('target'))[0, 16]}.rb",
          "digest" => evidence.fetch("emitted_ruby_digest") }
      end
    end
    manifest = { "schema" => 1, "artifact_kind" => "release_source", "synthetic_fixture" => false,
      "targets" => report.fetch("target"), "source_manifest" => report.fetch("input_manifest"),
      "expected_keys" => report.fetch("expected_keys"), "generated_artifacts" => generated,
      "allowed_axiom_types" => RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES }
    trusted_root = Dir.mktmpdir("rubyvow-t40-trusted-source-")
    trusted_source = File.join(trusted_root, "work", File.basename(source_path))
    FileUtils.mkdir_p(File.dirname(trusted_source))
    FileUtils.cp(source_path, trusted_source)
    initialize_isolated_source_checkout(gem_root, "work/#{File.basename(source_path)}")
    initialize_isolated_source_checkout(trusted_root, "work/#{File.basename(source_path)}")
    trusted_commit = isolated_git_head(trusted_root)
    candidate_commit = isolated_git_head(gem_root)
    trusted_inventory = RubyVow::DependencyClosure.enumerate_protected_sources(trusted_root, ["work"])
    candidate_inventory = RubyVow::DependencyClosure.enumerate_protected_sources(gem_root, ["work"])
    inventory_digest = RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(trusted_inventory)
    baseline = RubyVow::Soundness::ProtectedSourceBaseline.compare(
      trusted_root: trusted_root, candidate_root: gem_root,
      trusted_commit: trusted_commit, candidate_commit: candidate_commit,
      trusted_inventory: trusted_inventory, trusted_inventory_digest: inventory_digest,
      candidate_inventory: candidate_inventory,
      candidate_inventory_digest: RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(candidate_inventory))
    raise "T40 isolated protected source baseline failed: #{baseline.inspect}" unless baseline.fetch("valid")
    # This file is deliberately outside the release source manifest. Its
    # absence from the staged tree is part of the ordinary-Ruby boundary test.
    ordinary_root = Dir.mktmpdir("rubyvow-t40-ordinary-ruby-")
    ordinary_path = File.join(ordinary_root, "ordinary.rb")
    File.write(ordinary_path, "File.write('ordinary-ruby-ran', 'bad')\n")

    if ENV["RUBYVOW_T40_BUILD_APPROVAL_FILE"]
      return run_externally_approved_build(gem_root: gem_root, report: report, manifest: manifest,
        ordinary_root: ordinary_root, ordinary_path: ordinary_path)
    end

    key = OpenSSL::PKey.generate_key("ED25519")
    approval = {
      "schema" => 1, "status" => "APPROVED", "approval_id" => "t40-isolated-test-key",
      "issuer" => "isolated T40 test only", "issued_at" => "test-only", "scope" => "release_source",
      "checker_digest" => report.fetch("checker_digest"),
      "checker_manifest_digest" => RubyVow::DependencyClosure.checker_manifest_digest_for(gem_root),
      "environment_digest" => report.fetch("environment_digest"), "targets" => report.fetch("target"),
      "policy_digest" => report.fetch("policy_digest"), "goal_digest" => report.fetch("goal_digest"),
      "expected_keys" => report.fetch("expected_keys"), "source_manifest" => report.fetch("input_manifest"),
      "protected_source_baseline_digest" => baseline.fetch("baseline_digest"),
      "test_only" => true
    }
    signature = [key.sign(nil, RubyVow::DependencyClosure.canonical_json(approval))].pack("m0")
    Dir.mktmpdir("rubyvow-t40-test-approval-") do |approval_root|
      approval_path = File.join(approval_root, "approval.json")
      public_key_path = File.join(approval_root, "public.pem")
      report_path = File.join(approval_root, "report.json")
      manifest_path = File.join(approval_root, "manifest.json")
      inventory_path = File.join(approval_root, "trusted-inventory.json")
      output_root = File.join(approval_root, "build-out")
      Dir.mkdir(output_root)
      output_path = File.join(output_root, "candidate")
      File.write(approval_path, JSON.generate(approval.merge("signature" => signature)))
      File.write(public_key_path, key.public_to_pem)
      File.write(report_path, JSON.generate(report))
      File.write(manifest_path, JSON.generate(manifest))
      File.write(inventory_path, JSON.generate({ "schema" => 1, "trusted_commit" => trusted_commit,
        "source_roots" => ["work"], "files" => trusted_inventory,
        "inventory_sha256" => inventory_digest }))
      env = {
        "RUBYVOW_TRUSTED_CHECKER_DIGEST" => report.fetch("checker_digest"),
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_FILE" => approval_path,
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_SHA256" => Digest::SHA256.file(approval_path).hexdigest,
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_FILE" => public_key_path,
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_SHA256" => Digest::SHA256.file(public_key_path).hexdigest,
        "RUBYVOW_TRUSTED_SOURCE_BASELINE_ROOT" => trusted_root,
        "RUBYVOW_TRUSTED_SOURCE_BASELINE_COMMIT" => trusted_commit,
        "RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE" => inventory_path,
        "RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE_SHA256" => Digest::SHA256.file(inventory_path).hexdigest,
        "RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_SHA256" => inventory_digest,
        "RUBYVOW_TRUSTED_SOURCE_BASELINE_DIGEST" => baseline.fetch("baseline_digest")
      }
      stdout, stderr, process = Open3.capture3(env, RbConfig.ruby, "-I", File.join(gem_root, "lib"),
        File.join(gem_root, "exe", "rubyvow"), "build", "--verified", "--evidence", report_path,
        "--manifest", manifest_path, "--output", output_path, "--format", "json", chdir: gem_root)
      raise "installed-gem verified build failed: #{stderr}\n#{stdout}" unless process.success?
      result = JSON.parse(stdout)
      raise "verified build status differs" unless result.fetch("status") == "VERIFIED_BUILD_STAGED"
      mappings = manifest.fetch("generated_artifacts").map do |item|
        staged_path = File.join(output_path, item.fetch("path"))
        { "target" => item.fetch("target"), "path" => item.fetch("path"),
          "digest" => item.fetch("digest"),
          "digest_matches" => File.file?(staged_path) && Digest::SHA256.file(staged_path).hexdigest == item.fetch("digest") }
      end
      { "status" => result.fetch("status"), "output" => output_path,
        "approval_scope" => "TEST_ONLY_APPROVED", "production_approval" => false,
        "release_promotion" => false, "approval_id" => approval.fetch("approval_id"),
        "approval_key_ephemeral" => true, "report_status" => report.fetch("status"),
        "artifact_mappings" => mappings,
        "ordinary_ruby_exclusion" => { "source" => ordinary_path, "excluded" => !File.exist?(File.join(output_path, "ordinary.rb")),
          "did_not_execute" => !File.exist?(File.join(ordinary_root, "ordinary-ruby-ran")) },
        "stdout" => stdout, "stderr" => stderr, "exit_code" => process.exitstatus }
    end
  ensure
    FileUtils.remove_entry(ordinary_root) if ordinary_root && File.directory?(ordinary_root)
    FileUtils.remove_entry(trusted_root) if trusted_root && File.directory?(trusted_root)
  end

  def initialize_isolated_source_checkout(root, relative_source)
    commands = [
      ["git", "-C", root, "init", "-q"],
      ["git", "-C", root, "config", "user.email", "t40@example.invalid"],
      ["git", "-C", root, "config", "user.name", "T40 isolated fixture"],
      ["git", "-C", root, "add", "--force", "--", relative_source],
      ["git", "-C", root, "commit", "-qm", "isolated T40 source baseline"]
    ]
    commands.each do |command|
      output, status = Open3.capture2e(*command)
      raise "isolated source Git fixture failed: #{output}" unless status.success?
    end
  end

  def isolated_git_head(root)
    output, status = Open3.capture2("git", "-C", root, "rev-parse", "HEAD")
    raise "isolated source Git commit unavailable: #{output}" unless status.success?
    output.strip
  end

  def run_externally_approved_build(gem_root:, report:, manifest:, ordinary_root:, ordinary_path:)
    approval_path = ENV.fetch("RUBYVOW_T40_BUILD_APPROVAL_FILE")
    public_key_path = ENV.fetch("RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE")
    approval_sha256 = ENV.fetch("RUBYVOW_T40_BUILD_APPROVAL_SHA256")
    public_key_sha256 = ENV.fetch("RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256")
    checker_digest = ENV.fetch("RUBYVOW_T40_TRUSTED_CHECKER_DIGEST")
    approval = JSON.parse(File.binread(approval_path), allow_duplicate_key: false)
    raise "test-only approval cannot authorize T40 build" if approval["test_only"] == true ||
      approval.fetch("approval_id").downcase.include?("test")
    trusted_check = RubyVow::DependencyClosure.external_checker_approval(report: report,
      repository_root: gem_root, checker_digest: checker_digest,
      approval_file: approval_path, approval_sha256: approval_sha256,
      public_key_file: public_key_path, public_key_sha256: public_key_sha256)
    raise "trusted-side external build approval verification failed" unless trusted_check.fetch(:status) == "VALID"

    Dir.mktmpdir("t40-external-approved-build-") do |directory|
      report_path = File.join(directory, "report.json")
      manifest_path = File.join(directory, "manifest.json")
      output_root = File.join(directory, "output-root")
      Dir.mkdir(output_root)
      output_path = File.join(output_root, "candidate")
      File.binwrite(report_path, JSON.generate(report))
      File.binwrite(manifest_path, JSON.generate(manifest))
      env = {
        "RUBYVOW_TRUSTED_CHECKER_DIGEST" => checker_digest,
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_FILE" => approval_path,
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_SHA256" => approval_sha256,
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_FILE" => public_key_path,
        "RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_SHA256" => public_key_sha256
      }
      stdout, stderr, process = Open3.capture3(env, RbConfig.ruby, "-I", File.join(gem_root, "lib"),
        File.join(gem_root, "exe", "rubyvow"), "build", "--verified", "--evidence", report_path,
        "--manifest", manifest_path, "--output", output_path, "--format", "json", chdir: gem_root)
      raise "installed-gem verified build failed: #{stderr}\n#{stdout}" unless process.success?
      result = JSON.parse(stdout)
      raise "verified build status differs" unless result.fetch("status") == "VERIFIED_BUILD_STAGED"
      mappings = manifest.fetch("generated_artifacts").map do |item|
        staged_path = File.join(output_path, item.fetch("path"))
        { "target" => item.fetch("target"), "path" => item.fetch("path"), "digest" => item.fetch("digest"),
          "digest_matches" => File.file?(staged_path) && Digest::SHA256.file(staged_path).hexdigest == item.fetch("digest") }
      end
      { "status" => result.fetch("status"), "output" => output_path,
        "approval_scope" => "EXTERNALLY_APPROVED", "production_approval" => false,
        "release_promotion" => false, "test_only" => false, "approval_key_ephemeral" => false,
        "external_approval_sha256" => Digest::SHA256.file(approval_path).hexdigest,
        "report_status" => report.fetch("status"), "artifact_mappings" => mappings,
        "ordinary_ruby_exclusion" => { "source" => ordinary_path,
          "excluded" => !File.exist?(File.join(output_path, "ordinary.rb")),
          "did_not_execute" => !File.exist?(File.join(ordinary_root, "ordinary-ruby-ran")) },
        "stdout" => stdout, "stderr" => stderr, "exit_code" => process.exitstatus }
    end
  end

  def run_configured_suite(relative_test, required_env, gem_root, extra_env = {})
    missing = required_env.select { |key| ENV[key].to_s.empty? || (key != "RUBYVOW_PG_URL" && !File.file?(ENV[key])) }
    return { "test" => relative_test, "status" => "UNSUPPORTED", "missing" => missing, "executed" => false } unless missing.empty?
    root = File.expand_path("../..", __dir__)
    environment = required_env.to_h { |key| [key, ENV.fetch(key)] }.merge(extra_env)
    installed_lib = File.realpath(File.join(gem_root, "lib"))
    environment["RUBYVOW_EXPECTED_GEM_ROOT"] = File.realpath(gem_root)
    inherited_rubyopt = ENV["RUBYOPT"].to_s.strip
    environment["RUBYOPT"] = [inherited_rubyopt, "-I#{installed_lib}", "-r rubyvow"].reject(&:empty?).join(" ")
    probe_code = <<~'RUBY'
      require "rubyvow"
      source = File.realpath(RubyVow::Core.method(:check).source_location.fetch(0))
      expected = File.realpath(ARGV.fetch(0))
      abort "CORE_NOT_FROM_INSTALLED_GEM=#{source}" unless source.start_with?(expected + File::SEPARATOR)
      puts "RUBYVOW_CORE=#{source}"
    RUBY
    probe_out, probe_err, probe_process = Open3.capture3(RbConfig.ruby, "-I", installed_lib, "-e", probe_code, installed_lib)
    unless probe_process.success?
      return { "test" => relative_test, "status" => "REFUTED", "missing" => [], "executed" => false,
        "exit_code" => probe_process.exitstatus, "output" => probe_out, "error" => probe_err,
        "load_provenance" => { "expected_gem_lib" => installed_lib, "verified" => false } }
    end
    test_loader = <<~'RUBY'
      expected = File.realpath(ENV.fetch("RUBYVOW_EXPECTED_GEM_ROOT"))
      features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
      abort "RUBYVOW_IN_TREE_OR_MISSING_FEATURE=#{features.inspect}" if
        features.empty? || features.any? { |path| !path.start_with?(expected + File::SEPARATOR) }
      puts "RUBYVOW_LOAD_AUDIT=PASS GEM_ROOT=#{expected} FEATURES=#{features.length}"
      load ARGV.fetch(0)
    RUBY
    stdout, stderr, process = Open3.capture3(environment, RbConfig.ruby, "-I", installed_lib, "-r", "rubyvow",
      "-e", test_loader, File.join(root, relative_test), chdir: root)
    counts = stdout.to_s.scan(/([0-9]+) runs?, ([0-9]+) assertions?, ([0-9]+) failures?, ([0-9]+) errors?, ([0-9]+) skips?/).last
    load_audit = stdout.to_s.include?("RUBYVOW_LOAD_AUDIT=PASS")
    clean = process.success? && load_audit && counts && counts[2].to_i.zero? && counts[3].to_i.zero? && counts[4].to_i.zero?
    missing_suite = counts && counts[4].to_i.positive?
    { "test" => relative_test, "status" => clean ? "TESTED" : (missing_suite ? "UNSUPPORTED" : "REFUTED"),
      "missing" => missing_suite ? ["suite skipped one or more external checks"] : [], "executed" => clean, "exit_code" => process.exitstatus,
      "output" => stdout, "error" => stderr,
      "load_provenance" => { "expected_gem_lib" => installed_lib, "probe_output" => probe_out,
        "suite_process_marker" => stdout.lines.find { |line| line.start_with?("RUBYVOW_LOAD_AUDIT=") }.to_s.strip,
        "verified" => load_audit, "test_command_load_paths" => [installed_lib],
        "in_tree_rubyvow_lib_added" => false } }
  end

  def run_in_tree_substitution_control(gem_root)
    root = File.expand_path("../..", __dir__)
    expected = File.realpath(gem_root)
    code = <<~'RUBY'
      require File.join(ARGV.fetch(0), "lib", "rubyvow")
      source = File.realpath(RubyVow::Core.method(:check).source_location.fetch(0))
      expected = File.realpath(ARGV.fetch(1))
      abort "SUBSTITUTION_GUARD_FAILED source=#{source}" if source.start_with?(expected + File::SEPARATOR)
      puts "REJECTED_IN_TREE_RUBYVOW source=#{source}"
    RUBY
    output, error, process = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), "-e", code, root, expected)
    { "status" => process.success? && output.start_with?("REJECTED_IN_TREE_RUBYVOW") ? "REJECTED_IN_TREE_RUBYVOW" : "FAILED",
      "output" => output, "error" => error, "exit_code" => process.exitstatus }
  end

  def installed_gem_tree_digest(gem_root)
    files = Dir.glob(File.join(gem_root, "{lib,exe}/**/*"), File::FNM_EXTGLOB).select { |path| File.file?(path) }.sort
    digest = Digest::SHA256.new
    files.each do |path|
      digest.update(path.delete_prefix(gem_root).tr("\\", "/"))
      digest.update("\0")
      digest.update(File.binread(path))
      digest.update("\0")
    end
    digest.hexdigest
  end

  def run_two_order_schedule(gem_root)
    script = <<~'RUBY'
      require "rubyvow"
      expected = File.realpath(ARGV.fetch(0))
      core = File.realpath(RubyVow::Core.method(:check).source_location.fetch(0))
      abort "schedule child loaded non-installed RubyVow: #{core}" unless core.start_with?(expected + File::SEPARATOR)
      names = %w[A_pay A_ship A_notification B_pay B_ship B_notification]
      dependencies = { "A_ship" => "A_pay", "A_notification" => "A_ship",
        "B_ship" => "B_pay", "B_notification" => "B_ship" }
      permutations = names.permutation.to_a
      legal, reasons = [], Hash.new(0)
      pruned = []
      permutations.each do |sequence|
        index = sequence.each_with_index.to_h
        violations = dependencies.filter_map do |after, before|
          "#{after}_before_#{before}" if index.fetch(after) < index.fetch(before)
        end.sort
        if violations.any?
          reason = violations.join("+")
          reasons[reason] += 1
          pruned << { "events" => sequence, "reason" => reason }
        else
          legal << sequence
        end
      end
      transitions = []
      legal.each_with_index do |sequence, schedule_index|
        remaining = names.dup
        choices = sequence.first(names.length - 1).map do |event_name|
          choice = remaining.index(event_name)
          remaining.delete_at(choice)
          choice
        end
        scheduler = RubyVow::Runtime::VirtualScheduler.new(
          program_digest: Digest::SHA256.file(File.join(expected, "lib/rubyvow/runtime/tasks.rb")).hexdigest,
          seed: 40 + schedule_index, max_events: names.length, choices: choices
        )
        names.each { |name| scheduler.schedule(time: 1, kind: name, payload: { "order" => name[0], "operation" => name.split("_", 2).last }) }
        result = scheduler.run
        snapshot = scheduler.snapshot
        replay_scheduler = RubyVow::Runtime::VirtualScheduler.new(
          program_digest: snapshot.fetch("program_digest"), seed: snapshot.fetch("seed"),
          max_events: snapshot.fetch("max_events"), choices: snapshot.fetch("choices")
        )
        names.each { |name| replay_scheduler.schedule(time: 1, kind: name, payload: { "order" => name[0], "operation" => name.split("_", 2).last }) }
        replay = replay_scheduler.replay(snapshot)
        trace = result.fetch("trace").map { |event| event.fetch("kind") }
        states = { "A" => "pending", "B" => "pending" }
        history = []
        notification_failures = []
        valid = result.fetch("status") == "TESTED" && trace == sequence && replay.fetch("status") == "TESTED"
        trace.each do |event|
          order, action = event.split("_", 2)
          before = states.fetch(order)
          case action
          when "pay"
            states[order] = "paid" if before == "pending"
            valid = false unless before == "pending"
          when "ship"
            states[order] = "shipped" if before == "paid"
            valid = false unless before == "paid"
          when "notification"
            valid &&= before == "shipped"
            notification_failures << { "order" => order, "exception" => "T40NotificationFailure",
              "persisted_state" => before }
          else
            valid = false
          end
          history << { "event" => event, "before" => before, "persisted_state" => states.fetch(order),
            "ever_paid" => %w[paid shipped].include?(states.fetch(order)) }
        end
        valid &&= states.values.all? { |state| state == "shipped" } && notification_failures.length == 2
        transitions << { "events" => sequence, "scheduler_status" => result.fetch("status"),
          "seed" => snapshot.fetch("seed"), "choices" => choices,
          "replay_status" => replay.fetch("status"), "history" => history,
          "notification_failures" => notification_failures, "final_states" => states, "valid" => valid }
      end
      puts JSON.generate({ "status" => transitions.all? { |item| item.fetch("valid") } ? "TESTED" : "REFUTED",
        "permutations_examined" => permutations.length, "legal_schedules" => legal.length,
        "pruned_schedules" => permutations.length - legal.length, "pruning_reasons" => reasons,
        "pruning_policy" => dependencies, "pruned_schedule_digest" => Digest::SHA256.hexdigest(JSON.generate(pruned)),
        "schedule_results" => transitions, "gem_core" => core })
    RUBY
    stdout, stderr, process = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), "-e", script, gem_root)
    result = JSON.parse(stdout)
    result.merge("stdout" => stdout, "stderr" => stderr, "exit_code" => process.exitstatus,
      "status" => process.success? ? result.fetch("status") : "REFUTED")
  rescue JSON::ParserError => error
    { "status" => "REFUTED", "permutations_examined" => 0, "legal_schedules" => 0,
      "pruned_schedules" => 0, "pruning_reasons" => {}, "stdout" => stdout.to_s,
      "stderr" => [stderr, error.message].join("\n"), "exit_code" => process&.exitstatus }
  end

  def verify_repaired_policy(gem_root, source_path, fixture_path, candidate_expression)
    policy_script = <<~'RUBY'
      require "json"
      abort "generated Ruby child received an unexpected RubyVow load path" unless
        $LOADED_FEATURES.none? { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }
      load ARGV.fetch(0)
      rows = JSON.parse(File.read(ARGV.fetch(1))).fetch("truth_table")
      Actor = Struct.new(:tenant_id, :admin, :id)
      Document = Struct.new(:tenant_id, :owner_id)
      mismatches = rows.reject do |row|
        actor = Actor.new(row.fetch("same_tenant") ? 10 : 20, row.fetch("admin"), 7)
        document = Document.new(10, row.fetch("owner") ? actor.id : actor.id + 10_000)
        DocumentPolicy.allowed?(actor, document) == row.fetch("allowed")
      end
      puts JSON.generate({ "status" => mismatches.empty? ? "TESTED" : "REFUTED", "rows" => rows.length,
        "mismatches" => mismatches.length, "runtime" => "CRuby standard library only", "rubyvow_features" => 0 })
    RUBY
    policy_stdout, policy_stderr, policy_process = Open3.capture3(RbConfig.ruby, "-e", policy_script,
      source_path, fixture_path)
    policy_result = JSON.parse(policy_stdout)

    k_script = <<~'RUBY'
      require "rubyvow"
      expected = File.realpath(ARGV.fetch(0))
      core = File.realpath(RubyVow::Core.method(:check).source_location.fetch(0))
      abort "K child loaded non-installed RubyVow: #{core}" unless core.start_with?(expected + File::SEPARATOR)
      features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
      abort "K child feature escaped installed gem: #{features.inspect}" if
        features.empty? || features.any? { |path| !path.start_with?(expected + File::SEPARATOR) }
      candidate_expression = ARGV.fetch(1)
      frozen_fixture = JSON.parse(File.read(ARGV.fetch(2)))
      frozen_expression = frozen_fixture.fetch("policy_ir")
      parameter_types = { "same_tenant" => "Bool", "admin" => "Bool", "owner" => "Bool" }
      existing = <<~RULE_SOURCE
        class Rule
          def self.allow(same_tenant, admin, owner)
            admin || (same_tenant && owner)
          end
        end
      RULE_SOURCE
      synthesized = <<~RULE_SOURCE
        class Rule
          def self.allow(same_tenant, admin, owner)
            #{candidate_expression}
          end
        end
      RULE_SOURCE
      correspondence = RubyVow::Verification::KCorrespondence.new
      existing_comparison = correspondence.check(existing, target: "Rule.allow", parameter_types: parameter_types,
        ir_override: candidate_expression)
      synthesized_comparison = correspondence.check(synthesized, target: "Rule.allow", parameter_types: parameter_types)
      admin_first_mutant = "admin || (same_tenant && owner)"
      boolean_names = %w[same_tenant admin owner]
      unless candidate_expression.match?(/\A[\w\s!&|()]+\z/) && frozen_expression.match?(/\A[\w\s!&|()]+\z/)
        abort "permission expression is outside the supported Boolean Lean translation"
      end
      lean_equivalence_source = <<~LEAN
        def frozenPolicy (same_tenant admin owner : Bool) : Bool := #{frozen_expression}
        def repairedPolicy (same_tenant admin owner : Bool) : Bool := #{candidate_expression}
        def adminFirstPolicy (same_tenant admin owner : Bool) : Bool := #{admin_first_mutant}

        theorem repairedPolicy_equivalent : forall (same_tenant admin owner : Bool),
            repairedPolicy same_tenant admin owner = frozenPolicy same_tenant admin owner := by
          intro same_tenant admin owner
          cases same_tenant <;> cases admin <;> cases owner <;> rfl

        theorem adminFirstPolicy_counterexample :
            Not (adminFirstPolicy false true false = frozenPolicy false true false) := by
          decide
      LEAN
      boolean_lean = RubyVow::Verification::Lean.new.check(lean_equivalence_source)
      existing_obligation = Array(existing_comparison[:obligations]).first || {}
      synthesized_obligation = Array(synthesized_comparison[:obligations]).first || {}
      k_comparison = { "existing_vs_synthesized" => {
          "status" => existing_comparison[:status], "reason_codes" => existing_obligation[:reason_codes],
          "counterexample" => existing_obligation[:counterexample],
          "lean_valid" => existing_obligation.dig(:evidence, :lean_valid) },
        "synthesized_correspondence" => {
          "status" => synthesized_comparison[:status], "reason_codes" => synthesized_obligation[:reason_codes],
          "lean_valid" => synthesized_obligation.dig(:evidence, :lean_valid),
          "assumptions" => synthesized_obligation[:assumptions],
          "lean_source_digest" => synthesized_obligation.dig(:evidence, :lean_source)&.then { |text| Digest::SHA256.hexdigest(text) } },
        "admin_precedence_mutation" => { "status" => existing_comparison[:status],
          "reason_codes" => existing_obligation[:reason_codes], "counterexample" => existing_obligation[:counterexample],
          "assurance" => existing_obligation[:assurance] },
        "finite_domain_lean_equivalence" => { "status" => boolean_lean[:valid] ? "PROVED" : "UNKNOWN",
          "scope" => "complete Boolean domain: 2^#{boolean_names.length} assignments",
          "assignments" => 2**boolean_names.length, "lean_valid" => boolean_lean[:valid],
          "lean_source_digest" => Digest::SHA256.hexdigest(lean_equivalence_source),
          "theorems" => %w[repairedPolicy_equivalent adminFirstPolicy_counterexample],
          "used_axioms" => boolean_lean[:used_axioms], "lean_output" => boolean_lean[:output] } }
      puts JSON.generate({ "gem_core" => core, "loaded_feature_count" => features.length, "k_comparison" => k_comparison })
    RUBY
    k_stdout, k_stderr, k_process = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), "-e",
      k_script, gem_root, candidate_expression, fixture_path)
    k_result = JSON.parse(k_stdout)
    result = policy_result.merge("k_comparison" => k_result.fetch("k_comparison"),
      "gem_core" => k_result.fetch("gem_core"), "installed_gem_feature_count" => k_result.fetch("loaded_feature_count"),
      "stdout" => policy_stdout, "stderr" => policy_stderr, "exit_code" => policy_process.exitstatus,
      "policy_child_runtime" => "CRuby standard library only", "k_child_stdout" => k_stdout,
      "k_child_stderr" => k_stderr, "k_child_exit_code" => k_process.exitstatus)
    result["status"] = "REFUTED" unless policy_process.success? && k_process.success?
    result
  rescue JSON::ParserError => error
    { "status" => "REFUTED", "rows" => 0, "mismatches" => 0,
      "stdout" => policy_stdout.to_s, "stderr" => [policy_stderr, error.message].join("\n"),
      "exit_code" => policy_process&.exitstatus,
      "k_child_stdout" => k_stdout.to_s, "k_child_stderr" => k_stderr.to_s,
      "k_child_exit_code" => k_process&.exitstatus }
  end

  def run_gem_update_invalidation(gem_root, root, initial_install_receipt)
    source_path = File.join(root, "stale-evidence.rbv")
    File.write(source_path, <<~RBV)
      # rubyvow: 1
      class Identity
        verified def self.value(x: Integer) -> Integer
          pure
          ensures result == x
          x
        end
      end
    RBV
    report_path = File.join(root, "prior-gem-report.json")
    report_script = <<~'RUBY'
      require "rubyvow"
      installed = Gem.loaded_specs.fetch("rubyvow")
      features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
      abort "prior RubyVow feature escaped installed gem: #{features.inspect}" if
        features.empty? || features.any? { |path| !path.start_with?(File.realpath(installed.full_gem_path) + File::SEPARATOR) }
      source_path = File.expand_path(ARGV.fetch(0))
      report = JSON.parse(JSON.generate(RubyVow::Core.check(source_path)))
      replay = RubyVow::EvidenceChecker.verify(source_path, report)
      File.write(ARGV.fetch(1), JSON.pretty_generate(report))
      puts JSON.generate({ "source" => File.realpath(RubyVow::Core.method(:check).source_location.fetch(0)),
        "installed_gem_root" => File.realpath(installed.full_gem_path), "installed_gem_version" => installed.version.to_s,
        "checker_digest" => report.fetch("checker_digest"), "baseline_status" => report.fetch("status"),
        "baseline_errors" => replay.fetch(:errors),
        "loaded_feature_count" => features.length })
    RUBY
    gem_home = File.dirname(File.dirname(gem_root))
    base_paths, base_paths_status = Open3.capture2(RbConfig.ruby, "-e", "puts Gem.path.join(File::PATH_SEPARATOR)")
    raise "could not read RubyGems search paths" unless base_paths_status.success?
    gem_env = { "GEM_HOME" => gem_home, "GEM_PATH" => [gem_home, base_paths.strip].join(File::PATH_SEPARATOR), "RUBYOPT" => nil }
    prior_out, prior_err, prior_status = Open3.capture3(gem_env, RbConfig.ruby,
      "-e", report_script, source_path, report_path)
    prior = JSON.parse(prior_out)
    raise "installed gem did not produce clean baseline evidence: #{prior_err} #{prior.inspect}" unless
      prior_status.success? && prior.fetch("baseline_errors").empty?

    update_package = build_and_install_updated_payload(gem_root, root)
    updated_root = update_package.fetch("gem_root")
    updated_script = <<~'RUBY'
      require "rubyvow"
      installed = Gem.loaded_specs.fetch("rubyvow")
      features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
      abort "updated RubyVow feature escaped installed gem: #{features.inspect}" if
        features.empty? || features.any? { |path| !path.start_with?(File.realpath(installed.full_gem_path) + File::SEPARATOR) }
      source_path = File.expand_path(ARGV.fetch(0))
      report = JSON.parse(File.read(ARGV.fetch(1)))
      replay = RubyVow::EvidenceChecker.verify(source_path, report)
      puts JSON.generate({ "source" => File.realpath(RubyVow::Core.method(:check).source_location.fetch(0)),
        "installed_gem_root" => File.realpath(installed.full_gem_path), "installed_gem_version" => installed.version.to_s,
        "checker_digest" => RubyVow::Core.checker_digest, "errors" => replay.fetch(:errors),
        "loaded_feature_count" => features.length })
    RUBY
    updated_out, updated_err, updated_status = Open3.capture3(gem_env, RbConfig.ruby,
      "-e", updated_script, source_path, report_path)
    updated = JSON.parse(updated_out)
    errors = updated.fetch("errors")
    valid_paths = prior.fetch("source").start_with?(File.realpath(gem_root) + File::SEPARATOR) &&
      updated.fetch("source").start_with?(File.realpath(updated_root) + File::SEPARATOR) &&
      prior.fetch("installed_gem_root") == updated.fetch("installed_gem_root") &&
      prior.fetch("installed_gem_version") == updated.fetch("installed_gem_version")
    receipts_valid = update_package.dig("build_receipt", "built") == true &&
      update_package.dig("install_receipt", "installed") == true &&
      update_package.dig("install_receipt", "installed_core_digest") == update_package.dig("build_receipt", "staged_core_digest") &&
      update_package.dig("prior_core_digest").to_s.match?(/\A[0-9a-f]{64}\z/) &&
      update_package.dig("updated_core_digest").to_s.match?(/\A[0-9a-f]{64}\z/) &&
      update_package.dig("prior_tree_digest") != update_package.dig("updated_tree_digest") &&
      update_package.dig("prior_core_digest") != update_package.dig("updated_core_digest")
    invalidated = prior_status.success? && updated_status.success? && valid_paths && receipts_valid &&
      prior.fetch("checker_digest") != updated.fetch("checker_digest") && errors.include?("CHECKER_DIGEST_MISMATCH")
    { "status" => invalidated ? "INVALIDATED" : "REFUTED", "update_kind" => "built and force-installed a revised local gem payload",
      "gem_manager_update_performed" => update_package.fetch("install_receipt").fetch("installed"),
      "second_gem_built" => update_package.fetch("build_receipt").fetch("built"),
      "initial_install_receipt" => initial_install_receipt,
      "build_receipt" => update_package.fetch("build_receipt"),
      "install_receipt" => update_package.fetch("install_receipt"),
      "updated_package_digest" => update_package.fetch("package_digest"),
      "updated_package_bytes" => update_package.fetch("package_bytes"),
      "updated_package_version" => update_package.fetch("package_version"),
      "prior_gem_tree_digest" => update_package.fetch("prior_tree_digest"),
      "updated_gem_tree_digest" => update_package.fetch("updated_tree_digest"),
      "prior_core_digest" => update_package.fetch("prior_core_digest"),
      "updated_core_digest" => update_package.fetch("updated_core_digest"),
      "install_output" => update_package.fetch("install_output"),
      "installed_gem_root" => prior.fetch("installed_gem_root"), "installed_gem_version" => prior.fetch("installed_gem_version"),
      "prior_checker_digest" => prior.fetch("checker_digest"),
      "updated_checker_digest" => updated.fetch("checker_digest"), "updated_errors" => errors,
      "prior_report" => JSON.parse(File.read(report_path)),
      "prior_report_digest" => Digest::SHA256.file(report_path).hexdigest,
      "prior_loaded_feature_count" => prior.fetch("loaded_feature_count"),
      "updated_loaded_feature_count" => updated.fetch("loaded_feature_count"),
      "prior_stdout" => prior_out, "prior_stderr" => prior_err, "updated_stdout" => updated_out,
      "updated_stderr" => updated_err, "source_before" => prior.fetch("source"),
      "source_after" => updated.fetch("source") }
  rescue StandardError => error
    { "status" => "REFUTED", "error" => "#{error.class}: #{error.message}",
      "prior_stdout" => prior_out.to_s, "prior_stderr" => prior_err.to_s,
      "updated_stdout" => updated_out.to_s, "updated_stderr" => updated_err.to_s }
  end

  def build_and_install_updated_payload(gem_root, root)
    prior_tree_digest = installed_gem_tree_digest(gem_root)
    prior_core_digest = Digest::SHA256.file(File.join(gem_root, "lib", "rubyvow", "core.rb")).hexdigest
    install_root = File.dirname(File.dirname(gem_root))
    gemspec_path = Dir.glob(File.join(install_root, "specifications", "rubyvow-*.gemspec")).fetch(0)
    specification = Gem::Specification.load(gemspec_path)
    raise "installed gemspec could not be loaded" unless specification && specification.name == "rubyvow"
    stage = File.join(root, "gem-update-stage")
    FileUtils.mkdir_p(stage)
    package_files = Dir.glob(File.join(gem_root, "**", "*"), File::FNM_DOTMATCH)
      .select { |path| File.file?(path) }
      .map { |path| path.delete_prefix(gem_root + File::SEPARATOR).tr("\\", "/") }.sort
    raise "installed gem payload is empty" if package_files.empty?
    specification.files = package_files
    package_files.each do |relative|
      source = File.join(gem_root, relative)
      destination = File.join(stage, relative)
      FileUtils.mkdir_p(File.dirname(destination))
      FileUtils.cp(source, destination)
    end
    core_path = File.join(stage, "lib", "rubyvow", "core.rb")
    File.open(core_path, "ab") { |file| file.write("\n# T40 local update revision marker\n") }
    package_path = File.join(root, "rubyvow-updated.gem")
    output = StringIO.new
    prior_stdout = $stdout
    begin
      $stdout = output
      Dir.chdir(stage) { Gem::Package.build(specification, true, false, package_path) }
    ensure
      $stdout = prior_stdout
    end
    package_digest = Digest::SHA256.file(package_path).hexdigest
    package = Gem::Package.new(package_path)
    packaged_spec = package.spec
    raise "built update package identity differs from installed gem" unless
      packaged_spec.name == specification.name && packaged_spec.version == specification.version
    raise "built update package omitted RubyVow core" unless packaged_spec.files.include?("lib/rubyvow/core.rb")
    staged_core_digest = Digest::SHA256.file(core_path).hexdigest
    build_receipt = { "built" => File.file?(package_path), "package_digest" => package_digest,
      "package_bytes" => File.size(package_path), "package_file_count" => packaged_spec.files.length,
      "package_name" => packaged_spec.name, "package_version" => packaged_spec.version.to_s,
      "staged_core_digest" => staged_core_digest, "build_output" => output.string,
      "package_path" => package_path, "origin" => "installed gem tree copied locally and one checker-source revision appended" }
    installer = Gem::Installer.at(package_path,
      install_dir: install_root, ignore_dependencies: true, force: true, wrappers: false, env_shebang: true)
    installer_result = installer.install
    actual_root = File.realpath(installer.gem_dir)
    raise "updated gem installed to unexpected tree: #{actual_root}" unless actual_root == File.realpath(gem_root)
    updated_tree_digest = installed_gem_tree_digest(actual_root)
    updated_core_digest = Digest::SHA256.file(File.join(actual_root, "lib", "rubyvow", "core.rb")).hexdigest
    installed_spec_path = File.join(install_root, "specifications", "#{specification.full_name}.gemspec")
    install_receipt = { "installed" => File.directory?(actual_root), "installer" => "Gem::Installer#install",
      "installer_result" => installer_result.to_s, "install_root" => File.realpath(install_root),
      "installed_gem_root" => actual_root, "installed_core_digest" => updated_core_digest,
      "installed_tree_digest" => updated_tree_digest, "gem_spec_path" => installed_spec_path,
      "gem_spec_digest" => File.file?(installed_spec_path) ? Digest::SHA256.file(installed_spec_path).hexdigest : nil }
    { "gem_root" => actual_root, "package_digest" => package_digest,
      "package_bytes" => File.size(package_path), "package_version" => specification.version.to_s,
      "prior_tree_digest" => prior_tree_digest, "updated_tree_digest" => updated_tree_digest,
      "prior_core_digest" => prior_core_digest, "updated_core_digest" => updated_core_digest,
      "build_receipt" => build_receipt, "install_receipt" => install_receipt,
      "install_output" => output.string }
  end

  def run_task_replay_evidence(gem_root)
    task_child = <<~'RUBY'
      require "rubyvow"
      require "digest"
      require "json"
      expected_root = File.realpath(ARGV.fetch(0))
      source = File.realpath(RubyVow::Runtime.method(:scope).source_location.fetch(0))
      task_source = File.realpath(RubyVow::Runtime::TaskScope.instance_method(:run).source_location.fetch(0))
      abort "RUBYVOW_NOT_FROM_INSTALLED_GEM" unless source.start_with?(expected_root + File::SEPARATOR)
      abort "TASK_SCOPE_NOT_FROM_INSTALLED_GEM" unless task_source.start_with?(expected_root + File::SEPARATOR)
      events = []
      release_count = 0
      resource = RubyVow::Runtime::ResourceScope.new([
        { name: "App::Store", needs: [], acquire: ->(_) { events << "store_acquired"; Object.new },
          release: ->(_store) { release_count += 1; events << "store_released" } }
      ])
      resource.run do
        task_scope = RubyVow::Runtime::TaskScope.new(limit: 2)
        task_scope.run do |scope|
          started = Queue.new
          scope.fork do |token|
            events << "sibling_started"
            started << true
            begin
              loop { token.check!; Thread.pass }
            rescue RubyVow::Runtime::TaskScopeError
              events << "sibling_cancelled"
              raise
            end
          end
          started.pop
          failed = scope.fork { |_token| events << "failing_child"; raise "controlled child failure" }
          begin
            scope.await(failed)
          rescue RuntimeError => error
            events << "failure_observed:#{error.message}"
          end
        end
        events << "scope_joined_after_cancellation" if task_scope.all_tasks_joined?
      end
      trace_program = Digest::SHA256.file(File.join(expected_root, "lib/rubyvow/runtime/tasks.rb")).hexdigest
      scheduler = RubyVow::Runtime::VirtualScheduler.new(program_digest: trace_program, seed: 41, max_events: 8, choices: [1])
      scheduler.schedule(time: 1, kind: "store_response", payload: { "order" => 1 })
      scheduler.schedule(time: 1, kind: "child_failure", payload: { "task" => 1 })
      scheduler.schedule(time: 2, kind: "task_join", payload: { "task" => 0 })
      virtual = scheduler.run
      puts JSON.generate({ "gem_source" => source, "task_source" => task_source,
        "events" => events, "resource_events" => resource.events,
        "release_count" => release_count, "virtual_status" => virtual.fetch("status"),
        "snapshot" => scheduler.snapshot })
    RUBY
    task_stdout, task_stderr, task_status = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"),
      "-e", task_child, gem_root)
    task, task_parse_error = parse_task_child_output(task_stdout)
    events = Array(task["events"])
    cancel_index = events.index("sibling_cancelled")
    failure_index = events.index("failing_child")
    join_index = events.index("scope_joined_after_cancellation")
    release_index = events.index("store_released")
    release_count = task.fetch("release_count", 0)
    snapshot = task["snapshot"]
    trace_program = snapshot.is_a?(Hash) ? snapshot["program_digest"] : nil
    replay_child = <<~'RUBY'
      require "rubyvow"
      require "json"
      program_digest = ARGV.fetch(0)
      def schedule(digest)
        RubyVow::Runtime::VirtualScheduler.new(program_digest: digest, seed: 41, max_events: 8, choices: [1])
          .schedule(time: 1, kind: "store_response", payload: { "order" => 1 })
          .schedule(time: 1, kind: "child_failure", payload: { "task" => 1 })
          .schedule(time: 2, kind: "task_join", payload: { "task" => 0 })
      end
      saved = JSON.parse(STDIN.read)
      replay = schedule(program_digest).replay(saved)
      tampered = Marshal.load(Marshal.dump(saved))
      tampered.fetch("trace").first["payload"] = { "changed" => true }
      tamper = schedule(program_digest).replay(tampered)
      extra_event = Marshal.load(Marshal.dump(saved))
      extra_event.fetch("trace") << Marshal.load(Marshal.dump(extra_event.fetch("trace").last))
        .merge("order" => extra_event.fetch("trace").length)
      extra = schedule(program_digest).replay(extra_event)
      changed = schedule("changed-#{program_digest}").replay(saved)
      puts JSON.generate({ "replay_status" => replay.fetch("status"),
        "tamper_status" => tamper.fetch("status"), "extra_event_status" => extra.fetch("status"),
        "changed_program_status" => changed.fetch("status") })
    RUBY
    if trace_program && snapshot.is_a?(Hash)
      replay_stdout, replay_stderr, replay_status = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"),
        "-e", replay_child, trace_program, stdin_data: JSON.generate(snapshot))
      replay, replay_parse_error = parse_task_child_output(replay_stdout)
      replay_process_status = replay_status.success? ? "TESTED" : "REFUTED"
    else
      replay_stdout = ""
      replay_stderr = "task child did not provide a replay snapshot"
      replay_process_status = "NOT_RUN"
      replay_parse_error = nil
      replay = {}
    end
    failure_controls = {
      "controlled_child_failure_observed" => events.count("failure_observed:controlled child failure") == 1,
      "sibling_cancelled_once" => events.count("sibling_cancelled") == 1,
      "joined_after_cancellation" => cancel_index && join_index && cancel_index < join_index,
      "store_released_once" => release_count == 1 && events.count("store_released") == 1,
      "join_before_store_release" => join_index && release_index && join_index < release_index
    }
    { "task_status" => task_status.success? && task_parse_error.nil? ? "TESTED" : "REFUTED", "task_stdout" => task_stdout,
      "task_stderr" => task_stderr, "events" => events, "resource_events" => Array(task["resource_events"]),
      "release_count" => release_count, "cancel_index" => cancel_index || -1,
      "failure_index" => failure_index || -1, "join_index" => join_index || -1,
      "release_index" => release_index || -1,
      "installed_gem_runtime" => task["gem_source"].is_a?(String) &&
        task["gem_source"].start_with?(File.realpath(gem_root) + File::SEPARATOR) &&
        task["task_source"].is_a?(String) &&
        task["task_source"].start_with?(File.realpath(gem_root) + File::SEPARATOR),
      "failure_controls" => failure_controls,
      "task_process_status" => task_status.success? ? "TESTED" : "REFUTED",
      "task_parse_error" => task_parse_error,
      "virtual_status" => task.fetch("virtual_status", "UNAVAILABLE"),
      "replay_status" => replay.fetch("replay_status", "UNAVAILABLE"),
      "tamper_status" => replay.fetch("tamper_status", "UNAVAILABLE"),
      "extra_event_status" => replay.fetch("extra_event_status", "UNAVAILABLE"),
      "changed_program_status" => replay.fetch("changed_program_status", "UNAVAILABLE"),
      "replay_stdout" => replay_stdout, "replay_stderr" => replay_stderr,
      "replay_parse_error" => replay_parse_error,
      "replay_process_status" => replay_process_status }
  end

  def parse_task_child_output(stdout)
    parsed = JSON.parse(stdout)
    return [parsed, nil] if parsed.is_a?(Hash)
    [{}, "task child JSON output must be an object"]
  rescue JSON::ParserError => error
    [{}, "#{error.class}: #{error.message}"]
  end

  def write_t40_evidence(evidence)
    root = File.expand_path("../..", __dir__)
    path = ENV["RUBYVOW_T40_EVIDENCE_FILE"]
    evidence = evidence.merge("origin" => "trusted_t40_harness") if ENV["RUBYVOW_T40_CANDIDATE_GEM"]
    directory = path ? File.dirname(path) : File.join(root, "artifacts")
    FileUtils.mkdir_p(directory)
    path ||= File.join(directory, "t40-e2e.json")
    temporary = "#{path}.tmp-#{Process.pid}-#{SecureRandom.hex(6)}"
    File.write(temporary, JSON.pretty_generate(evidence) + "\n")
    File.rename(temporary, path)
    path
  ensure
    File.delete(temporary) if temporary && File.file?(temporary)
  end
end
