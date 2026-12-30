# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "digest"
require "tmpdir"
require "fileutils"
require "open3"
require "rbconfig"
require_relative "../work/collect-evidence"
require_relative "../lib/rubyvow/ledger"

class V00EvidenceCaptureTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_capture_binds_raw_and_normalized_sources_and_preserves_verifying_through_generation
    Dir.mktmpdir("rubyvow-v00-evidence") do |root|
      prepare_root(root)
      plan_path = File.join(root, "work", "plan.json")
      plan = JSON.parse(File.read(plan_path))
      ledger_path = File.join(root, "WORK_LEDGER.md")
      plan_binding = {
        "plan_path" => "work/plan.json", "plan_sha256" => Digest::SHA256.file(plan_path).hexdigest,
        "ledger_path" => "WORK_LEDGER.md", "ledger_sha256" => Digest::SHA256.file(ledger_path).hexdigest,
        "state" => "TODO", "evidence_is_empty" => true
      }
      digest = "a" * 64
      bindings = [
        { "source_path" => "WORK_LEDGER.md", "sha256" => digest, "canonical_lf_sha256" => digest },
        { "source_path" => "work/plan.json", "sha256" => digest, "canonical_lf_sha256" => digest }
      ]
      candidate_path = File.join(root, "artifacts", "candidate.json")
      independent_path = File.join(root, "artifacts", "independent.json")
      FileUtils.mkdir_p(File.dirname(candidate_path))
      File.write(candidate_path, JSON.pretty_generate(report(plan_binding, bindings)))
      File.write(independent_path, JSON.pretty_generate(report(plan_binding, bindings)))

      summary = RubyVowEvidenceAudit.send(:capture_v00, root, plan_path, plan,
        plan.fetch("items").find { |item| item.fetch("id") == "V00" },
        candidate_path: candidate_path, independent_path: independent_path)

      assert_equal "CAPTURED_UNREVIEWED", summary.fetch("status")
      assert_equal false, summary.fetch("approved")
      assert_equal "VERIFYING_ONLY", summary.fetch("plan_state_effect")
      assert_equal true, summary.fetch("source_manifest").fetch("all_raw_sources_match")
      assert_equal true, summary.fetch("source_manifest").fetch("all_canonical_sources_match")
      assert_equal 2, summary.fetch("source_manifest").fetch("raw_match_count")
      assert_equal 11, summary.fetch("obligations").fetch("expected")
      assert_equal 11, summary.fetch("obligations").fetch("observed")
      assert_equal "VERIFYING", summary.fetch("plan_state")

      item = JSON.parse(File.read(plan_path)).fetch("items").find { |entry| entry.fetch("id") == "V00" }
      assert_equal "VERIFYING", item.fetch("state")
      evidence_path = File.join(root, item.fetch("evidence").fetch("path"))
      assert_equal item.fetch("evidence").fetch("sha256"), Digest::SHA256.file(evidence_path).hexdigest
      assert_includes File.read(ledger_path), "| V00 | VERIFYING |"

      stdout, stderr, status = Open3.capture3(RbConfig.ruby, File.join(root, "work", "generate-plan.rb"), chdir: root)
      assert status.success?, "#{stderr}\n#{stdout}"
      assert_equal "VALID", RubyVow::Ledger.validate_repository(root: root).fetch("status")
      generated_item = JSON.parse(File.read(plan_path)).fetch("items").find { |entry| entry.fetch("id") == "V00" }
      assert_equal "VERIFYING", generated_item.fetch("state")
      assert_equal item.fetch("evidence"), generated_item.fetch("evidence")
      assert_includes File.read(ledger_path), "| V00 | VERIFYING |"
    end
  end

  def test_independent_report_binding_mismatch_is_retained_as_gap
    Dir.mktmpdir("rubyvow-v00-evidence-gap") do |root|
      prepare_root(root)
      plan_path = File.join(root, "work", "plan.json")
      plan = JSON.parse(File.read(plan_path))
      plan_binding = {
        "plan_sha256" => Digest::SHA256.file(plan_path).hexdigest,
        "ledger_sha256" => Digest::SHA256.file(File.join(root, "WORK_LEDGER.md")).hexdigest,
        "state" => "TODO", "evidence_is_empty" => true
      }
      other_binding = plan_binding.merge("plan_sha256" => "b" * 64)
      bindings = [{ "source_path" => "work/plan.json", "sha256" => "a" * 64, "canonical_lf_sha256" => "a" * 64 }]
      candidate_path = File.join(root, "candidate.json")
      independent_path = File.join(root, "independent.json")
      File.write(candidate_path, JSON.pretty_generate(report(plan_binding, bindings)))
      File.write(independent_path, JSON.pretty_generate(report(other_binding, bindings)))

      summary = RubyVowEvidenceAudit.send(:capture_v00, root, plan_path, plan,
        plan.fetch("items").find { |item| item.fetch("id") == "V00" },
        candidate_path: candidate_path, independent_path: independent_path)

      assert_equal "VERIFYING_WITH_GAPS", summary.fetch("status")
      assert_equal false, summary.fetch("complete")
      assert_equal "REPORT_METADATA_MISMATCH", summary.fetch("independent_binding")
      assert_equal false, summary.fetch("pre_transition_binding").fetch("independent_report_match")
      assert_equal "VERIFYING", JSON.parse(File.read(plan_path)).fetch("items").find { |entry| entry.fetch("id") == "V00" }.fetch("state")
    end
  end

  def test_altered_fixture_manifest_blocks_verified_matching
    Dir.mktmpdir("rubyvow-v00-fixture-gap") do |root|
      prepare_root(root)
      plan_path = File.join(root, "work", "plan.json")
      plan = JSON.parse(File.read(plan_path))
      plan_binding = {
        "plan_sha256" => Digest::SHA256.file(plan_path).hexdigest,
        "ledger_sha256" => Digest::SHA256.file(File.join(root, "WORK_LEDGER.md")).hexdigest,
        "state" => "TODO", "evidence_is_empty" => true
      }
      bindings = [{ "source_path" => "work/plan.json", "sha256" => "a" * 64, "canonical_lf_sha256" => "a" * 64 }]
      candidate = report(plan_binding, bindings)
      independent = report(plan_binding, bindings)
      independent.fetch("unchanged_app_baseline")["fixture_manifest_sha256"] = "b" * 64
      candidate_path = File.join(root, "candidate.json")
      independent_path = File.join(root, "independent.json")
      File.write(candidate_path, JSON.pretty_generate(candidate))
      File.write(independent_path, JSON.pretty_generate(independent))

      summary = RubyVowEvidenceAudit.send(:capture_v00, root, plan_path, plan,
        plan.fetch("items").find { |item| item.fetch("id") == "V00" },
        candidate_path: candidate_path, independent_path: independent_path)

      assert_equal "VERIFYING_WITH_GAPS", summary.fetch("status")
      assert_equal false, summary.fetch("complete")
      assert_equal false, summary.fetch("unchanged_app_baseline").fetch("fixture_manifest_match")
      assert_equal "VERIFYING", summary.fetch("plan_state")
    end
  end

  private

  def prepare_root(root)
    FileUtils.mkdir_p(File.join(root, "work"))
    FileUtils.cp(File.join(ROOT, "work", "plan.json"), File.join(root, "work", "plan.json"))
    FileUtils.cp(File.join(ROOT, "work", "spec-traceability.json"), File.join(root, "work", "spec-traceability.json"))
    FileUtils.cp(File.join(ROOT, "work", "generate-plan.rb"), File.join(root, "work", "generate-plan.rb"))
    FileUtils.cp(File.join(ROOT, "WORK_LEDGER.md"), File.join(root, "WORK_LEDGER.md"))
    plan_path = File.join(root, "work", "plan.json")
    plan = JSON.parse(File.read(plan_path))
    v00 = plan.fetch("items").find { |item| item.fetch("id") == "V00" }
    v00["state"] = "TODO"
    v00["evidence"] = nil
    File.write(plan_path, JSON.pretty_generate(plan) + "\n")
    RubyVowEvidenceAudit.send(:update_ledger_states, root, plan.fetch("items"))
  end

  def report(plan_binding, source_bindings)
    { "schema" => 1, "kind" => "v00_baseline_candidate", "status" => "CAPTURED_UNREVIEWED",
      "complete" => true, "approved" => false, "plan_state_effect" => "NONE",
      "plan_binding" => plan_binding, "source_bindings" => source_bindings,
      "test_execution" => { "status" => 0, "test_counts" => { "runs" => 11, "assertions" => 57,
        "failures" => 0, "errors" => 0, "skips" => 0 } },
      "bootstrap_replay" => { "status" => "READY", "exit_code" => 0 },
      "unchanged_app_baseline" => { "status" => "VERIFIED", "fixture_file_count" => 14,
        "fixture_manifest_sha256" => "c" * 64, "source_unchanged_after_run" => true,
        "controls" => { "rubyvow_loaded" => false, "cross_tenant_admin" => { "status" => 403, "db_state" => "pending" },
          "same_tenant_owner" => { "status" => 204, "db_state" => "approved" },
          "unsafe_mutant_control" => { "status" => 204, "db_state" => "approved" } } } }
  end
end
