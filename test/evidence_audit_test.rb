# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "fileutils"
require "rbconfig"
require_relative "../work/collect-evidence"

class EvidenceAuditTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_repository_audit_covers_inventory_without_claiming_completion
    result = RubyVowEvidenceAudit.collect(root: ROOT)

    assert_equal 97, result.fetch("item_count")
    assert_equal 0, result.fetch("done_count")
    assert_equal 97, result.fetch("items").length
    assert result.fetch("items").all? { |item| item.fetch("assessment") == "open" }
    t01 = result.fetch("items").find { |item| item.fetch("id") == "T01" }
    assert_equal "VALID", t01.fetch("evidence_check").fetch("status")

    stale_or_uncaptured = result.fetch("reports").select { |report| !report.fetch("source_digest_captured") || report.fetch("manifest_mismatches").positive? }
    refute_empty stale_or_uncaptured
  end

  def test_audit_uses_fixture_reports_and_rejects_absent_checkout_evidence
    Dir.mktmpdir("rubyvow-evidence-fixture") do |root|
      FileUtils.mkdir_p(File.join(root, "work"))
      FileUtils.mkdir_p(File.join(root, "artifacts"))
      item = { "id" => "T01", "state" => "VERIFYING", "evidence" => {
        "path" => "work/evidence/T01.json", "sha256" => "f" * 64,
        "command" => "bin/acceptance --suite t01 --target full-spec", "exit_code" => 0,
        "expected_obligations" => 2, "observed_obligations" => 2
      } }
      File.write(File.join(root, "work", "plan.json"), JSON.generate("target" => "full-spec", "items" => [item]))
      report = { "status" => "TESTED", "complete" => true, "source_digest" => "a" * 64,
        "suites" => [{ "name" => "t01", "status" => "TESTED", "expected" => 2,
          "executed" => 2, "assertions" => 5, "failed" => 0, "skipped" => 0 }] }
      File.write(File.join(root, "artifacts", "T01.json"), JSON.generate(report))

      missing = RubyVowEvidenceAudit.collect(root: root, external_artifacts: File.join(root, "none"))
      assert_equal "MISSING_FILE", missing.fetch("items").first.fetch("evidence_check").fetch("status")
      assert_equal ["repo/T01.json"], missing.fetch("items").first.fetch("direct_report_labels")

      evidence_path = File.join(root, "work", "evidence", "T01.json")
      FileUtils.mkdir_p(File.dirname(evidence_path))
      File.write(evidence_path, JSON.generate("kind" => "task_evidence_summary", "item_id" => "T01"))
      item.fetch("evidence")["sha256"] = Digest::SHA256.file(evidence_path).hexdigest
      File.write(File.join(root, "work", "plan.json"), JSON.generate("target" => "full-spec", "items" => [item]))
      present = RubyVowEvidenceAudit.collect(root: root, external_artifacts: File.join(root, "none"))
      assert_equal "VALID", present.fetch("items").first.fetch("evidence_check").fetch("status")
    end
  end

  def test_report_summary_excludes_machine_paths_and_raw_output
    json = JSON.generate(RubyVowEvidenceAudit.collect(root: ROOT))

    refute_match(/[A-Za-z]:[\\\/]/, json)
    refute_includes json, "\"output\""
    refute_includes json, "repository_manifest"
    refute_includes json, "initial_install_receipt"
  end

  def test_evidence_line_endings_and_digest_are_lf_stable
    attributes = File.read(File.join(ROOT, ".gitattributes"))
    assert_includes attributes, "work/evidence/*.json text eol=lf"
    evidence_files = Dir[File.join(ROOT, "work", "evidence", "*.json")]
    refute_empty evidence_files
    evidence_files.each { |path| refute_includes File.binread(path), "\r", File.basename(path) }
    bytes = File.binread(File.join(ROOT, "work", "evidence", "T01.json"))
    item = JSON.parse(File.read(File.join(ROOT, "work", "plan.json"))).fetch("items").find { |entry| entry.fetch("id") == "T01" }
    assert_equal item.fetch("evidence").fetch("sha256"), Digest::SHA256.hexdigest(bytes)
  end

  def test_clean_git_checkouts_keep_evidence_digest_with_both_autocrlf_values
    Dir.mktmpdir("rubyvow-evidence-eol") do |directory|
      seed = File.join(directory, "seed")
      FileUtils.mkdir_p(File.join(seed, "work", "evidence"))
      FileUtils.cp(File.join(ROOT, ".gitattributes"), File.join(seed, ".gitattributes"))
      FileUtils.cp(File.join(ROOT, "work", "plan.json"), File.join(seed, "work", "plan.json"))
      Dir[File.join(ROOT, "work", "evidence", "*.json")].each do |path|
        FileUtils.cp(path, File.join(seed, "work", "evidence", File.basename(path)))
      end
      git!("init", seed)
      git!("-C", seed, "config", "user.name", "Evidence Test")
      git!("-C", seed, "config", "user.email", "evidence-test@invalid.example")
      git!("-C", seed, "add", ".gitattributes", "work/plan.json", "work/evidence")
      git!("-C", seed, "commit", "-m", "fixture")

      %w[true false].each do |autocrlf|
        checkout = File.join(directory, "checkout-#{autocrlf}")
        git!("-c", "core.autocrlf=#{autocrlf}", "clone", "--local", seed, checkout)
        git!("-C", checkout, "config", "core.autocrlf", autocrlf)
        git!("-C", checkout, "checkout", "--force", "HEAD")
        plan = JSON.parse(File.read(File.join(checkout, "work", "plan.json")))
        plan.fetch("items").each do |entry|
          evidence = entry["evidence"]
          next unless evidence && evidence.fetch("path").start_with?("work/evidence/")
          bytes = File.binread(File.join(checkout, evidence.fetch("path")))
          assert_equal evidence.fetch("sha256"), Digest::SHA256.hexdigest(bytes), "#{entry.fetch('id')} core.autocrlf=#{autocrlf}"
          refute_includes bytes, "\r", "#{entry.fetch('id')} core.autocrlf=#{autocrlf}"
        end
        assert_empty git!("-C", checkout, "status", "--porcelain").strip, "core.autocrlf=#{autocrlf}"
      end
    end
  end

  def test_plan_has_the_specified_independent_prerequisites
    items = JSON.parse(File.read(File.join(ROOT, "work", "plan.json"))).fetch("items").to_h { |item| [item.fetch("id"), item] }
    expected = {
      "V05" => %w[V04 V34], "V29" => %w[V06 V30], "V30" => %w[V17],
      "V31" => %w[V13 V06 V30], "V32" => %w[V22 V29 V30], "V33" => %w[V20 V32],
      "V34" => %w[V04], "V35" => %w[V15 V17 V23],
      "V36" => %w[V08 V11 V23 V25 V27 V34 V35]
    }
    expected.each { |id, deps| assert_equal deps, items.fetch(id).fetch("depends_on"), id }
  end

  def test_generator_reproduces_the_prerequisite_dag_in_a_temporary_copy
    Dir.mktmpdir("rubyvow-plan-regeneration") do |root|
      FileUtils.mkdir_p(File.join(root, "work"))
      FileUtils.cp(File.join(ROOT, "work", "plan.json"), File.join(root, "work", "plan.json"))
      FileUtils.cp(File.join(ROOT, "work", "spec-traceability.json"), File.join(root, "work", "spec-traceability.json"))
      FileUtils.cp(File.join(ROOT, "work", "generate-plan.rb"), File.join(root, "work", "generate-plan.rb"))
      File.write(File.join(root, "WORK_LEDGER.md"), File.read(File.join(ROOT, "WORK_LEDGER.md")))

      before = JSON.parse(File.read(File.join(root, "work", "plan.json"))).fetch("items").to_h { |item| [item.fetch("id"), item] }
      _out, err, status = Open3.capture3(RbConfig.ruby, File.join(root, "work", "generate-plan.rb"), chdir: root)
      assert status.success?, err
      regenerated = JSON.parse(File.read(File.join(root, "work", "plan.json"))).fetch("items").to_h { |item| [item.fetch("id"), item] }
      assert_equal %w[V06 V30], regenerated.fetch("V29").fetch("depends_on")
      assert_equal %w[V17], regenerated.fetch("V30").fetch("depends_on")
      assert_equal %w[V04 V34], regenerated.fetch("V05").fetch("depends_on")
      assert_equal "VERIFYING", regenerated.fetch("T01").fetch("state")
      assert_equal before.fetch("T01").fetch("evidence"), regenerated.fetch("T01").fetch("evidence")
      assert_equal "ruby work/collect-evidence.rb --capture V01", regenerated.fetch("V01").fetch("command")
    end
  end

  def test_capture_records_summary_and_preserves_non_done_state
    Dir.mktmpdir("rubyvow-task-capture") do |root|
      FileUtils.mkdir_p(File.join(root, "work"))
      FileUtils.mkdir_p(File.join(root, "bin"))
      plan = JSON.parse(File.read(File.join(ROOT, "work", "plan.json")))
      plan.fetch("items").find { |entry| entry.fetch("id") == "T01" }["evidence"] = nil
      File.write(File.join(root, "work", "plan.json"), JSON.pretty_generate(plan))
      fake_acceptance = <<~RUBY
        require "json"
        suite = { "name" => "t01", "status" => "TESTED", "expected" => 2, "executed" => 2,
          "assertions" => 5, "failed" => 0, "skipped" => 0, "test_manifest_digest" => "b" * 64 }
        puts JSON.generate("status" => "TESTED", "complete" => true,
          "source_digest" => "a" * 64, "suites" => [suite])
      RUBY
      File.write(File.join(root, "bin", "acceptance"), fake_acceptance)

      summary = RubyVowEvidenceAudit.capture("T01", root: root)
      saved_plan = JSON.parse(File.read(File.join(root, "work", "plan.json")))
      item = saved_plan.fetch("items").find { |entry| entry.fetch("id") == "T01" }
      assert_equal true, summary.fetch("complete")
      assert_equal "VERIFYING", item.fetch("state")
      assert_equal 2, item.fetch("evidence").fetch("expected_obligations")
      assert_equal 2, item.fetch("evidence").fetch("observed_obligations")
      assert File.file?(File.join(root, item.fetch("evidence").fetch("path")))
      assert_empty File.binread(File.join(root, item.fetch("evidence").fetch("path"))).scan("\r")
      assert_empty File.binread(File.join(root, "work", "plan.json")).scan("\r")
      refute_equal "DONE", item.fetch("state")
      assert_equal "b" * 64, JSON.parse(File.read(File.join(root, item.fetch("evidence").fetch("path")))).fetch("source_sha256")
    end
  end

  def test_failed_capture_does_not_attach_evidence_or_mark_done
    Dir.mktmpdir("rubyvow-failed-task-capture") do |root|
      FileUtils.mkdir_p(File.join(root, "work"))
      FileUtils.mkdir_p(File.join(root, "bin"))
      plan = JSON.parse(File.read(File.join(ROOT, "work", "plan.json")))
      plan.fetch("items").find { |entry| entry.fetch("id") == "T01" }["evidence"] = nil
      File.write(File.join(root, "work", "plan.json"), JSON.pretty_generate(plan))
      File.write(File.join(root, "bin", "acceptance"), <<~RUBY)
        require "json"
        suite = { "name" => "t01", "status" => "REFUTED", "expected" => 2, "executed" => 1,
          "assertions" => 3, "failed" => 1, "skipped" => 0, "test_manifest_digest" => "b" * 64 }
        puts JSON.generate("status" => "REFUTED", "complete" => false,
          "source_digest" => "a" * 64, "suites" => [suite])
        exit 1
      RUBY

      summary = RubyVowEvidenceAudit.capture("T01", root: root)
      item = JSON.parse(File.read(File.join(root, "work", "plan.json"))).fetch("items").find { |entry| entry.fetch("id") == "T01" }
      assert_equal false, summary.fetch("complete")
      assert_equal "VERIFYING", item.fetch("state")
      assert_nil item["evidence"]
      refute File.exist?(File.join(root, "work", "evidence", "T01.json"))
    end
  end

  def test_v01_capture_keeps_missing_rails_gate_incomplete
    Dir.mktmpdir("rubyvow-v01-capture") do |root|
      %w[work bin test].each { |directory| FileUtils.mkdir_p(File.join(root, directory)) }
      plan = JSON.parse(File.read(File.join(ROOT, "work", "plan.json")))
      v01 = plan.fetch("items").find { |entry| entry.fetch("id") == "V01" }
      v01["state"] = "TODO"
      v01["evidence"] = nil
      File.write(File.join(root, "work", "plan.json"), JSON.generate(plan))
      File.write(File.join(root, "WORK_LEDGER.md"), <<~LEDGER)
        Plan target: full-spec
        <!-- RUBYVOW_PLAN_STATES_BEGIN -->
        Plan target: full-spec
        <!-- RUBYVOW_PLAN_STATES_END -->
      LEDGER
      File.write(File.join(root, "bin", "acceptance"), <<~RUBY)
        require "json"
        suite_name = ARGV.fetch(1)
        unavailable = suite_name == "t12"
        suite = { "name" => suite_name, "status" => unavailable ? "UNSUPPORTED" : "TESTED",
          "expected" => 2, "executed" => unavailable ? 0 : 2, "assertions" => 6,
          "failed" => 0, "skipped" => unavailable ? 1 : 0, "test_manifest_digest" => "a" * 64 }
        puts JSON.generate("status" => unavailable ? "UNKNOWN" : "TESTED",
          "complete" => !unavailable, "source_digest" => "b" * 64, "suites" => [suite])
        exit(unavailable ? 3 : 0)
      RUBY
      File.write(File.join(root, "test", "v01_acceptance_test.rb"), "puts '1 run, 3 assertions, 0 failures, 0 errors, 0 skips'\n")

      summary = RubyVowEvidenceAudit.capture("V01", root: root)
      saved = JSON.parse(File.read(File.join(root, "work", "plan.json")))
      item = saved.fetch("items").find { |entry| entry.fetch("id") == "V01" }
      assert_equal false, summary.fetch("complete")
      assert_equal 3, summary.dig("obligations", "observed")
      assert_equal "NOT_RUN", summary.dig("independent_check", "status")
      assert_equal "VERIFYING", item.fetch("state")
      assert_equal 4, item.dig("evidence", "expected_obligations")
      assert_equal 3, item.dig("evidence", "observed_obligations")
      assert_includes File.read(File.join(root, "WORK_LEDGER.md")), "| V01 | VERIFYING |"
      refute_includes File.binread(File.join(root, "work", "plan.json")), "\r"
      refute_includes File.binread(File.join(root, "work", "evidence", "V01.json")), "\r"
      audit = RubyVowEvidenceAudit.collect(root: root, external_artifacts: File.join(root, "none"))
      assert_equal "INVALID", audit.fetch("items").find { |entry| entry.fetch("id") == "V01" }.dig("evidence_check", "status")
    end
  end

  private

  def git!(*args)
    stdout, stderr, status = Open3.capture3("git", *args)
    assert status.success?, "git #{args.join(' ')} failed: #{stderr}\n#{stdout}"
    stdout
  end
end
