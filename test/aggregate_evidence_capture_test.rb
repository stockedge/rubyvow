# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "digest"
require_relative "../work/capture-aggregate-evidence"

class AggregateEvidenceCaptureTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_captures_a_current_direct_suite_as_unreviewed_candidate_without_changing_plan
    before_plan = Digest::SHA256.file(File.join(ROOT, "work", "plan.json")).hexdigest
    Dir.mktmpdir("aggregate-evidence-capture", File.join(ROOT, "work")) do |dir|
      report_path = File.join(dir, "current-report.json")
      output_dir = File.join(dir, "evidence")
      report = valid_report
      write_report_and_replay(report_path, report)
      replay_path = replay_path_for(report_path)
      result = RubyVowAggregateEvidenceCapture.capture(report_paths: [report_path], replay_paths: { report_path => replay_path }, root: ROOT,
        output_dir: output_dir)

      assert_equal 1, result.fetch("items_captured"), result.inspect
      assert_equal 97, result.fetch("plan_item_count")
      assert_equal 54, result.fetch("direct_T_item_count")
      assert_includes result.fetch("captured_direct_T_ids"), "T32"
      assert_equal "INCOMPLETE_CAPTURE", result.fetch("coverage_status")
      assert_equal %w[T03 T05], RubyVowAggregateEvidenceCapture::MILESTONE_TESTS.fetch("V04")
      assert_equal %w[T48], RubyVowAggregateEvidenceCapture::MILESTONE_TESTS.fetch("V36")
      assert_equal 43, result.fetch("milestone_candidate_count")
      item = result.fetch("reports").first.fetch("items").first
      assert_equal "T32", item.fetch("item_id")
      assert_equal "NOT_REVIEWED", item.fetch("independent_review_status")
      refute item.fetch("approved")
      evidence = JSON.parse(File.read(File.join(output_dir, "T32.json")))
      assert_equal "CAPTURED_UNREVIEWED", evidence.fetch("status")
      assert_equal "bin/acceptance --suite t32 --target full-spec", evidence.fetch("replay_command")
      assert_equal "ruby -I lib test/conformance/T32_test.rb", evidence.fetch("observed_command")
      assert_equal({ "expected_runs" => 1, "observed_runs" => 1, "missing_runs" => 0 },
        evidence.fetch("test_execution_counts"))
      assert_equal "NOT_ASSESSED", evidence.dig("plan_acceptance", "assessment_status")
      assert_equal Digest::SHA256.file(replay_path).hexdigest, evidence.fetch("clean_replay_sha256")
      assert_equal evidence.fetch("aggregate_report_sha256"), evidence.fetch("clean_replay_input_sha256")
      v20 = JSON.parse(File.read(File.join(output_dir, "V20.json")))
      assert_equal %w[T32], v20.fetch("required_test_ids")
      assert_equal "CAPTURED_UNREVIEWED_WITH_GAPS", v20.fetch("status")
      assert_equal false, v20.fetch("complete")
      assert_equal "NOT_ASSESSED", v20.dig("plan_acceptance", "assessment_status")
      refute_empty v20.fetch("missing_milestone_specific_evidence")
      binding = evidence.fetch("source_bindings").find { |entry| entry.fetch("source_path") == "test/conformance/T32_test.rb" }
      assert_equal Digest::SHA256.file(File.join(ROOT, binding.fetch("source_path"))).hexdigest, binding.fetch("digest")
      assert_equal before_plan, Digest::SHA256.file(File.join(ROOT, "work", "plan.json")).hexdigest
      assert_equal false, result.fetch("plan_updated")
    end
  end

  def test_rejects_failed_incomplete_stale_and_tampered_aggregate_inputs
    Dir.mktmpdir("aggregate-evidence-rejections", File.join(ROOT, "work")) do |dir|
      [
        ["failed-suite", ->(report) { report["suites"].first["status"] = "REFUTED"; report["totals"]["suites_failed"] = 1 }, "suite_failed_incomplete_or_skipped"],
        ["stale-plan", ->(report) { report["plan_digest"] = "0" * 64 }, "plan_digest_stale"],
        ["stale-source", ->(report) { report["repository_manifest"][0]["digest"] = "0" * 64 }, "repository_source_inventory_stale"],
        ["bad-counts", ->(report) { report["suites"][0]["executed"] = 0; report["totals"]["tests_executed"] = 0 }, "suite_failed_incomplete_or_skipped"]
      ].each do |name, mutate, expected_reason|
        report = valid_report
        mutate.call(report)
        path = File.join(dir, "#{name}.json")
        write_report_and_replay(path, report)
        result = RubyVowAggregateEvidenceCapture.capture(report_paths: [path], replay_paths: { path => replay_path_for(path) }, root: ROOT,
          output_dir: File.join(dir, "out-#{name}"))
        rejected = result.fetch("reports").first
        assert_equal "REJECTED", rejected.fetch("status"), name
        if %w[stale-plan stale-source].include?(name)
          assert_equal expected_reason, rejected.fetch("reason"), name
        else
          assert_equal "no_passing_replay_matched_direct_T_suite", rejected.fetch("reason"), name
          assert_equal expected_reason, rejected.fetch("excluded_suites").first.fetch("reason"), name
        end
        refute File.exist?(File.join(dir, "out-#{name}", "T32.json")), name
      end
    end
  end

  def test_incomplete_aggregate_keeps_direct_suite_candidate_and_marks_aggregate_gap
    Dir.mktmpdir("aggregate-evidence-incomplete", File.join(ROOT, "work")) do |directory|
      report_path = File.join(directory, "incomplete.json")
      report = valid_report
      report["status"] = "UNKNOWN"
      report["complete"] = false
      write_report_and_replay(report_path, report)
      output_dir = File.join(directory, "out")
      result = RubyVowAggregateEvidenceCapture.capture(report_paths: [report_path],
        replay_paths: { report_path => replay_path_for(report_path) }, root: ROOT, output_dir: output_dir)
      evidence = JSON.parse(File.read(File.join(output_dir, "T32.json")))
      assert_equal 1, result.fetch("items_captured")
      assert_equal "UNKNOWN", evidence.fetch("aggregate_status")
      assert_equal false, evidence.fetch("aggregate_complete")
      refute evidence.fetch("approved")
      assert_equal "INCOMPLETE_CAPTURE", result.fetch("coverage_status")
    end
  end

  def test_partial_aggregate_retains_replayed_passes_and_excludes_unsupported_direct_suites
    Dir.mktmpdir("aggregate-evidence-partial", File.join(ROOT, "work")) do |directory|
      report_path = File.join(directory, "partial.json")
      report = valid_report
      unsupported = valid_report("t15").fetch("suites").first
      unsupported.merge!("status" => "UNSUPPORTED", "executed" => 0, "unexecuted_suites" => 1,
        "unexecuted_tests" => 1, "skipped" => 1, "output" => "", "error" => "")
      unsupported["evidence_digest"] = Digest::SHA256.hexdigest("")
      log = %w[command output error exit_code expected executed failed skipped].to_h { |key| [key, unsupported.fetch(key)] }
      unsupported["execution_log_digest"] = Digest::SHA256.hexdigest(JSON.generate(log))
      report["suites"] << unsupported
      report["status"] = "UNKNOWN"
      report["complete"] = false
      report["totals"].merge!("suites_expected" => 2, "suites_executed" => 1, "suites_unexecuted" => 1,
        "tests_expected_known" => 2, "tests_executed" => 1, "tests_unexecuted_known" => 1,
        "unknown_test_count_suites" => 0)
      write_report_and_replay(report_path, report)
      output_dir = File.join(directory, "out")
      result = RubyVowAggregateEvidenceCapture.capture(report_paths: [report_path],
        replay_paths: { report_path => replay_path_for(report_path) }, root: ROOT, output_dir: output_dir)
      row = result.fetch("reports").first
      assert_equal "PARTIAL_CAPTURE", row.fetch("status")
      assert_equal "UNKNOWN", row.fetch("aggregate_status")
      assert_equal false, row.fetch("aggregate_complete")
      assert_equal ["T32"], row.fetch("items").map { |entry| entry.fetch("item_id") }
      assert_equal "T15", row.fetch("excluded_suites").first.fetch("item_id")
      assert_equal "suite_failed_incomplete_or_skipped", row.fetch("excluded_suites").first.fetch("reason")
      assert_equal ["T32"], result.fetch("captured_direct_T_ids")
      refute File.exist?(File.join(output_dir, "T15.json"))
    end
  end

  def test_rejects_duplicate_item_evidence_across_reports
    Dir.mktmpdir("aggregate-evidence-duplicate", File.join(ROOT, "work")) do |dir|
      paths = 2.times.map do |n|
        path = File.join(dir, "#{n}.json")
        write_report_and_replay(path, valid_report)
        path
      end
      result = RubyVowAggregateEvidenceCapture.capture(report_paths: paths,
        replay_paths: paths.to_h { |path| [path, replay_path_for(path)] }, root: ROOT,
        output_dir: File.join(dir, "out"))
      assert_equal 0, result.fetch("items_captured", -1), result.inspect
      assert result.fetch("reports").all? { |report| report.fetch("status") == "REJECTED" }
    end
  end

  def test_t35_capture_binds_all_direct_test_files_and_lean_sources
    tests = RubyVow::Acceptance::T35_TESTS
    command = tests.map { |path| "ruby -I lib #{path}" }.join(" && ")
    assert_equal tests, RubyVowAggregateEvidenceCapture.parse_direct_test_command("t35", command)
    assert_nil RubyVowAggregateEvidenceCapture.parse_direct_test_command("t35", command.sub(" && ", "")),
      "a partial T35 command must not be captured"

    source_manifest = RubyVowAggregateEvidenceCapture.source_manifest_for_suite("t35", tests, ROOT)
    assert_equal RubyVow::Acceptance::T35_LEAN_SOURCES.sort,
      source_manifest.map { |entry| entry.fetch("source_path") }.grep(/\Alean\//).sort

    Dir.mktmpdir("aggregate-t35-capture", File.join(ROOT, "work")) do |directory|
      report_path = File.join(directory, "report.json")
      write_report_and_replay(report_path, valid_report("t35"))
      result = RubyVowAggregateEvidenceCapture.capture(report_paths: [report_path],
        replay_paths: { report_path => replay_path_for(report_path) }, root: ROOT,
        output_dir: File.join(directory, "evidence"))
      assert_equal "CAPTURED_UNREVIEWED", result.dig("reports", 0, "status"), result.inspect
      evidence = JSON.parse(File.read(File.join(directory, "evidence", "T35.json")))
      assert_equal command, evidence.fetch("observed_command")
      assert_equal RubyVow::Acceptance::T35_LEAN_SOURCES.sort,
        evidence.fetch("source_bindings").map { |entry| entry.fetch("source_path") }.grep(/\Alean\//).sort
    end
  end

  def test_rejects_missing_stale_or_mismatched_clean_replay
    Dir.mktmpdir("aggregate-evidence-replay-gap", File.join(ROOT, "work")) do |directory|
      report_path = File.join(directory, "report.json")
      write_report_and_replay(report_path, valid_report)
      missing = RubyVowAggregateEvidenceCapture.capture(report_paths: [report_path], root: ROOT,
        output_dir: File.join(directory, "missing"))
      assert_equal "clean_replay_missing", missing.dig("reports", 0, "reason")

      replay_path = replay_path_for(report_path)
      replay = JSON.parse(File.read(replay_path))
      replay["input_digest"] = "0" * 64
      File.write(replay_path, JSON.generate(replay))
      stale = RubyVowAggregateEvidenceCapture.capture(report_paths: [report_path],
        replay_paths: { report_path => replay_path }, root: ROOT, output_dir: File.join(directory, "stale"))
      assert_equal "clean_replay_invalid", stale.dig("reports", 0, "excluded_suites", 0, "reason")

      write_report_and_replay(report_path, valid_report)
      replay_path = replay_path_for(report_path)
      replay = JSON.parse(File.read(replay_path))
      replay.fetch("replayed_suites").first["rerun_executed"] = 0
      File.write(replay_path, JSON.generate(replay))
      mismatch = RubyVowAggregateEvidenceCapture.capture(report_paths: [report_path],
        replay_paths: { report_path => replay_path }, root: ROOT, output_dir: File.join(directory, "mismatch"))
      assert_equal "clean_replay_mismatch", mismatch.dig("reports", 0, "excluded_suites", 0, "reason")
      refute File.exist?(File.join(directory, "mismatch", "T32.json"))
    end
  end

  private

  def valid_report(name = "t32")
    inventory = RubyVow::Acceptance.source_inventory(root: ROOT)
    manifest_digest = RubyVow::Acceptance.source_inventory_digest(inventory)
    item = JSON.parse(File.read(File.join(ROOT, "work", "plan.json"))).fetch("items").find { |row| row.fetch("id") == name.upcase }
    test_paths = name == "t35" ? RubyVow::Acceptance::T35_TESTS : ["test/conformance/#{name.upcase}_test.rb"]
    source_manifest = RubyVowAggregateEvidenceCapture.source_manifest_for_suite(name, test_paths, ROOT)
    test_manifest_digest = Digest::SHA256.hexdigest(source_manifest.map { |row| "#{row.fetch('source_path')}:#{row.fetch('digest')}" }.join("\n"))
    suite = {
      "name" => name, "status" => "TESTED", "expected" => 1, "executed" => 1,
      "unexecuted_suites" => 0, "unexecuted_tests" => 0, "assertions" => 4,
      "failed" => 0, "skipped" => 0, "output" => "1 runs, 4 assertions, 0 failures, 0 errors, 0 skips\n",
      "error" => "", "evidence_digest" => nil, "test_manifest_digest" => test_manifest_digest,
      "command" => test_paths.map { |path| "ruby -I lib #{path}" }.join(" && "), "exit_code" => 0
    }
    suite["evidence_digest"] = Digest::SHA256.hexdigest(suite.fetch("output") + suite.fetch("error"))
    log = %w[command output error exit_code expected executed failed skipped].to_h { |key| [key, suite.fetch(key)] }
    suite["execution_log_digest"] = Digest::SHA256.hexdigest(JSON.generate(log))
    {
      "schema" => 3, "run_id" => "fixture-parser-test", "target" => "full-spec",
      "status" => "TESTED", "complete" => true, "source_digest" => manifest_digest,
      "repository_manifest" => inventory, "repository_manifest_digest" => manifest_digest,
      "plan_digest" => Digest::SHA256.file(File.join(ROOT, "work", "plan.json")).hexdigest,
      "suites" => [suite],
      "totals" => { "suites_expected" => 1, "suites_executed" => 1, "suites_unexecuted" => 0,
        "suites_failed" => 0, "tests_expected_known" => 1, "tests_executed" => 1,
        "tests_unexecuted_known" => 0, "tests_failed" => 0, "unknown_test_count_suites" => 0 }
    }
  end

  def replay_path_for(report_path)
    "#{report_path}.replay.json"
  end

  def write_report_and_replay(report_path, report)
    bytes = JSON.generate(report)
    File.write(report_path, bytes)
    suites = report.fetch("suites").select { |suite| suite.fetch("status") == "TESTED" }.map do |suite|
      { "name" => suite.fetch("name"), "saved_status" => suite.fetch("status"), "rerun_status" => suite.fetch("status"),
        "saved_expected" => suite.fetch("expected"), "rerun_expected" => suite.fetch("expected"),
        "saved_executed" => suite.fetch("executed"), "rerun_executed" => suite.fetch("executed"),
        "saved_failed" => suite.fetch("failed"), "rerun_failed" => suite.fetch("failed"),
        "saved_skipped" => suite.fetch("skipped"), "rerun_skipped" => suite.fetch("skipped"),
        "saved_test_manifest_digest" => suite.fetch("test_manifest_digest"),
        "rerun_test_manifest_digest" => suite.fetch("test_manifest_digest") }
    end
    replay = { "schema" => 1, "status" => "REPLAY_INCOMPLETE", "input_digest" => Digest::SHA256.hexdigest(bytes),
      "run_id" => report.fetch("run_id"), "clean" => true, "replayed_suites" => suites }
    File.write(replay_path_for(report_path), JSON.generate(replay))
  end
end
