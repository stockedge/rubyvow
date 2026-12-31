# frozen_string_literal: true

require "json"
require "digest"
require "fileutils"
require "optparse"
require_relative "../lib/rubyvow/acceptance"

# Imports already-run schema-3 acceptance reports as review candidates. It
# never updates the plan and never marks evidence independently reviewed.
module RubyVowAggregateEvidenceCapture
  module_function

  # Explicit task-level coverage links derived from RubyVow-Agent sections
  # 4, 6, 8, and 8.1. A suite pass is only supporting evidence for a milestone;
  # each milestone retains its own acceptance and review gaps.
  MILESTONE_TESTS = {
    "V00" => [], "V01" => %w[T01], "V02" => %w[T02 T23], "V03" => %w[T22],
    "V04" => %w[T03 T05], "V05" => %w[T04 T06 T07 T08 T24],
    "V06" => %w[T09 T10], "V07" => %w[T11 T12 T13 T14 T21],
    "V08" => %w[T19], "V09" => %w[T15], "V10" => %w[T16 T17],
    "V11" => %w[T18 T20], "V12" => (1..54).map { |n| format("T%02d", n) },
    "V13" => %w[T25], "V14" => %w[T26], "V15" => %w[T27], "V16" => %w[T28],
    "V17" => %w[T29], "V18" => %w[T30], "V19" => %w[T31], "V20" => %w[T32],
    "V21" => %w[T33], "V22" => %w[T34], "V23" => %w[T35], "V24" => %w[T36],
    "V25" => %w[T37], "V26" => %w[T38], "V27" => %w[T39], "V28" => %w[T40],
    "V29" => %w[T41], "V30" => %w[T42], "V31" => %w[T43], "V32" => %w[T44],
    "V33" => %w[T45], "V34" => %w[T46], "V35" => %w[T47], "V36" => %w[T48],
    "V37" => %w[T49], "V38" => %w[T50], "V39" => %w[T51], "V40" => %w[T52],
    "V41" => %w[T53], "V42" => %w[T54]
  }.freeze

  def capture(report_paths:, replay_paths: {}, root: File.expand_path("..", __dir__), output_dir: "work/aggregate-evidence")
    root = File.expand_path(root)
    raise ArgumentError, "at least one aggregate report is required" if report_paths.empty?
    output_root = File.expand_path(output_dir, root)
    raise ArgumentError, "output directory must be inside repository" unless output_root.start_with?(root + File::SEPARATOR)
    raise ArgumentError, "output directory must be empty or new" if Dir.exist?(output_root) && !Dir.empty?(output_root)
    plan = JSON.parse(File.read(File.join(root, "work", "plan.json"), encoding: "UTF-8"))
    plan_items = plan.fetch("items").to_h { |item| [item.fetch("id"), item] }
    results = report_paths.map do |path|
      replay_path = replay_paths[path] || replay_paths[File.expand_path(path)]
      capture_report(path, replay_path: replay_path, root: root, output_dir: output_dir, plan_items: plan_items)
    end
    capturable_statuses = %w[CAPTURED_UNREVIEWED PARTIAL_CAPTURE]
    ids = results.select { |row| capturable_statuses.include?(row["status"]) }
      .flat_map { |row| row.fetch("items").map { |item| item.fetch("item_id") } }
    duplicate_ids = ids.tally.select { |_id, count| count > 1 }.keys
    unless duplicate_ids.empty?
      results.each do |row|
        next unless capturable_statuses.include?(row["status"])
        row["items"].each do |item|
          if duplicate_ids.include?(item.fetch("item_id"))
            item["status"] = "REJECTED"
            item["reason"] = "duplicate_direct_suite_evidence_across_inputs"
            evidence_path = item["evidence_path"] && File.join(root, item.fetch("evidence_path"))
            File.delete(evidence_path) if evidence_path && File.file?(evidence_path)
          end
        end
        row["items"].reject! { |item| item["status"] == "REJECTED" }
        row["status"] = "REJECTED" if row.fetch("items").empty?
        row["status"] = "PARTIAL_CAPTURE" unless row.fetch("items").empty?
      end
    end
    direct_plan_ids = plan.fetch("items").select { |item| item["kind"] == "test" && item["id"].match?(/\AT\d{2}\z/) }
      .map { |item| item.fetch("id") }.sort
    captured_ids = results.select { |row| capturable_statuses.include?(row["status"]) }
      .flat_map { |row| row.fetch("items").map { |item| item.fetch("item_id") } }.uniq.sort
    milestone_candidates = capture_milestones(plan.fetch("items"), results, root: root, output_dir: output_dir)
    captured_v_ids = milestone_candidates.map { |entry| entry.fetch("item_id") }.sort
    { "schema" => 1, "kind" => "aggregate_evidence_capture", "plan_updated" => false,
      "independent_review_claimed" => false, "items_captured" => results.sum { |r| r.fetch("items", []).length },
      "plan_item_count" => plan.fetch("items").length, "direct_T_item_count" => direct_plan_ids.length,
      "captured_direct_T_ids" => captured_ids,
      "unmatched_direct_T_ids" => direct_plan_ids - captured_ids,
      "coverage_status" => direct_plan_ids == captured_ids ? "COMPLETE_CAPTURE_ONLY" : "INCOMPLETE_CAPTURE",
      "milestone_candidate_count" => milestone_candidates.length, "captured_V_ids" => captured_v_ids,
      "unmatched_V_ids" => plan.fetch("items").select { |item| item["kind"] == "milestone" }.map { |item| item.fetch("id") } - captured_v_ids,
      "milestone_candidates" => milestone_candidates,
      "reports" => results }
  rescue JSON::ParserError, KeyError, Errno::ENOENT, ArgumentError => e
    { "schema" => 1, "kind" => "aggregate_evidence_capture", "plan_updated" => false,
      "status" => "REJECTED", "reason" => e.message }
  end

  def capture_report(path, replay_path:, root:, output_dir:, plan_items:)
    output_root = File.expand_path(output_dir, root)
    reject!("output_dir_must_be_inside_repository") unless output_root.start_with?(root + File::SEPARATOR)
    report_bytes = File.binread(path)
    report = JSON.parse(report_bytes.force_encoding(Encoding::UTF_8))
    reject!("clean_replay_missing") unless replay_path
    replay_bytes = File.binread(replay_path)
    replay = JSON.parse(replay_bytes.force_encoding(Encoding::UTF_8))
    current_plan_digest = Digest::SHA256.file(File.join(root, "work", "plan.json")).hexdigest
    reject!("schema_or_target_mismatch") unless report["schema"] == 3 && report["target"] == "full-spec"
    reject!("aggregate_status_invalid") unless %w[TESTED PROVED UNKNOWN REFUTED].include?(report["status"]) &&
      [true, false].include?(report["complete"])
    reject!("plan_digest_stale") unless report["plan_digest"] == current_plan_digest

    current_inventory = RubyVow::Acceptance.source_inventory(root: root)
    inventory = report.fetch("repository_manifest")
    current_manifest_digest = RubyVow::Acceptance.source_inventory_digest(current_inventory)
    reject!("repository_source_inventory_stale") unless inventory == current_inventory
    reject!("repository_manifest_digest_invalid") unless report["repository_manifest_digest"] == current_manifest_digest &&
      report["source_digest"] == current_manifest_digest

    suites = report.fetch("suites")
    reject!("suite_list_empty_or_totals_missing") unless suites.is_a?(Array) && !suites.empty? && report["totals"].is_a?(Hash)
    validate_totals!(report.fetch("totals"), suites)
    direct = suites.select { |suite| /\At\d{2}\z/.match?(suite["name"].to_s) }
    excluded = []
    candidates = direct.filter_map do |suite|
      begin
        item_id = suite.fetch("name").upcase
        item = plan_items[item_id]
        reject!("direct_suite_not_in_current_plan") unless item && item["kind"] == "test"
        validate_suite!(suite, report, root)
        validate_clean_replay!(replay, replay_bytes, report_bytes, suite)
        evidence = evidence_record(item, suite, report, report_bytes, replay_bytes, root)
        path_out = File.join(output_root, "#{item_id}.json")
        relative = relative_path(path_out, root)
        FileUtils.mkdir_p(File.dirname(path_out))
        write_atomic_lf(path_out, JSON.pretty_generate(evidence) + "\n")
        { "item_id" => item_id, "status" => "CAPTURED_UNREVIEWED", "evidence_path" => relative,
          "evidence_sha256" => Digest::SHA256.file(path_out).hexdigest,
          "independent_review_status" => "NOT_REVIEWED", "approved" => false }
      rescue CaptureRejected => error
        excluded << { "item_id" => suite["name"].to_s.upcase, "saved_status" => suite["status"].to_s,
          "reason" => error.message }
        nil
      end
    end
    if candidates.empty?
      return { "source_label" => safe_label(path, root), "report_sha256" => Digest::SHA256.hexdigest(report_bytes),
        "run_id" => report["run_id"], "status" => "REJECTED", "reason" => "no_passing_replay_matched_direct_T_suite",
        "items" => [], "excluded_suites" => excluded }
    end
    { "source_label" => safe_label(path, root), "report_sha256" => Digest::SHA256.hexdigest(report_bytes),
      "run_id" => report.fetch("run_id"), "aggregate_status" => report.fetch("status"),
      "aggregate_complete" => report.fetch("complete"),
      "status" => excluded.empty? ? "CAPTURED_UNREVIEWED" : "PARTIAL_CAPTURE",
      "items" => candidates, "excluded_suites" => excluded }
  rescue CaptureRejected => e
    { "source_label" => safe_label(path, root), "status" => "REJECTED", "reason" => e.message,
      "items" => [] }
  rescue JSON::ParserError, KeyError, Errno::ENOENT, TypeError => e
    { "source_label" => safe_label(path, root), "status" => "REJECTED",
      "reason" => "malformed_report_#{e.class.name.split('::').last}", "items" => [] }
  end

  def capture_milestones(items, report_results, root:, output_dir:)
    output_root = File.expand_path(output_dir, root)
    test_evidence = report_results.select { |report| %w[CAPTURED_UNREVIEWED PARTIAL_CAPTURE].include?(report["status"]) }
      .flat_map { |report| report.fetch("items") }.to_h do |entry|
        [entry.fetch("item_id"), entry]
      end
    items.select { |item| item["kind"] == "milestone" }.map do |item|
      id = item.fetch("id")
      required_tests = MILESTONE_TESTS.fetch(id, [])
      missing_tests = required_tests - test_evidence.keys
      tests = required_tests.filter_map do |test_id|
        evidence = test_evidence[test_id]
        next unless evidence
        path = File.expand_path(evidence.fetch("evidence_path"), root)
        { "test_id" => test_id, "evidence_path" => evidence.fetch("evidence_path"),
          "evidence_sha256" => Digest::SHA256.file(path).hexdigest,
          "aggregate_report_sha256" => JSON.parse(File.read(path)).fetch("aggregate_report_sha256"),
          "clean_replay_sha256" => JSON.parse(File.read(path)).fetch("clean_replay_sha256") }
      end
      evidence = {
        "schema" => 1, "kind" => "milestone_evidence_candidate", "item_id" => id,
        "mapping_source" => "RubyVow-Agent sections 4, 6, 8, and 8.1",
        "required_test_ids" => required_tests, "matched_test_evidence" => tests,
        "missing_test_ids" => missing_tests, "status" => missing_tests.empty? ? "CAPTURED_UNREVIEWED_WITH_GAPS" : "PARTIAL_UNREVIEWED",
        "complete" => false, "approved" => false, "plan_state_effect" => "NONE",
        "plan_acceptance" => { "requirement_ids" => item.fetch("requirement_ids"),
          "acceptance_criteria" => item.fetch("acceptance_criteria"),
          "required_evidence" => item.fetch("required_evidence"), "assessment_status" => "NOT_ASSESSED" },
        "missing_milestone_specific_evidence" => ["The linked T suites do not by themselves establish the full milestone acceptance criteria or all non-test evidence."],
        "dependencies_not_done" => item.fetch("depends_on", []).select do |dependency|
          items.find { |candidate| candidate.fetch("id") == dependency }&.fetch("state") != "DONE"
        end,
        "independent_review" => { "status" => "NOT_REVIEWED", "required_by_plan" => item.fetch("independent_check"),
          "reviewer" => nil, "approval" => "NOT_PROVIDED" }
      }
      path = File.join(output_root, "#{id}.json")
      FileUtils.mkdir_p(File.dirname(path))
      write_atomic_lf(path, JSON.pretty_generate(evidence) + "\n")
      { "item_id" => id, "status" => evidence.fetch("status"), "evidence_path" => relative_path(path, root),
        "evidence_sha256" => Digest::SHA256.file(path).hexdigest, "independent_review_status" => "NOT_REVIEWED",
        "approved" => false }
    end
  end

  def validate_clean_replay!(replay, replay_bytes, report_bytes, suite)
    reject!("clean_replay_invalid") unless replay.is_a?(Hash) && replay["schema"] == 1 &&
      replay["status"] == "REPLAY_INCOMPLETE" && replay["clean"] == true &&
      replay["input_digest"] == Digest::SHA256.hexdigest(report_bytes) && replay["replayed_suites"].is_a?(Array)
    matches = replay.fetch("replayed_suites").select { |row| row.is_a?(Hash) && row["name"] == suite.fetch("name") }
    reject!("clean_replay_suite_missing_or_duplicate") unless matches.length == 1
    row = matches.first
    fields = {
      "saved_status" => suite.fetch("status"), "rerun_status" => suite.fetch("status"),
      "saved_expected" => suite.fetch("expected"), "rerun_expected" => suite.fetch("expected"),
      "saved_executed" => suite.fetch("executed"), "rerun_executed" => suite.fetch("executed"),
      "saved_failed" => suite.fetch("failed"), "rerun_failed" => suite.fetch("failed"),
      "saved_skipped" => suite.fetch("skipped"), "rerun_skipped" => suite.fetch("skipped"),
      "saved_test_manifest_digest" => suite.fetch("test_manifest_digest"),
      "rerun_test_manifest_digest" => suite.fetch("test_manifest_digest")
    }
    reject!("clean_replay_mismatch") unless fields.all? { |key, value| row[key] == value }
    { "replay_report_sha256" => Digest::SHA256.hexdigest(replay_bytes), "suite" => suite.fetch("name"),
      "status" => "MATCHED", "test_manifest_digest" => suite.fetch("test_manifest_digest") }
  end

  def validate_totals!(totals, suites)
    expected = {
      "suites_expected" => suites.length,
      "suites_executed" => suites.count { |suite| suite.fetch("skipped").to_i.zero? },
      "suites_unexecuted" => suites.count { |suite| suite.fetch("skipped").to_i.positive? },
      "suites_failed" => suites.count { |suite| suite["status"] == "REFUTED" },
      "tests_expected_known" => suites.sum { |suite| suite.fetch("expected").to_i },
      "tests_executed" => suites.sum { |suite| suite.fetch("executed").to_i },
      "tests_unexecuted_known" => suites.sum { |suite| suite.fetch("unexecuted_tests").to_i },
      "tests_failed" => suites.sum { |suite| suite.fetch("failed").to_i },
      "unknown_test_count_suites" => suites.count { |suite| suite["status"] == "UNSUPPORTED" && suite["expected"].nil? }
    }
    reject!("aggregate_totals_mismatch") unless expected.all? { |key, value| totals[key] == value }
  end

  def validate_suite!(suite, report, root)
    reject!("suite_failed_incomplete_or_skipped") unless suite["status"] == "TESTED" &&
      suite["exit_code"] == 0 && suite["expected"].is_a?(Integer) && suite["expected"].positive? &&
      suite["executed"] == suite["expected"] && suite["failed"] == 0 && suite["skipped"] == 0 &&
      suite["unexecuted_suites"] == 0 && suite["unexecuted_tests"] == 0
    paths = parse_direct_test_command(suite.fetch("name"), suite["command"])
    reject!("non_replayable_or_non_direct_command") unless paths
    log = %w[command output error exit_code expected executed failed skipped].to_h { |key| [key, suite[key]] }
    reject!("execution_log_digest_mismatch") unless suite["execution_log_digest"] == Digest::SHA256.hexdigest(JSON.generate(log))
    reject!("suite_output_digest_mismatch") unless suite["evidence_digest"] == Digest::SHA256.hexdigest(suite.fetch("output") + suite.fetch("error"))
    rows = suite.fetch("output").to_s.scan(/^\s*(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\s*$/)
    observed = { "expected" => rows.sum { |row| row[0].to_i }, "assertions" => rows.sum { |row| row[1].to_i },
      "failed" => rows.sum { |row| row[2].to_i + row[3].to_i }, "skipped" => rows.sum { |row| row[4].to_i } }
    reject!("suite_counts_do_not_match_output") unless !rows.empty? && observed["expected"] == suite.fetch("expected") &&
      observed["assertions"] == suite.fetch("assertions") && observed["failed"] == suite.fetch("failed") &&
      observed["skipped"] == suite.fetch("skipped")

    current_manifest = source_manifest_for_suite(suite.fetch("name"), paths, root)
    expected_digest = Digest::SHA256.hexdigest(current_manifest.map { |entry| "#{entry.fetch('source_path')}:#{entry.fetch('digest')}" }.join("\n"))
    reject!("suite_source_digest_stale_or_mismatched") unless suite["test_manifest_digest"] == expected_digest
    full_manifest = report.fetch("repository_manifest").to_h { |entry| [entry.fetch("source_path"), entry.fetch("digest")] }
    mismatched_source = current_manifest.find do |entry|
      full_manifest.key?(entry.fetch("source_path")) && full_manifest[entry.fetch("source_path")] != entry.fetch("digest")
    end
    reject!("suite_source_differs_from_report_manifest:#{mismatched_source.fetch('source_path')}") if mismatched_source
  end

  def parse_direct_test_command(name, command)
    return unless name.match?(/\At\d{2}\z/) && command.is_a?(String)
    parts = command.split(" && ")
    return if parts.empty? || parts.any? { |part| !part.match?(/\Aruby -I lib test\/[A-Za-z0-9_\/.\-]+\.rb\z/) }
    paths = parts.map { |part| part.delete_prefix("ruby -I lib ") }
    expected = if name == "t35"
                 RubyVow::Acceptance::T35_TESTS
               else
                 ["test/conformance/#{name.upcase}_test.rb"]
               end
    return unless paths == expected
    paths
  end

  def source_manifest_for_suite(name, test_paths, root)
    paths = test_paths.dup
    fixture_prefix = "test/conformance/fixtures/#{name.upcase}"
    fixtures = Dir[File.join(root, "#{fixture_prefix}*")].select { |path| File.file?(path) }.map { |path| relative_path(path, root) }
    fixtures.concat(Dir[File.join(root, "test/fixtures/**/*")].select { |path| File.file?(path) }.map { |path| relative_path(path, root) })
    paths.concat(fixtures)
    paths << "upstream.lock.json"
    paths.concat(Dir[File.join(root, "lib/rubyvow/**/*.rb")].select { |path| File.file?(path) }.map { |path| relative_path(path, root) })
    paths.concat(RubyVow::Acceptance::T35_LEAN_SOURCES) if name == "t35"
    paths.uniq.sort.map do |relative|
      absolute = File.join(root, relative)
      reject!("suite_source_missing") unless File.file?(absolute)
      { "source_path" => relative, "digest" => Digest::SHA256.file(absolute).hexdigest }
    end
  end

  def evidence_record(item, suite, report, report_bytes, replay_bytes, root)
    paths = parse_direct_test_command(suite.fetch("name"), suite.fetch("command"))
    bindings = source_manifest_for_suite(suite.fetch("name"), paths, root)
    checker_bindings = bindings.select { |entry| entry.fetch("source_path").start_with?("lib/rubyvow/") }
    {
      "schema" => 1, "kind" => "aggregate_direct_suite_evidence_candidate", "item_id" => item.fetch("id"),
      "plan_digest" => report.fetch("plan_digest"), "aggregate_report_sha256" => Digest::SHA256.hexdigest(report_bytes),
      "clean_replay_sha256" => Digest::SHA256.hexdigest(replay_bytes),
      "clean_replay_input_sha256" => Digest::SHA256.hexdigest(report_bytes),
      "aggregate_run_id" => report.fetch("run_id"), "direct_suite" => suite.fetch("name"),
      "aggregate_status" => report.fetch("status"), "aggregate_complete" => report.fetch("complete"),
      "aggregate_unresolved_suites" => report.fetch("suites").select do |entry|
        !%w[TESTED PROVED].include?(entry["status"]) || entry["skipped"].to_i.positive? || entry["failed"].to_i.positive?
      end.map { |entry| entry["name"].to_s }.sort,
      "status" => "CAPTURED_UNREVIEWED", "complete" => true, "approved" => false,
      "replay_command" => item.fetch("command"), "observed_command" => suite.fetch("command"),
      "exit_code" => suite.fetch("exit_code"),
      "test_counts" => %w[expected executed assertions failed skipped].to_h { |key| [key, suite.fetch(key)] },
      "test_execution_counts" => { "expected_runs" => suite.fetch("expected"), "observed_runs" => suite.fetch("executed"),
        "missing_runs" => suite.fetch("unexecuted_tests") },
      "plan_acceptance" => { "requirement_ids" => item.fetch("requirement_ids"),
        "acceptance_criteria" => item.fetch("acceptance_criteria"), "required_evidence" => item.fetch("required_evidence"),
        "assessment_status" => "NOT_ASSESSED" },
      "source_bindings" => bindings, "source_manifest_sha256" => suite.fetch("test_manifest_digest"),
      "checker_source_bindings" => checker_bindings,
      "checker_source_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(checker_bindings)),
      "execution_log_sha256" => suite.fetch("execution_log_digest"),
      "independent_review" => { "status" => "NOT_REVIEWED", "required_by_plan" => item.fetch("independent_check"),
        "reviewer" => nil, "approval" => "NOT_PROVIDED" },
      "plan_state_effect" => "NONE"
    }
  end

  def relative_path(path, root)
    File.expand_path(path).delete_prefix(root + File::SEPARATOR).tr("\\", "/")
  end

  def safe_label(path, root)
    absolute = File.expand_path(path)
    absolute.start_with?(root + File::SEPARATOR) ? relative_path(absolute, root) : File.basename(path.to_s)
  rescue ArgumentError
    "unavailable-report"
  end

  def write_atomic_lf(path, content)
    temporary = "#{path}.tmp-#{Process.pid}"
    File.binwrite(temporary, content.encode(Encoding::UTF_8).gsub(/\r\n?/, "\n"))
    File.rename(temporary, path)
  ensure
    File.delete(temporary) if temporary && File.file?(temporary)
  end

  class CaptureRejected < StandardError; end
  def reject!(reason)
    raise CaptureRejected, reason
  end
  private_class_method :relative_path, :safe_label, :write_atomic_lf, :reject!

  if $PROGRAM_NAME == __FILE__
    options = { reports: [], replays: {}, root: File.expand_path("..", __dir__), output_dir: "work/aggregate-evidence" }
    OptionParser.new do |parser|
      parser.on("--report PATH") { |path| options[:reports] << path }
      parser.on("--replay REPORT=PATH") do |pair|
        report, replay = pair.split("=", 2)
        raise OptionParser::InvalidArgument, "expected REPORT=PATH" unless report && replay
        options[:replays][report] = replay
      end
      parser.on("--root PATH") { |path| options[:root] = path }
      parser.on("--output-dir PATH") { |path| options[:output_dir] = path }
    end.parse!
    result = capture(report_paths: options.fetch(:reports), replay_paths: options.fetch(:replays),
      root: options.fetch(:root), output_dir: options.fetch(:output_dir))
    puts JSON.pretty_generate(result)
    exit(result.fetch("reports", []).any? { |report| report["status"] == "REJECTED" } ? 1 : 0)
  end
end
