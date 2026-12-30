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

  def capture(report_paths:, root: File.expand_path("..", __dir__), output_dir: "work/aggregate-evidence")
    root = File.expand_path(root)
    raise ArgumentError, "at least one aggregate report is required" if report_paths.empty?
    output_root = File.expand_path(output_dir, root)
    raise ArgumentError, "output directory must be inside repository" unless output_root.start_with?(root + File::SEPARATOR)
    raise ArgumentError, "output directory must be empty or new" if Dir.exist?(output_root) && !Dir.empty?(output_root)
    plan = JSON.parse(File.read(File.join(root, "work", "plan.json"), encoding: "UTF-8"))
    plan_items = plan.fetch("items").to_h { |item| [item.fetch("id"), item] }
    results = report_paths.map do |path|
      capture_report(path, root: root, output_dir: output_dir, plan_items: plan_items)
    end
    ids = results.select { |row| row["status"] == "CAPTURED_UNREVIEWED" }.flat_map { |row| row.fetch("items").map { |item| item.fetch("item_id") } }
    duplicate_ids = ids.tally.select { |_id, count| count > 1 }.keys
    unless duplicate_ids.empty?
      results.each do |row|
        next unless row["status"] == "CAPTURED_UNREVIEWED"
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
      end
    end
    direct_plan_ids = plan.fetch("items").select { |item| item["kind"] == "test" && item["id"].match?(/\AT\d{2}\z/) }
      .map { |item| item.fetch("id") }.sort
    captured_ids = results.select { |row| row["status"] == "CAPTURED_UNREVIEWED" }
      .flat_map { |row| row.fetch("items").map { |item| item.fetch("item_id") } }.uniq.sort
    { "schema" => 1, "kind" => "aggregate_evidence_capture", "plan_updated" => false,
      "independent_review_claimed" => false, "items_captured" => results.sum { |r| r.fetch("items", []).length },
      "plan_item_count" => plan.fetch("items").length, "direct_T_item_count" => direct_plan_ids.length,
      "captured_direct_T_ids" => captured_ids,
      "unmatched_direct_T_ids" => direct_plan_ids - captured_ids,
      "coverage_status" => direct_plan_ids == captured_ids ? "COMPLETE_CAPTURE_ONLY" : "INCOMPLETE_CAPTURE",
      "reports" => results }
  rescue JSON::ParserError, KeyError, Errno::ENOENT, ArgumentError => e
    { "schema" => 1, "kind" => "aggregate_evidence_capture", "plan_updated" => false,
      "status" => "REJECTED", "reason" => e.message }
  end

  def capture_report(path, root:, output_dir:, plan_items:)
    output_root = File.expand_path(output_dir, root)
    reject!("output_dir_must_be_inside_repository") unless output_root.start_with?(root + File::SEPARATOR)
    report_bytes = File.binread(path)
    report = JSON.parse(report_bytes.force_encoding(Encoding::UTF_8))
    current_plan_digest = Digest::SHA256.file(File.join(root, "work", "plan.json")).hexdigest
    reject!("schema_or_target_mismatch") unless report["schema"] == 3 && report["target"] == "full-spec"
    reject!("aggregate_incomplete_or_failed") unless report["complete"] == true && report["status"] == "TESTED"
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
    direct.each do |suite|
      item = plan_items[suite.fetch("name").upcase]
      reject!("direct_suite_not_in_current_plan") unless item && item["kind"] == "test"
      validate_suite!(suite, report, root)
    end
    candidates = direct.map do |suite|
      item_id = suite.fetch("name").upcase
      item = plan_items[item_id]
      evidence = evidence_record(item, suite, report, report_bytes, root)
      path_out = File.join(output_root, "#{item_id}.json")
      relative = relative_path(path_out, root)
      FileUtils.mkdir_p(File.dirname(path_out))
      write_atomic_lf(path_out, JSON.pretty_generate(evidence) + "\n")
      { "item_id" => item_id, "status" => "CAPTURED_UNREVIEWED", "evidence_path" => relative,
        "evidence_sha256" => Digest::SHA256.file(path_out).hexdigest,
        "independent_review_status" => "NOT_REVIEWED", "approved" => false }
    end
    reject!("no_direct_T_suite") if candidates.empty?
    { "source_label" => safe_label(path, root), "report_sha256" => Digest::SHA256.hexdigest(report_bytes),
      "run_id" => report.fetch("run_id"), "status" => "CAPTURED_UNREVIEWED", "items" => candidates }
  rescue CaptureRejected => e
    { "source_label" => safe_label(path, root), "status" => "REJECTED", "reason" => e.message,
      "items" => [] }
  rescue JSON::ParserError, KeyError, Errno::ENOENT, TypeError => e
    { "source_label" => safe_label(path, root), "status" => "REJECTED",
      "reason" => "malformed_report_#{e.class.name.split('::').last}", "items" => [] }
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

  def evidence_record(item, suite, report, report_bytes, root)
    paths = parse_direct_test_command(suite.fetch("name"), suite.fetch("command"))
    bindings = source_manifest_for_suite(suite.fetch("name"), paths, root)
    {
      "schema" => 1, "kind" => "aggregate_direct_suite_evidence_candidate", "item_id" => item.fetch("id"),
      "plan_digest" => report.fetch("plan_digest"), "aggregate_report_sha256" => Digest::SHA256.hexdigest(report_bytes),
      "aggregate_run_id" => report.fetch("run_id"), "direct_suite" => suite.fetch("name"),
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
    options = { reports: [], root: File.expand_path("..", __dir__), output_dir: "work/aggregate-evidence" }
    OptionParser.new do |parser|
      parser.on("--report PATH") { |path| options[:reports] << path }
      parser.on("--root PATH") { |path| options[:root] = path }
      parser.on("--output-dir PATH") { |path| options[:output_dir] = path }
    end.parse!
    result = capture(report_paths: options.fetch(:reports), root: options.fetch(:root), output_dir: options.fetch(:output_dir))
    puts JSON.pretty_generate(result)
    exit(result.fetch("reports", []).any? { |report| report["status"] == "REJECTED" } ? 1 : 0)
  end
end
