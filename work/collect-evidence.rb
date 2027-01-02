# frozen_string_literal: true

require "json"
require "digest"
require "optparse"
require "fileutils"
require "open3"
require "rbconfig"
require "base64"
require_relative "../tools/verify_v01_capture"

module RubyVowEvidenceAudit
  module_function

  def collect(root: File.expand_path("..", __dir__), external_artifacts: nil)
    root = File.expand_path(root)
    external_artifacts ||= File.expand_path("../../work/review-return/artifacts", root)
    plan = JSON.parse(File.read(File.join(root, "work", "plan.json")))
    file_index = test_file_index(root)
    digest_cache = {}
    artifacts = artifact_files(root, external_artifacts).map { |label, path| summarize_artifact(root, label, path, digest_cache) }
    direct = Hash.new { |hash, key| hash[key] = [] }
    artifacts.each do |artifact|
      artifact.fetch("suites").each do |suite|
        id = suite.fetch("name").upcase
        direct[id] << artifact.fetch("label") if /\A(?:T\d{2}|V\d{2})\z/.match?(id)
      end
    end
    items = plan.fetch("items").map do |item|
      id = item.fetch("id")
      test_files = file_index.fetch(id, [])
      evidence_check = verify_plan_evidence(root, item["evidence"])
      {
        "id" => id,
        "state" => item.fetch("state"),
        "has_evidence_record" => item["evidence"].is_a?(Hash),
        "evidence_check" => evidence_check,
        "candidate_test_files" => test_files,
        "direct_report_labels" => direct.fetch(id, []).uniq,
        "assessment" => item["state"] == "DONE" ? "requires independent plan-check validation" : "open"
      }
    end
    {
      "schema" => 1,
      "target" => plan.fetch("target"),
      "item_count" => items.length,
      "state_counts" => items.group_by { |item| item.fetch("state") }.transform_values(&:length),
      "done_count" => items.count { |item| item.fetch("state") == "DONE" },
      "items" => items,
      "reports" => artifacts
    }
  end

  def capture(item_id, root: File.expand_path("..", __dir__))
    root = File.expand_path(root)
    plan_path = File.join(root, "work", "plan.json")
    plan = JSON.parse(File.read(plan_path))
    item = plan.fetch("items").find { |entry| entry.fetch("id") == item_id }
    raise "unknown plan ID" unless item
    return capture_v00(root, plan_path, plan, item,
      candidate_path: File.join(root, "artifacts", "v00-baseline-candidate.json"),
      independent_path: File.expand_path("../../work/review-v00gate6/artifacts/baseline.json", root)) if item_id == "V00"
    return capture_v01(root, plan_path, plan, item) if item_id == "V01"
    match = /\Abin\/acceptance --suite (t\d{2}) --target full-spec\z/.match(item.fetch("command"))
    raise "item has no direct acceptance suite" unless item_id.match?(/\AT\d{2}\z/) && match && match[1].upcase == item_id

    command = ["bin/acceptance", "--suite", match[1], "--target", "full-spec"]
    stdout, _stderr, process = Open3.capture3(RbConfig.ruby, *command, chdir: root)
    exit_code = process.exitstatus || 128
    report = JSON.parse(stdout)
    suite = Array(report["suites"]).find { |entry| entry["name"] == match[1] }
    source_digest = suite && suite["test_manifest_digest"]
    valid = exit_code.zero? && report["complete"] == true && report["status"] == "TESTED" &&
            source_digest.is_a?(String) && /\A[0-9a-f]{64}\z/.match?(source_digest) && suite &&
            suite["status"] == "TESTED" && suite["expected"].is_a?(Integer) && suite["expected"].positive? &&
            suite["expected"] == suite["executed"] && suite["failed"] == 0 && suite["skipped"] == 0
    expected = suite && suite["expected"].is_a?(Integer) ? suite["expected"] : 0
    observed = suite && suite["executed"].is_a?(Integer) ? suite["executed"] : 0
    summary = {
      "schema" => 1, "kind" => "task_evidence_summary", "item_id" => item_id,
      "command" => command.join(" "), "exit_code" => exit_code,
      "status" => valid ? "TESTED" : (report["status"] || "INVALID"), "complete" => valid,
      "source_sha256" => source_digest,
      "acceptance_run_source_sha256" => report["source_digest"],
      "acceptance_report_sha256" => Digest::SHA256.hexdigest(stdout),
      "obligations" => { "expected" => expected, "observed" => observed },
      "test_counts" => suite && %w[expected executed assertions failed skipped].to_h { |key| [key, suite[key]] }
    }
    return sanitize(summary) unless valid

    relative = "work/evidence/#{item_id}.json"
    evidence_path = File.join(root, relative)
    FileUtils.mkdir_p(File.dirname(evidence_path))
    write_lf(evidence_path, JSON.pretty_generate(summary) + "\n")
    item["evidence"] = {
      "path" => relative, "sha256" => Digest::SHA256.file(evidence_path).hexdigest,
      "command" => command.join(" "), "exit_code" => exit_code,
      "expected_obligations" => expected, "observed_obligations" => observed
    }
    write_lf(plan_path, JSON.pretty_generate(plan) + "\n")
    sanitize(summary.merge("plan_state_preserved" => item.fetch("state"), "evidence_path" => relative,
      "evidence_sha256" => item.fetch("evidence").fetch("sha256")))
  rescue JSON::ParserError, KeyError, Errno::ENOENT
    { "status" => "ERROR", "complete" => false, "item_id" => item_id }
  end

  def capture_v00(root, plan_path, plan, item, candidate_path:, independent_path:)
    previous_state = item.fetch("state")
    previous_summary = if previous_state == "VERIFYING" && item.dig("evidence", "path") == "work/evidence/V00.json"
      JSON.parse(File.read(File.join(root, "work/evidence/V00.json")))
    end
    unless previous_state == "TODO" && item["evidence"].nil? || previous_summary.is_a?(Hash)
      raise "V00 evidence can only be captured from TODO or refreshed from its VERIFYING evidence"
    end

    candidate = JSON.parse(File.read(candidate_path))
    independent = JSON.parse(File.read(independent_path))

    candidate_bind = candidate.fetch("plan_binding")
    binding = previous_summary ? previous_summary.fetch("pre_transition_binding") : {
      "plan_sha256" => Digest::SHA256.file(plan_path).hexdigest,
      "ledger_sha256" => Digest::SHA256.file(File.join(root, "WORK_LEDGER.md")).hexdigest
    }
    candidate_plan_match = candidate_bind["plan_sha256"] == binding.fetch("plan_sha256") &&
      candidate_bind["ledger_sha256"] == binding.fetch("ledger_sha256") && candidate_bind["state"] == "TODO" &&
      candidate_bind["evidence_is_empty"] == true
    raise "V00 candidate report is not bound to the captured pre-transition plan and ledger" unless candidate_plan_match

    local_manifest = normalize_source_bindings(candidate.fetch("source_bindings"))
    independent_manifest = normalize_source_bindings(independent.fetch("source_bindings"))
    paths = (local_manifest.keys | independent_manifest.keys).sort
    manifests_have_same_paths = local_manifest.keys.sort == independent_manifest.keys.sort
    source_rows = paths.map do |relative|
      local = local_manifest[relative]
      replay = independent_manifest[relative]
      { "path" => relative, "candidate_raw_sha256" => local && local["raw"],
        "independent_raw_sha256" => replay && replay["raw"],
        "canonical_lf_sha256" => local && local["canonical"],
        "independent_canonical_lf_sha256" => replay && replay["canonical"],
        "raw_match" => local && replay && local["raw"] == replay["raw"],
        "canonical_match" => local && replay && local["canonical"] == replay["canonical"] }
    end
    raw_match_count = source_rows.count { |row| row.fetch("raw_match") == true }
    source_match_count = source_rows.count { |row| row.fetch("canonical_match") == true }
    raw_sources_match = manifests_have_same_paths && raw_match_count == paths.length && paths.length.positive?
    normalized_sources_match = manifests_have_same_paths && source_match_count == paths.length && paths.length.positive?
    candidate_tests = candidate.fetch("test_execution")
    independent_tests = independent.fetch("test_execution")
    candidate_counts = candidate_tests.fetch("test_counts")
    independent_counts = independent_tests.fetch("test_counts")
    candidate_tests_pass = candidate_tests.fetch("status") == 0 && candidate_counts.fetch("runs").positive? &&
      candidate_counts.fetch("failures").zero? && candidate_counts.fetch("errors").zero? && candidate_counts.fetch("skips").zero?
    independent_tests_pass = independent_tests.fetch("status") == 0 && independent_counts.fetch("runs").positive? &&
      independent_counts.fetch("failures").zero? && independent_counts.fetch("errors").zero? && independent_counts.fetch("skips").zero?
    independent_bind = independent.fetch("plan_binding")
    independent_plan_match = independent_bind["plan_sha256"] == binding.fetch("plan_sha256") &&
      independent_bind["ledger_sha256"] == binding.fetch("ledger_sha256") && independent_bind["state"] == "TODO" &&
      independent_bind["evidence_is_empty"] == true
    bootstrap = candidate.fetch("bootstrap_replay")
    bootstrap_pass = bootstrap.fetch("status") == "READY" && bootstrap.fetch("exit_code") == 0
    candidate_baseline = baseline_summary(candidate.fetch("unchanged_app_baseline"))
    independent_baseline = baseline_summary(independent.fetch("unchanged_app_baseline"))
    baseline_manifest_match = candidate_baseline.fetch("fixture_manifest_sha256") == independent_baseline.fetch("fixture_manifest_sha256")
    baseline_controls_match = candidate_baseline.fetch("controls") == independent_baseline.fetch("controls")
    baselines_verified = [candidate_baseline, independent_baseline].all? do |baseline|
      baseline.fetch("status") == "VERIFIED" && baseline.fetch("source_unchanged_after_run") == true &&
        baseline.fetch("fixture_file_count").is_a?(Integer) && baseline.fetch("fixture_file_count").positive?
    end
    expected = candidate_counts.fetch("runs")
    observed = candidate_counts.fetch("runs")
    reports_valid = [candidate, independent].all? do |report|
      report["status"] == "CAPTURED_UNREVIEWED" && report["complete"] == true && report["approved"] == false &&
        report["plan_state_effect"] == "NONE"
    end
    complete = reports_valid && raw_sources_match && normalized_sources_match && candidate_tests_pass && independent_tests_pass &&
      independent_plan_match && bootstrap_pass && baselines_verified && baseline_manifest_match && baseline_controls_match &&
      expected.positive? && expected == observed
    summary = {
      "schema" => 1, "kind" => "task_evidence_summary", "item_id" => "V00",
      "status" => complete ? "CAPTURED_UNREVIEWED" : "VERIFYING_WITH_GAPS", "complete" => complete,
      "approved" => false, "plan_state_effect" => "VERIFYING_ONLY",
      "candidate_report_sha256" => Digest::SHA256.file(candidate_path).hexdigest,
      "independent_report_sha256" => Digest::SHA256.file(independent_path).hexdigest,
      "pre_transition_binding" => { "plan_sha256" => binding.fetch("plan_sha256"), "ledger_sha256" => binding.fetch("ledger_sha256"),
        "candidate_match" => candidate_plan_match, "independent_report_match" => independent_plan_match,
        "report_status_valid" => reports_valid },
      "source_manifest" => { "entry_count" => paths.length, "raw_match_count" => raw_match_count,
        "canonical_match_count" => source_match_count, "all_raw_sources_match" => raw_sources_match,
        "all_canonical_sources_match" => normalized_sources_match, "entries" => source_rows },
      "candidate_tests" => { "status" => candidate_tests.fetch("status"), "counts" => candidate_counts,
        "replay_command" => "ruby -I lib test/v00_baseline_capture_test.rb" },
      "independent_tests" => { "status" => independent_tests.fetch("status"), "counts" => independent_counts,
        "replay_command" => "ruby -I lib test/v00_baseline_capture_test.rb" },
      "bootstrap_replay" => { "status" => bootstrap.fetch("status"), "exit_code" => bootstrap.fetch("exit_code"),
        "command" => "ruby bin/bootstrap --profile full --format json" },
      "unchanged_app_baseline" => { "candidate" => candidate_baseline, "independent" => independent_baseline,
        "fixture_manifest_match" => baseline_manifest_match, "controls_match" => baseline_controls_match },
      "independent_binding" => independent_plan_match ? "MATCHED_PRE_TRANSITION" : "REPORT_METADATA_MISMATCH",
      "obligations" => { "expected" => expected, "observed" => observed },
      "command" => "ruby -I lib test/v00_baseline_capture_test.rb", "exit_code" => candidate_tests.fetch("status")
    }

    relative = "work/evidence/V00.json"
    evidence_path = File.join(root, relative)
    FileUtils.mkdir_p(File.dirname(evidence_path))
    write_lf(evidence_path, JSON.pretty_generate(summary) + "\n")
    previous_state = item.fetch("state")
    item["state"] = "VERIFYING" if item["state"] == "TODO"
    item["evidence"] = { "path" => relative, "sha256" => Digest::SHA256.file(evidence_path).hexdigest,
      "command" => summary.fetch("command"), "exit_code" => summary.fetch("exit_code"),
      "expected_obligations" => expected, "observed_obligations" => observed }
    write_lf(plan_path, JSON.pretty_generate(plan) + "\n")
    update_ledger_states(root, plan.fetch("items"))
    sanitize(summary.merge("previous_plan_state" => previous_state, "plan_state" => item.fetch("state"),
      "evidence_path" => relative, "evidence_sha256" => item.fetch("evidence").fetch("sha256")))
  end
  private_class_method :capture_v00

  def baseline_summary(baseline)
    { "status" => baseline.fetch("status"), "fixture_file_count" => baseline.fetch("fixture_file_count"),
      "fixture_manifest_sha256" => baseline.fetch("fixture_manifest_sha256"),
      "source_unchanged_after_run" => baseline.fetch("source_unchanged_after_run"),
      "controls" => baseline.fetch("controls") }
  end
  private_class_method :baseline_summary

  def normalize_source_bindings(bindings)
    Array(bindings).each_with_object({}) do |entry, normalized|
      path = entry.fetch("source_path")
      raise "unsafe source binding path" unless path.is_a?(String) && !path.start_with?("/", "\\") && !path.split(/[\\\/]/).include?("..")
      raise "duplicate source binding path" if normalized.key?(path)
      raw = entry.fetch("sha256")
      canonical = entry.fetch("canonical_lf_sha256")
      raise "invalid source binding digest" unless [raw, canonical].all? { |digest| digest.is_a?(String) && /\A[0-9a-f]{64}\z/.match?(digest) }
      normalized[path] = { "raw" => raw, "canonical" => canonical }
    end
  end
  private_class_method :normalize_source_bindings

  def capture_v01(root, plan_path, plan, item)
    commands = {
      "gem_build_and_install" => [RbConfig.ruby, "bin/acceptance", "--suite", "package", "--target", "full-spec"],
      "input_unchanged" => [RbConfig.ruby, "bin/acceptance", "--suite", "t01", "--target", "full-spec"],
      "rails_startup" => [RbConfig.ruby, "bin/acceptance", "--suite", "t12", "--target", "full-spec"],
      "collision_refusal" => [RbConfig.ruby, "-I", "lib", "test/v01_acceptance_test.rb"]
    }
    components = commands.map do |criterion, argv|
      env = criterion == "rails_startup" ? { "RUBYVOW_RUBY" => RbConfig.ruby } : {}
      stdout, stderr, process = Open3.capture3(env, *argv, chdir: root)
      exit_code = process.exitstatus || 128
      if criterion == "collision_refusal"
        count = stdout.to_s.scan(/^\s*(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\s*$/).last
        expected = count ? count[0].to_i : 0
        executed = count ? [count[0].to_i - count[4].to_i, 0].max : 0
        failed = count ? count[2].to_i + count[3].to_i : 1
        skipped = count ? count[4].to_i : 0
        source_entries = %w[test/v01_acceptance_test.rb lib/rubyvow/cli.rb lib/rubyvow/dependency_closure.rb].map do |relative|
          path = File.join(root, relative)
          { "source_path" => relative, "digest" => File.file?(path) ? Digest::SHA256.file(path).hexdigest : nil }
        end
        source_digest = Digest::SHA256.hexdigest(JSON.generate(source_entries))
        status = exit_code.zero? && expected.positive? && executed == expected && failed.zero? && skipped.zero? ? "TESTED" : "REFUTED"
        { "criterion" => criterion, "status" => status, "exit_code" => exit_code,
          "expected" => expected, "executed" => executed,
          "assertions" => count ? count[1].to_i : 0, "failed" => failed, "skipped" => skipped,
          "source_sha256" => source_digest,
          "report_sha256" => Digest::SHA256.hexdigest(stdout.to_s + stderr.to_s),
          "report_bytes_base64" => Base64.strict_encode64(stdout.to_s + stderr.to_s),
          "stdout_bytes_base64" => Base64.strict_encode64(stdout.to_s),
          "stderr_bytes_base64" => Base64.strict_encode64(stderr.to_s) }
      else
        report = JSON.parse(stdout)
        suite = Array(report["suites"]).find { |entry| entry["name"] == argv[3] }
        # The package suite has the same name as argv[3]; T12 suite selection uses its
        # requested ID. This remains report driven and never treats process success alone as evidence.
        suite ||= Array(report["suites"]).first
        expected = suite && suite["expected"].is_a?(Integer) ? suite["expected"] : 0
        executed = suite && suite["executed"].is_a?(Integer) ? suite["executed"] : 0
        failures = suite && suite["failed"].is_a?(Integer) ? suite["failed"] : 1
        skipped = suite && suite["skipped"].is_a?(Integer) ? suite["skipped"] : 1
        source_digest = suite && suite["test_manifest_digest"]
        valid_digest = source_digest.is_a?(String) && /\A[0-9a-f]{64}\z/.match?(source_digest)
        status = exit_code.zero? && valid_digest && suite && suite["status"] == "TESTED" &&
          expected.positive? && expected == executed && failures.zero? && skipped.zero? ? "TESTED" : (suite && suite["status"] || "ERROR")
        { "criterion" => criterion, "status" => status, "exit_code" => exit_code,
          "expected" => expected, "executed" => executed,
          "assertions" => suite && suite["assertions"] || 0, "failed" => failures, "skipped" => skipped,
          "source_sha256" => source_digest,
          "report_sha256" => Digest::SHA256.hexdigest(stdout.to_s + stderr.to_s),
          "report_bytes_base64" => Base64.strict_encode64(stdout.to_s + stderr.to_s),
          "stdout_bytes_base64" => Base64.strict_encode64(stdout.to_s),
          "stderr_bytes_base64" => Base64.strict_encode64(stderr.to_s) }
      end
    rescue JSON::ParserError, Errno::ENOENT
      { "criterion" => criterion, "status" => "ERROR", "exit_code" => 2,
        "expected" => 1, "executed" => 0, "assertions" => 0, "failed" => 1, "skipped" => 0,
        "source_sha256" => nil, "report_sha256" => Digest::SHA256.hexdigest(stdout.to_s + stderr.to_s),
        "report_bytes_base64" => Base64.strict_encode64(stdout.to_s + stderr.to_s),
        "stdout_bytes_base64" => Base64.strict_encode64(stdout.to_s),
        "stderr_bytes_base64" => Base64.strict_encode64(stderr.to_s) }
    end
    observed = components.count { |component| component.fetch("status") == "TESTED" }
    independent_check = { "status" => "PENDING" }
    source_digests = components.map { |component| component["source_sha256"] }.compact
    summary = {
      "schema" => 1, "kind" => "task_evidence_summary", "item_id" => "V01",
      "command" => "ruby work/collect-evidence.rb --capture V01",
      "status" => "INCOMPLETE", "complete" => false,
      "source_sha256" => Digest::SHA256.hexdigest(JSON.generate(source_digests)),
      "components" => components,
      "obligations" => { "expected" => commands.length, "observed" => observed },
      "test_counts" => %w[expected executed assertions failed skipped].to_h do |key|
        [key, components.sum { |component| component.fetch(key) }]
      end,
      "independent_check" => independent_check
    }
    independent_check = RubyVowV01CaptureChecker.verify(summary, root: root)
    complete = observed == commands.length && independent_check.fetch("status") == "PASSED"
    summary["independent_check"] = independent_check
    summary["status"] = complete ? "CAPTURED_UNREVIEWED" : "INCOMPLETE"
    summary["complete"] = complete
    summary["exit_code"] = complete ? 0 : 1
    summary["authoritative"] = false
    summary["capture_output_scope"] = "informational redacted capture; raw report bytes are omitted"
    sanitize(summary.merge("plan_state_preserved" => item.fetch("state"), "evidence_written" => false,
      "ledger_written" => false, "old_evidence_preserved" => true))
  end
  private_class_method :capture_v01

  def update_ledger_states(root, items)
    path = File.join(root, "WORK_LEDGER.md")
    return unless File.file?(path)
    begin_marker = "<!-- RUBYVOW_PLAN_STATES_BEGIN -->"
    end_marker = "<!-- RUBYVOW_PLAN_STATES_END -->"
    states = items.reject { |entry| entry.fetch("state") == "TODO" }.sort_by { |entry| entry.fetch("id") }
    lines = [begin_marker, "Plan target: full-spec", "", "| ID | State |", "|---|---|"]
    lines.concat(states.map { |entry| "| #{entry.fetch('id')} | #{entry.fetch('state')} |" })
    lines << end_marker
    ledger = File.binread(path)
    replacement = lines.join("\n")
    ledger.sub!(/#{Regexp.escape(begin_marker)}.*?#{Regexp.escape(end_marker)}/m, replacement)
    File.binwrite(path, ledger) if ledger
  end
  private_class_method :update_ledger_states

  def sanitize(value)
    RubyVowV01CaptureChecker.public_summary(value)
  end
  private_class_method :sanitize

  def write_lf(path, contents)
    File.binwrite(path, contents.encode(Encoding::UTF_8).gsub(/\r\n?/, "\n"))
  end
  private_class_method :write_lf

  def artifact_files(root, external)
    files = []
    [["repo", File.join(root, "artifacts")], ["review-return", external]].each do |label, dir|
      next unless Dir.exist?(dir)
      Dir.glob(File.join(dir, "*.json")).sort.each do |path|
        files << ["#{label}/#{File.basename(path)}", path]
      end
    end
    files
  end
  private_class_method :artifact_files

  def summarize_artifact(root, label, path, digest_cache)
    data = JSON.parse(File.read(path))
    manifest = Array(data["repository_manifest"])
    checks = manifest.map do |entry|
      relative = entry["source_path"]
      next false unless relative.is_a?(String) && !relative.start_with?("/", "\\") && !relative.split(/[\\\/]/).include?("..")
      source = File.expand_path(relative, root)
      next false unless source.start_with?(root + File::SEPARATOR) && File.file?(source)
      actual = digest_cache[source] ||= Digest::SHA256.file(source).hexdigest
      actual == entry["digest"]
    end
    suites = Array(data["suites"]).map do |suite|
      {
        "name" => suite["name"], "status" => suite["status"], "expected" => suite["expected"],
        "executed" => suite["executed"], "assertions" => suite["assertions"],
        "failed" => suite["failed"], "skipped" => suite["skipped"],
        "complete" => suite["status"] == "TESTED" && suite["expected"].is_a?(Integer) && suite["expected"] == suite["executed"] && suite["failed"] == 0 && suite["skipped"] == 0
      }
    end
    {
      "label" => label,
      "status" => data["status"] || data["overall_status"],
      "complete" => data["complete"] == true,
      "source_digest_captured" => data["source_digest"].is_a?(String) && /\A[0-9a-f]{64}\z/.match?(data["source_digest"]),
      "manifest_entries" => manifest.length,
      "manifest_matches" => checks.count(true),
      "manifest_mismatches" => checks.count(false),
      "suite_count" => suites.length,
      "suites" => suites
    }
  rescue JSON::ParserError, Errno::ENOENT, TypeError
    { "label" => label, "status" => "UNREADABLE", "complete" => false, "suite_count" => 0, "suites" => [] }
  end
  private_class_method :summarize_artifact

  def test_file_index(root)
    return {} unless Dir.exist?(File.join(root, "test"))
    index = Hash.new { |hash, key| hash[key] = [] }
    Dir.glob(File.join(root, "test", "**", "*" )).each do |path|
      next unless File.file?(path)
      name = File.basename(path).downcase
      (1..54).each do |number|
        id = format("T%02d", number).downcase
        index[id.upcase] << path.delete_prefix(root + File::SEPARATOR).tr("\\", "/") if name.match?(/(?:\A|_)#{Regexp.escape(id)}(?:_|\.)/)
      end
      (0..42).each do |number|
        id = format("V%02d", number).downcase
        index[id.upcase] << path.delete_prefix(root + File::SEPARATOR).tr("\\", "/") if name.match?(/(?:\A|_)#{Regexp.escape(id)}(?:_|\.)/)
      end
    end
    index
  end
  private_class_method :test_file_index

  def verify_plan_evidence(root, evidence)
    return { "status" => "MISSING" } unless evidence.is_a?(Hash)
    relative = evidence["path"]
    safe = relative.is_a?(String) && !relative.start_with?("/", "\\") && !relative.split(/[\\\/]/).include?("..")
    return { "status" => "INVALID_PATH" } unless safe
    path = File.expand_path(relative, root)
    return { "status" => "MISSING_FILE" } unless path.start_with?(root + File::SEPARATOR) && File.file?(path)
    digest_ok = evidence["sha256"].is_a?(String) && Digest::SHA256.file(path).hexdigest == evidence["sha256"]
    counts_ok = evidence["expected_obligations"].is_a?(Integer) && evidence["expected_obligations"].positive? &&
                evidence["expected_obligations"] == evidence["observed_obligations"]
    command_ok = evidence["command"].is_a?(String) && !evidence["command"].empty? && evidence["exit_code"] == 0
    { "status" => digest_ok && counts_ok && command_ok ? "VALID" : "INVALID",
      "digest_matches" => digest_ok, "counts_match" => counts_ok, "command_succeeded" => command_ok }
  end
  private_class_method :verify_plan_evidence

  def run(argv)
    root = File.expand_path("..", __dir__)
    format = "json"
    capture_id = nil
    OptionParser.new do |opts|
      opts.on("--root PATH") { |value| root = File.expand_path(value) }
      opts.on("--format FORMAT", %w[json]) { |value| format = value }
      opts.on("--capture ID") { |value| capture_id = value }
    end.parse!(argv)
    result = capture_id ? capture(capture_id, root: root) : collect(root: root)
    puts(JSON.pretty_generate(result))
    result["complete"] ? 0 : 1
  rescue StandardError => error
    warn("evidence audit failed: #{error.class}")
    2
  end
end

exit RubyVowEvidenceAudit.run(ARGV) if $PROGRAM_NAME == __FILE__
