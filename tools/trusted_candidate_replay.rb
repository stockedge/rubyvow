# frozen_string_literal: true

require "digest"
require "json"
require "pathname"
require_relative "../lib/rubyvow/core"
require_relative "../lib/rubyvow/evidence_checker"
require_relative "../lib/rubyvow/soundness/protected_receipt"
require_relative "../lib/rubyvow/soundness/protected_source_baseline"

# Candidate source is parsed as data. Core regenerates proof text in the
# trusted checkout; the receipt states exactly which replay stages completed.
module RubyVowTrustedCandidateReplay
  module_function

  MAX_SOURCE_BYTES = 2 * 1024 * 1024

  def replay(candidate_root:, trusted_root:, source_relative_path:, trusted_commit:, candidate_commit:,
             trusted_inventory:, trusted_inventory_digest:, candidate_inventory:, candidate_inventory_digest:,
             expected_source_digest:)
    root = File.realpath(candidate_root)
    protected_baseline = RubyVow::Soundness::ProtectedSourceBaseline.compare(
      trusted_root: trusted_root, candidate_root: root, trusted_commit: trusted_commit,
      candidate_commit: candidate_commit, trusted_inventory: trusted_inventory,
      trusted_inventory_digest: trusted_inventory_digest, candidate_inventory: candidate_inventory,
      candidate_inventory_digest: candidate_inventory_digest)
    unless protected_baseline.fetch("valid")
      return failed("PROTECTED_BASELINE_MISMATCH", "REJECTED", source_relative_path, nil,
        trusted_commit, candidate_commit, candidate_inventory_digest, nil, nil,
        protected_baseline.fetch("errors").join(","), protected_baseline)
    end
    requested_path = normalize_relative_source(source_relative_path)
    resolve_candidate_source(root, requested_path)
    source_rows = protected_baseline.fetch("candidate_target_sources")
    source_paths = source_rows.map { |item| item.fetch("path") }
    unless expected_source_digest && expected_source_digest == inventory_entry_digest(candidate_inventory, requested_path)
      return failed("CANDIDATE_INVENTORY_SOURCE_MISMATCH", "REJECTED", requested_path, nil,
        trusted_commit, candidate_commit, candidate_inventory_digest, nil, nil,
        "requested source does not match pinned candidate inventory", protected_baseline)
    end
    return failed("CANDIDATE_TARGET_SCOPE_EMPTY", "UNKNOWN", requested_path, nil,
      trusted_commit, candidate_commit, candidate_inventory_digest, nil, nil,
      "no target-bearing candidate sources were independently enumerated", protected_baseline) if source_rows.empty?
    unless source_paths.include?(requested_path)
      return failed("CANDIDATE_TARGET_SCOPE_MISSING", "UNKNOWN", requested_path, expected_source_digest,
        trusted_commit, candidate_commit, candidate_inventory_digest, nil, nil,
        "requested source contains no independently enumerated verified targets", protected_baseline)
    end
    reports = []
    source_rows.each do |source_row|
      relative = source_row.fetch("path")
      source_path = resolve_candidate_source(root, relative)
      before_digest = inventory_entry_digest(candidate_inventory, relative)
      actual_digest = Digest::SHA256.file(source_path).hexdigest
      unless before_digest && actual_digest == before_digest
        return failed("CANDIDATE_INVENTORY_SOURCE_MISMATCH", "REJECTED", relative, actual_digest,
          trusted_commit, candidate_commit, candidate_inventory_digest, nil, nil,
          "source does not match pinned candidate inventory", protected_baseline)
      end
      report = RubyVow::EvidenceChecker.stringify(RubyVow::Core.check(source_path,
        replay_candidate: true, candidate_root: root))
      required_targets = source_row.fetch("targets").map(&:to_s).sort
      report_targets = Array(report["target"]).map(&:to_s).sort
      complete = report["status"] == "SMT_VALID" &&
        report.dig("candidate_replay", "status") == "CANDIDATE_REPLAYED" &&
        report.dig("candidate_replay", "valid") == true && report_targets == required_targets
      unless complete
        detail = if report_targets != required_targets
                   "target inventory mismatch: expected #{required_targets.inspect}, got #{report_targets.inspect}"
                 else
                   report.dig("candidate_replay", "errors", 0).to_s.empty? ? report["status"].to_s : report.dig("candidate_replay", "errors", 0).to_s
                 end
        failed_receipt = failed("ALL_TARGET_REPLAY_INCOMPLETE", "UNKNOWN", relative, before_digest,
          trusted_commit, candidate_commit, candidate_inventory_digest, report, nil, detail, protected_baseline)
        failed_receipt["source_results"] = reports + [{ "path" => relative, "targets" => required_targets,
          "status" => report["status"], "candidate_replay" => report["candidate_replay"],
          "translation_replay" => report["translation_certificate_replay"] }]
        failed_receipt["required_sources"] = source_paths
        return failed_receipt
      end
      unless Digest::SHA256.file(source_path).hexdigest == before_digest
        return failed("SOURCE_CHANGED_DURING_REPLAY", "REJECTED", relative, before_digest,
          trusted_commit, candidate_commit, candidate_inventory_digest, report, nil, nil, protected_baseline)
      end
      reports << { "path" => relative, "digest" => before_digest, "targets" => required_targets,
        "report" => report, "status" => report["status"], "candidate_replay" => report["candidate_replay"],
        "translation_replay" => report["translation_certificate_replay"] }
    end
    aggregate = aggregate_reports(reports)
    manifest = generated_release_manifest(aggregate)
    source_manifest = reports.map { |item| { "path" => item.fetch("path"), "digest" => item.fetch("digest") } }
    receipt(aggregate, manifest, requested_path, expected_source_digest, trusted_commit,
      candidate_commit, candidate_inventory_digest, protected_baseline, source_manifest, reports)
  rescue Errno::ENOENT, ArgumentError => error
    failed("CANDIDATE_SOURCE_INVALID", "REJECTED", source_relative_path, nil, trusted_commit,
      candidate_commit, candidate_inventory_digest, nil, nil, error.class.name)
  rescue StandardError => error
    failed("TRUSTED_REPLAY_INTERNAL", "UNKNOWN", source_relative_path, nil, trusted_commit,
      candidate_commit, candidate_inventory_digest, nil, nil,
      error.is_a?(NameError) ? "NameError:#{error.name}" : error.class.name)
  end

  def resolve_candidate_source(root, relative)
    path = Pathname(relative.to_s)
    raise ArgumentError, "source path must be relative" if relative.to_s.empty? || path.absolute? ||
      path.each_filename.any? { |part| part == ".." }
    raise ArgumentError, "source must be a .rbv file" unless path.extname == ".rbv"
    absolute = File.expand_path(relative, root)
    raise ArgumentError, "source escapes candidate checkout" unless absolute.start_with?(root + File::SEPARATOR)
    cursor = root
    path.each_filename do |part|
      cursor = File.join(cursor, part)
      raise ArgumentError, "source path contains a symlink" if File.lstat(cursor).symlink?
    end
    real = File.realpath(absolute)
    raise ArgumentError, "source escapes candidate checkout" unless real.start_with?(root + File::SEPARATOR)
    stat = File.lstat(real)
    raise ArgumentError, "source is not a regular file" unless stat.file?
    raise ArgumentError, "source exceeds size limit" if stat.size > MAX_SOURCE_BYTES
    real
  end

  def normalize_relative_source(relative)
    path = Pathname(relative.to_s)
    raise ArgumentError, "source path must be relative" if relative.to_s.empty? || path.absolute? ||
      path.each_filename.any? { |part| part == ".." }
    raise ArgumentError, "source must be a .rbv file" unless path.extname == ".rbv"
    path.each_filename.to_a.join("/")
  end

  def inventory_entry_digest(inventory, relative)
    item = inventory.find { |entry| entry.fetch("path").to_s.tr("\\", "/") == relative }
    item && item.fetch("sha256")
  end

  def aggregate_reports(source_results)
    reports = source_results.map { |item| item.fetch("report") }
    translations = reports.map { |item| item["translation_certificate_replay"] }
    translation_complete = !translations.empty? && translations.all? { |item| item && item["status"] == "CANDIDATE_REPLAYED" }
    {
      "target" => reports.flat_map { |item| Array(item["target"]) }.uniq.sort,
      "input_manifest" => source_results.map { |item| { "path" => item.fetch("path"), "digest" => item.fetch("digest") } },
      "policy_digest" => Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(
        reports.map { |item| item["policy_digest"] })),
      "expected_keys" => reports.flat_map { |item| Array(item["expected_keys"]) }.sort,
      "checked_keys" => reports.flat_map { |item| Array(item["checked_keys"]) }.sort,
      "goal_digest" => Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(
        reports.map { |item| item["goal_digest"] })),
      "proof_ref" => reports.flat_map { |item| Array(item["proof_ref"]) },
      "obligations" => reports.flat_map { |item| Array(item["obligations"]) },
      "translation_checks" => reports.flat_map { |item| Array(item["translation_checks"]) },
      "translation_certificate_replay" => {
        "status" => (translation_complete ? "CANDIDATE_REPLAYED" : "CONDITIONAL"),
        "valid" => translation_complete,
        "source_results" => source_results.map do |item|
          { "path" => item.fetch("path"), "targets" => item.fetch("targets"),
            "status" => item.dig("translation_replay", "status") }
        end
      },
      "tcb" => reports.flat_map { |item| Array(item["tcb"]) }.uniq
    }
  end

  def generated_release_manifest(report)
    generated = Array(report["translation_checks"]).flat_map do |check|
      Array(check["obligations"]).filter_map do |obligation|
        digest = obligation.dig("evidence", "emitted_ruby_digest")
        next unless digest
        target = check.fetch("target")
        { "target" => target, "path" => "generated/#{Digest::SHA256.hexdigest(target)[0, 16]}.rb",
          "digest" => digest }
      end
    end
    { "schema" => 1, "artifact_kind" => "release_source", "synthetic_fixture" => false,
      "targets" => report.fetch("target"), "source_manifest" => report.fetch("input_manifest"),
      "expected_keys" => report.fetch("expected_keys"), "generated_artifacts" => generated,
      "allowed_axiom_types" => RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES }
  end

  def receipt(report, manifest, relative_path, source_digest, trusted_commit, candidate_commit, inventory_digest,
              protected_baseline = nil, input_manifest = nil, source_results = [])
    input_manifest ||= [{ "path" => relative_path.to_s.tr("\\", "/"), "digest" => source_digest }]
    proof_ref = report.fetch("proof_ref")
    translation_status = report.dig("translation_certificate_replay", "status") || "NOT_REPLAYED"
    protected_baseline_valid = protected_baseline.is_a?(Hash) && protected_baseline["valid"] == true &&
      protected_baseline["baseline_digest"].to_s.match?(/\A[0-9a-f]{64}\z/)
    full_replay = translation_status == "CANDIDATE_REPLAYED" && protected_baseline_valid
    replay_digest = Digest::SHA256.hexdigest(JSON.generate({
      "source_digest" => source_digest, "checker_digest" => RubyVow::Core.checker_digest,
      "proof_ref" => proof_ref, "translation_status" => translation_status,
      "generated_artifacts" => manifest.fetch("generated_artifacts"),
      "candidate_commit" => candidate_commit, "candidate_inventory_digest" => inventory_digest,
      "protected_baseline_digest" => protected_baseline && protected_baseline["baseline_digest"],
      "scope_policy_sha256" => protected_baseline && protected_baseline["scope_policy_sha256"]
    }))
    {
      "schema" => 3,
      "run_id" => Digest::SHA256.hexdigest([trusted_commit, candidate_commit, source_digest, replay_digest].join("\0"))[0, 24],
      "target" => report.fetch("target"), "policy_digest" => report.fetch("policy_digest"),
      "input_manifest" => input_manifest, "expected_keys" => report.fetch("expected_keys"),
      "checked_keys" => report.fetch("checked_keys"), "goal_digest" => report.fetch("goal_digest"),
      "environment_digest" => RubyVow::Core.environment_digest, "checker_digest" => RubyVow::Core.checker_digest,
      "proof_ref" => proof_ref, "replay_result" => (full_replay ? "CANDIDATE_REPLAYED" : "CANDIDATE_IR_REPLAYED"),
      "translation_replay_status" => translation_status,
      "tcb" => (Array(report["tcb"]) + ["trusted candidate replay helper", "RubyVow::Core"]).uniq,
      "reason_codes" => (full_replay ? [] : (protected_baseline_valid ? [] : ["PROTECTED_BASELINE_UNAVAILABLE"]) +
        (translation_status == "CANDIDATE_REPLAYED" ? [] : ["TRANSLATION_REPLAY_INCOMPLETE"])), "obligations" => Array(report["obligations"]).map { |item|
        { "id" => item.fetch("id"), "claim" => item.fetch("claim"), "status" => item.fetch("status"),
          "backend" => item.fetch("backend"), "assurance" => item.fetch("assurance"),
          "artifact_digest" => item.fetch("artifact_digest") }
      },
      "source_manifest_digest" => Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(input_manifest)),
      "protected_baseline" => protected_baseline,
      "protected_receipt_scope" => (protected_baseline_valid ? {
        "baseline_digest" => protected_baseline.fetch("baseline_digest"),
        "target_set" => "exact trusted pre-change targets",
        "method_signature_and_policy" => "must match trusted pre-change source",
        "contract_clauses" => "must match trusted pre-change source",
        "implementation" => "may change only while retaining trusted exits and call edges"
      } : nil),
      "trusted_checkout" => trusted_commit, "candidate_checkout" => candidate_commit,
      "candidate_inventory_digest" => inventory_digest, "candidate_replay_digest" => replay_digest,
      "generated_artifacts" => manifest.fetch("generated_artifacts"),
      "candidate_proof_replay" => true, "promotion_eligible" => false, "release_promotion" => false,
      "source_results" => source_results.map do |item|
        { "path" => item.fetch("path"), "digest" => item.fetch("digest"), "targets" => item.fetch("targets"),
          "status" => item.fetch("status"), "translation_replay_status" => item.dig("translation_replay", "status") }
      end,
      "required_sources" => source_results.map { |item| item.fetch("path") },
      "scope" => if full_replay
                   "all candidate target-bearing .rbv sources replayed against the exact trusted pre-change target, method policy, and contract scope; implementation-only changes retain baseline exits and call edges; local replay does not approve spec changes"
                 elsif protected_baseline_valid
                   "all candidate target-bearing .rbv sources enumerated; at least one proof or translation replay incomplete; protected pre-change scope checked; local replay does not approve spec changes"
                 else
                   "candidate-only replay has no valid protected pre-change baseline; no protected scope or release approval established"
                 end,
      "status" => (full_replay ? "CANDIDATE_REPLAYED" : "CONDITIONAL"), "complete" => full_replay
    }
  end

  def failed(reason, status, source_path, source_digest, trusted_commit, candidate_commit,
      inventory_digest, report = nil, replay = nil, detail = nil, protected_baseline = nil)
    {
      "schema" => 3,
      "run_id" => Digest::SHA256.hexdigest([trusted_commit, candidate_commit, source_path, source_digest, reason].join("\0"))[0, 24],
      "target" => Array(report && report["target"]), "policy_digest" => report && report["policy_digest"],
      "input_manifest" => source_digest ? [{ "path" => source_path.to_s.tr("\\", "/"), "digest" => source_digest }] : [],
      "expected_keys" => Array(report && report["expected_keys"]), "checked_keys" => Array(report && report["checked_keys"]),
      "goal_digest" => report && report["goal_digest"], "environment_digest" => RubyVow::Core.environment_digest,
      "checker_digest" => RubyVow::Core.checker_digest, "proof_ref" => Array(report && report["proof_ref"]),
      "replay_result" => status, "tcb" => ["trusted candidate replay helper", "RubyVow::Core", "Lean kernel"],
      "reason_codes" => [reason], "error_class" => detail, "candidate_replay_digest" => replay && replay[:replay_digest],
      "trusted_checkout" => trusted_commit, "candidate_checkout" => candidate_commit,
      "candidate_inventory_digest" => inventory_digest, "candidate_proof_replay" => false,
      "protected_baseline" => protected_baseline,
      "promotion_eligible" => false, "release_promotion" => false,
      "scope" => "candidate-only; no release approval", "status" => status, "complete" => false
    }
  end
end
