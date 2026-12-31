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
    source_path = resolve_candidate_source(root, source_relative_path)
    before_digest = Digest::SHA256.file(source_path).hexdigest
    unless expected_source_digest && before_digest == expected_source_digest
      return failed("CANDIDATE_INVENTORY_SOURCE_MISMATCH", "REJECTED", source_relative_path, before_digest,
        trusted_commit, candidate_commit, candidate_inventory_digest, nil, nil, nil, protected_baseline)
    end
    report = RubyVow::EvidenceChecker.stringify(RubyVow::Core.check(source_path,
      replay_candidate: true, candidate_root: root))
    unless report["status"] == "SMT_VALID" && report.dig("candidate_replay", "status") == "CANDIDATE_REPLAYED" &&
        report.dig("candidate_replay", "valid") == true
      return failed("TRUSTED_REGENERATION_NOT_PROVED", "UNKNOWN", source_relative_path, before_digest,
        trusted_commit, candidate_commit, candidate_inventory_digest, report, nil,
        report.dig("candidate_replay", "errors", 0).to_s.empty? ? report["status"].to_s : report.dig("candidate_replay", "errors", 0).to_s,
        protected_baseline)
    end
    manifest = generated_release_manifest(report)
    return failed("SOURCE_CHANGED_DURING_REPLAY", "REJECTED", source_relative_path, before_digest,
      trusted_commit, candidate_commit, candidate_inventory_digest, report, nil, nil, protected_baseline) unless Digest::SHA256.file(source_path).hexdigest == before_digest

    receipt(report, manifest, source_relative_path, before_digest, trusted_commit,
      candidate_commit, candidate_inventory_digest, protected_baseline)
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
              protected_baseline = nil)
    input_manifest = [{ "path" => relative_path.to_s.tr("\\", "/"), "digest" => source_digest }]
    proof_ref = report.fetch("proof_ref")
    translation_status = report.dig("translation_certificate_replay", "status") || "NOT_REPLAYED"
    full_replay = translation_status == "CANDIDATE_REPLAYED"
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
      "reason_codes" => (full_replay ? [] : ["TRANSLATION_REPLAY_INCOMPLETE"]), "obligations" => Array(report["obligations"]).map { |item|
        { "id" => item.fetch("id"), "claim" => item.fetch("claim"), "status" => item.fetch("status"),
          "backend" => item.fetch("backend"), "assurance" => item.fetch("assurance"),
          "artifact_digest" => item.fetch("artifact_digest") }
      },
      "source_manifest_digest" => Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(input_manifest)),
      "protected_baseline" => protected_baseline,
      "trusted_checkout" => trusted_commit, "candidate_checkout" => candidate_commit,
      "candidate_inventory_digest" => inventory_digest, "candidate_replay_digest" => replay_digest,
      "generated_artifacts" => manifest.fetch("generated_artifacts"),
      "candidate_proof_replay" => true, "promotion_eligible" => false, "release_promotion" => false,
      "scope" => (full_replay ? "one candidate .rbv source; trusted pre-change target, contract, call-edge, and exit inventory preserved; full candidate target proof coverage and external approval not established" : "one candidate .rbv source; trusted IR proof replay completed; translation certificate replay incomplete; pre-change scope preserved; full candidate target proof coverage and external approval not established"),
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
