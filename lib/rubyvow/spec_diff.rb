# frozen_string_literal: true

require "json"
require "digest"
require_relative "evidence_checker"

module RubyVow
  module SpecDiff
    module_function

    def compare(old_path, new_path, approval_path:)
      old = EvidenceChecker.expected_from_source(old_path)
      fresh = EvidenceChecker.expected_from_source(new_path)
      old_contracts = old[:contracts]
      new_contracts = fresh[:contracts]
      return { schema: 3, status: "UNSUPPORTED", complete: false, reason_codes: ["NO_COMPARABLE_CONTRACTS"] } if old_contracts.empty? || new_contracts.empty?
      old_by_id = old_contracts.to_h { |o| ["#{o['target']}:#{o['kind']}:#{o['ordinal']}", o["claim"]] }
      new_by_id = new_contracts.to_h { |o| ["#{o['target']}:#{o['kind']}:#{o['ordinal']}", o["claim"]] }
      ids = (old_by_id.keys | new_by_id.keys).sort
      changes = ids.filter_map do |id|
        next if old_by_id[id] == new_by_id[id]
        { "id" => id, "old_claim" => old_by_id[id], "new_claim" => new_by_id[id] }
      end
      return base_result("UNCHANGED", old, fresh, changes, nil) if changes.empty?

      payload = { "old_digest" => old[:digest], "new_digest" => fresh[:digest], "changes" => changes }
      change_digest = Digest::SHA256.hexdigest(JSON.generate(payload))
      before_lock = File.file?(approval_path) ? Digest::SHA256.file(approval_path).hexdigest : nil
      lock = File.file?(approval_path) ? JSON.parse(File.read(approval_path)) : { "schema" => 1, "approvals" => [] }
      unless lock.is_a?(Hash) && lock["schema"] == 1 && lock["approvals"].is_a?(Array)
        return { schema: 3, status: "ERROR", complete: false, errors: [{ code: "APPROVAL_LOCK_INVALID" }] }
      end
      after_lock = File.file?(approval_path) ? Digest::SHA256.file(approval_path).hexdigest : nil
      return { schema: 3, status: "ERROR", complete: false, errors: [{ code: "APPROVAL_LOCK_CHANGED_DURING_CHECK" }] } unless before_lock == after_lock

      claimed_approval = lock["approvals"].any? do |entry|
        entry.is_a?(Hash) && entry["change_digest"] == change_digest &&
          entry["old_digest"] == old[:digest] && entry["new_digest"] == fresh[:digest] &&
          entry["reviewed_by"].is_a?(String) && !entry["reviewed_by"].strip.empty? &&
          !%w[rubyvow ai agent].include?(entry["reviewed_by"].strip.downcase)
      end
      result = base_result("UNAPPROVED_CHANGE", old, fresh, changes, change_digest)
      result[:approval_lock_digest] = after_lock
      result[:reason_codes] = claimed_approval ? %w[APPROVAL_REQUIRED APPROVAL_SOURCE_UNTRUSTED] : ["APPROVAL_REQUIRED"]
      result
    rescue JSON::ParserError => e
      { schema: 3, status: "ERROR", complete: false, errors: [{ code: "APPROVAL_LOCK_JSON", message: e.message }] }
    rescue StandardError => e
      { schema: 3, status: "ERROR", complete: false, errors: [{ code: "SPEC_DIFF_ERROR", message: "#{e.class}: #{e.message}" }] }
    end

    def base_result(status, old, fresh, changes, change_digest)
      { schema: 3, status: status, complete: status == "UNCHANGED" || status == "APPROVED_CHANGE",
        old_digest: old[:digest], new_digest: fresh[:digest], changes: changes,
        change_digest: change_digest, reason_codes: status == "UNAPPROVED_CHANGE" ? ["APPROVAL_REQUIRED"] : [] }
    end
  end
end
