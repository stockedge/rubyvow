# frozen_string_literal: true

require "digest"
require "json"
require_relative "../dependency_closure"

module RubyVow
  module Verification
    # Recovery planning is deliberately separate from release approval. It
    # computes the evidence that must be invalidated and requires old witness
    # and replacement replay before callers may restore any item.
    module Recovery
      module_function

      def invalidation_set(obligations:, roots:, checker_digest:, impact_known:)
        return rejected("RECOVERY_INPUT_INVALID") unless obligations.is_a?(Array) &&
          obligations.all? { |item| item.is_a?(Hash) && item["id"].is_a?(String) } &&
          [true, false].include?(impact_known)
        ids = obligations.map { |item| item["id"] }
        return rejected("RECOVERY_DUPLICATE_ID") unless ids.uniq.length == ids.length
        return rejected("RECOVERY_DEPENDENCY_EDGE_INVALID") unless obligations.all? do |item|
          edges = item.fetch("dependency_ids", [])
          edges.is_a?(Array) && edges.all? { |id| id.is_a?(String) } && edges.uniq.length == edges.length &&
            edges.all? { |id| ids.include?(id) }
        end
        return rejected("RECOVERY_CHECKER_DIGEST_INVALID") unless checker_digest.is_a?(String) &&
          checker_digest.match?(/\A[0-9a-f]{64}\z/)

        graph_input = obligations.map do |item|
          { "id" => item["id"], "dependency_ids" => item.fetch("dependency_ids", []) }
        end
        graph = RubyVow::DependencyClosure.dependency_graph(graph_input)
        return rejected("RECOVERY_DEPENDENCY_GRAPH_INVALID") unless graph[:status] == "VALID"
        return rejected("RECOVERY_ROOT_INVALID") unless roots.is_a?(Array) &&
          roots.all? { |id| obligations.any? { |item| item["id"] == id } }

        selected_roots = if impact_known
                           roots.uniq
                         else
                           missing_identity = obligations.any? do |item|
                             !item["checker_digest"].is_a?(String) || !item["checker_digest"].match?(/\A[0-9a-f]{64}\z/)
                           end
                           if missing_identity
                             obligations.map { |item| item["id"] }
                           else
                             obligations.select { |item| item["checker_digest"] == checker_digest }.map { |item| item["id"] }
                           end
                         end
        return rejected("RECOVERY_IMPACT_ROOTS_EMPTY") if impact_known && selected_roots.empty?
        return rejected("RECOVERY_CHECKER_SCOPE_EMPTY") if selected_roots.empty?
        affected = RubyVow::DependencyClosure.reverse_dependency_closure(graph_input, selected_roots)
        { status: "INVALIDATION_PLANNED", valid: true,
          impact: impact_known ? "KNOWN" : "CHECKER_WIDE",
          checker_digest: checker_digest, stale_ids: affected,
          scope: "SUPPLIED_OBLIGATION_INVENTORY", followup_required: !impact_known,
          plan_digest: plan_digest(checker_digest, impact_known, affected) }
      rescue StandardError
        rejected("RECOVERY_PLAN_INTERNAL")
      end

      # Replay callbacks receive one item at a time. Restoration is all-or-none:
      # old witnesses are replayed first, then every affected replacement. A
      # missing, unknown, or failed replay leaves every item stale.
      def replay_before_restore(items:, plan:, old_witnesses:, replay_old:, replay_new:)
        plan_value = ->(key) { plan.is_a?(Hash) ? (plan[key] || plan[key.to_sym]) : nil }
        stale_ids = plan_value.call("stale_ids")
        return rejected("RECOVERY_INPUT_INVALID") unless items.is_a?(Array) && stale_ids.is_a?(Array) &&
          items.all? { |item| item.is_a?(Hash) && item["id"].is_a?(String) } &&
          items.map { |item| item["id"] }.uniq.length == items.length &&
          plan_value.call("status") == "INVALIDATION_PLANNED" && plan_value.call("valid") == true &&
          plan_value.call("plan_digest") == plan_digest(plan_value.call("checker_digest"),
            plan_value.call("impact") == "KNOWN", stale_ids) &&
          stale_ids.all? { |id| id.is_a?(String) } && old_witnesses.is_a?(Array) &&
          replay_old.respond_to?(:call) && replay_new.respond_to?(:call)
        selected = items.select { |item| stale_ids.include?(item["id"]) }
        return rejected("RECOVERY_STALE_SET_MISMATCH") unless !stale_ids.empty? && stale_ids.uniq.length == stale_ids.length &&
          selected.length == stale_ids.length
        return rejected("RECOVERY_OLD_WITNESS_MISSING") if old_witnesses.empty?

        old_results = old_witnesses.map { |witness| replay_old.call(witness) }
        return unknown("RECOVERY_OLD_WITNESS_REPLAY_FAILED") unless old_results.all? { |result| result == true }

        new_results = selected.map { |item| replay_new.call(item) }
        return unknown("RECOVERY_REPLACEMENT_REPLAY_FAILED") unless new_results.all? { |result| result == true }

        { status: "RECOVERY_REPLAYED", valid: true, restored_ids: selected.map { |item| item.fetch("id") }.sort,
          old_witness_count: old_witnesses.length, replacement_count: selected.length }
      rescue StandardError
        unknown("RECOVERY_REPLAY_INTERNAL")
      end

      def rejected(code)
        { status: "REJECTED", valid: false, reason_code: code, restored_ids: [] }
      end
      private_class_method :rejected

      def unknown(code)
        { status: "UNKNOWN", valid: false, reason_code: code, restored_ids: [] }
      end
      private_class_method :unknown

      def plan_digest(checker_digest, impact_known, stale_ids)
        Digest::SHA256.hexdigest(JSON.generate([checker_digest, impact_known, stale_ids.sort]))
      end
      private_class_method :plan_digest
    end
  end
end
