# frozen_string_literal: true

require "digest"

module RubyVow
  module Soundness
    module MutationCorpus
      CASES = {
        "F01" => { layer: "source semantics", expected: "REFUTED", probe: "CRuby and checker counterexample agree" },
        "F02" => { layer: "exit coverage", expected: "EXIT_INVENTORY_MISMATCH", probe: "deleted exit key is named" },
        "F03" => { layer: "target and obligation coverage", expected: %w[OBLIGATION_DUPLICATE OBLIGATION_COVERAGE_MISMATCH TARGET_SET_MISMATCH], probe: "duplicate, missing, and unregistered targets rejected" },
        "F04" => { layer: "contract and theorem binding", expected: %w[CLAIM_MISMATCH PROOF_CLAIM_MISMATCH], probe: "changed claim is detected" },
        "F05" => { layer: "K translation correspondence", expected: "K_CORRESPONDENCE_MISMATCH", probe: "concrete source/IR disagreement" },
        "F06" => { layer: "assumption closure and feasibility", expected: %w[DEPENDENCY_CYCLE EXTERNAL_ASSUMPTIONS_PRESENT], probe: "cycle or external assumption is identified" },
        "F07" => { layer: "solver isolation", expected: "UNKNOWN", probe: "fake solver cannot yield PROVED" },
        "F08" => { layer: "axiom and theorem audit", expected: %w[AXIOM_UNAPPROVED PROOF_ARTIFACT_TAMPERED], probe: "unapproved dependency or artifact rejected" },
        "F09" => { layer: "evidence freshness and schema", expected: %w[CHECKER_DIGEST_MISMATCH OBLIGATION_DUPLICATE EXPECTED_KEYS_MISMATCH], probe: "stale or malformed report rejected" },
        "F10" => { layer: "promotion-time integrity", expected: %w[SOURCE_DIGEST_MISMATCH SOURCE_MANIFEST_DIGEST_MISMATCH], probe: "post-check source change blocks promotion" },
        "F11" => { layer: "consumer consistency", expected: %w[CONDITIONAL_STALE_UNKNOWN], probe: "non-PROVED consumer output remains warning and nonzero" },
        "F12" => { layer: "positive and negative controls", expected: %w[CONTROL_ACCEPTED CONTROL_REFUTED], probe: "both correct and incorrect examples are distinguished" }
      }.freeze
      IDS = CASES.keys.freeze

      module_function

      def case!(id)
        CASES.fetch(id.to_s) { raise ArgumentError, "unknown soundness mutation #{id}" }
      end

      def evidence(id, observed:, fired:, rejected:, details: {})
        definition = case!(id)
        raise ArgumentError, "#{id} mutation probe did not fire" unless fired == true
        raise ArgumentError, "#{id} rejection evidence is missing" if rejected.nil? || rejected == false || rejected == ""
        {
          "id" => id.to_s,
          "layer" => definition.fetch(:layer),
          "expected" => definition.fetch(:expected),
          "observed" => observed,
          "mutation_fired" => true,
          "rejection_evidence" => rejected,
          "details" => details,
          "fixture_digest" => Digest::SHA256.hexdigest(Marshal.dump([id.to_s, details]))
        }
      end

      def summarize(records)
        by_id = Array(records).to_h { |item| [item.fetch("id"), item] }
        missing = IDS - by_id.keys
        duplicate = Array(records).length != by_id.length
        {
          "schema" => 1,
          "suite" => "T54 checker-mutants",
          "mutation_ids" => IDS,
          "cases" => by_id.values.sort_by { |item| item.fetch("id") },
          "required_count" => IDS.length,
          "observed_count" => by_id.length,
          "missing_ids" => missing,
          "duplicate_ids" => duplicate,
          "all_mutations_fired" => missing.empty? && !duplicate && by_id.values.all? { |item| item["mutation_fired"] == true },
          "protected_replay_complete" => false,
          "general_soundness_theorem_replayed" => false,
          "status" => missing.empty? && !duplicate && by_id.values.all? { |item| item["mutation_fired"] == true } ? "FINITE_CONTROLS_TESTED" : "INCOMPLETE"
        }
      end
    end
  end
end
