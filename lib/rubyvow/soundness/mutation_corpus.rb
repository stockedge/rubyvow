# frozen_string_literal: true

require "digest"
require_relative "../verification/lean"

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
      GENERAL_SOUNDNESS_WITNESS = <<~LEAN.freeze
        namespace RubyVow.Soundness
        theorem rubyvow_t54_expected_fullK_type
            (functions : StaticCall) (policy : FullKPolicy) (source : KExpr)
            (contract : FullKContract) (body : IRExpr)
            (certificate : FullKCertificate functions policy source contract body)
            (haccepted : fullKAccept policy source contract body certificate = true) :
            fullKCovers policy certificate ∧
            (∃ environment, policy.admitted environment ∧ contract.pre environment) ∧
            (∀ environment, policy.admitted environment → contract.pre environment →
              (observationsK functions environment source = observationsIR functions environment body ∧
               (∀ outcome, outcome ∈ observationsIR functions environment body → contract.allowed environment outcome) ∧
               (policy.requiresTotal = true → terminates functions environment body))) := by
          exact fullK_accept_sound functions policy source contract body certificate haccepted
        end RubyVow.Soundness
      LEAN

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

      def summarize(records, replay_general_soundness: false)
        general_soundness = if replay_general_soundness
                              replay_checked_in_general_soundness
                            end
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
          "general_soundness_theorem_replayed" => general_soundness.is_a?(Hash) && general_soundness["status"] == "KERNEL_REPLAYED",
          "general_soundness" => general_soundness,
          "status" => missing.empty? && !duplicate && by_id.values.all? { |item| item["mutation_fired"] == true } ? "FINITE_CONTROLS_TESTED" : "INCOMPLETE"
        }
      end

      def replay_checked_in_general_soundness
        trusted_path = File.expand_path("../../../lean/RubyVow/KSemantics.lean", __dir__)
        replay_general_soundness(source: File.read(trusted_path, encoding: "UTF-8"), source_path: trusted_path)
      rescue StandardError => error
        { "schema" => 1, "status" => "REJECTED", "theorem" => "RubyVow.Soundness.fullK_accept_sound",
          "source_path" => trusted_path, "error" => "#{error.class}: #{error.message}",
          "protected_replay_complete" => false }
      end

      # Replay the checked-in general acceptance theorem with the actual Lean
      # tool. Evidence is derived from compiler exit, axiom audit output, and
      # theorem shape; callers cannot set a success bit.
      def replay_general_soundness(source:, source_path: nil, timeout_seconds: 180)
        text = source.to_s
        theorem = text[/^theorem fullK_accept_sound\b.*?\:= by\s*$/m]
        parameters = %w[functions policy source contract body certificate]
        shape_checks = {
          "generic_parameters" => parameters.all? { |name| theorem.to_s.match?(/\(#{Regexp.escape(name)}\s*:/) },
          "quantifies_admitted_environments" => theorem.to_s.include?("∀ environment, policy.admitted environment → contract.pre environment"),
          "covers_observations_and_totality" => theorem.to_s.include?("observationsK functions environment source = observationsIR functions environment body") &&
            theorem.to_s.include?("policy.requiresTotal = true → terminates functions environment body"),
          "certificate_premises_are_explicit" => text.include?("contractAllowed : ∀ environment") &&
            text.include?("nonVacuous : ∃ environment") && text.include?("totality : ∀ environment")
        }
        replay_source = "#{text}\n#{GENERAL_SOUNDNESS_WITNESS}"
        lean = RubyVow::Verification::Lean.new.check(replay_source, timeout_seconds: timeout_seconds)
        required_declarations = %w[RubyVow.Soundness.fullK_accept_sound RubyVow.Soundness.accept_sound
          RubyVow.Soundness.rubyvow_t54_expected_fullK_type]
        audited = required_declarations.all? do |name|
          lean[:output].match?(/['`]?#{Regexp.escape(name)}['`]?(?: does not depend on any axioms| depends on axioms:)/i)
        end
        used = Array(lean[:used_axioms])
        unapproved = used.reject { |name| RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.key?(name) }
        valid = lean[:valid] == true && shape_checks.values.all? && audited && unapproved.empty?
        {
          "schema" => 1,
          "status" => valid ? "KERNEL_REPLAYED" : "REJECTED",
          "theorem" => "RubyVow.Soundness.fullK_accept_sound",
          "supporting_theorems" => required_declarations,
          "generalized_parameters" => parameters.select { |name| theorem.to_s.match?(/\(#{Regexp.escape(name)}\s*:/) },
          "shape_checks" => shape_checks,
          "lean_valid" => lean[:valid] == true,
          "typed_witness_replayed" => lean[:valid] == true,
          "typed_witness_digest" => Digest::SHA256.hexdigest(GENERAL_SOUNDNESS_WITNESS),
          "axiom_audit_complete" => audited,
          "used_axioms" => used,
          "unapproved_axioms" => unapproved,
          "lean_output" => lean[:output].to_s,
          "checker_output_digest" => Digest::SHA256.hexdigest(lean[:output].to_s),
          "source_digest" => Digest::SHA256.hexdigest(text),
          "source_path" => source_path && File.expand_path(source_path),
          "assurance_scope" => "Lean theorem over explicit FullKCertificate premises; not a Ruby-to-K translation proof",
          "protected_replay_complete" => false
        }
      rescue StandardError => error
        { "schema" => 1, "status" => "REJECTED", "theorem" => "RubyVow.Soundness.fullK_accept_sound",
          "source_digest" => Digest::SHA256.hexdigest(source.to_s),
          "error" => "#{error.class}: #{error.message}", "protected_replay_complete" => false }
      end
    end
  end
end
