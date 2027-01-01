# frozen_string_literal: true

require "digest"
require_relative "../verification/lean"

module RubyVow
  module Soundness
    module MutationCorpus
      CASES = {
        "F01" => { category: "target_code", layer: "source semantics", expected: "REFUTED", required_statuses: %w[REFUTED], probe: "CRuby and checker counterexample agree" },
        "F02" => { category: "checker", layer: "exit coverage", expected: "EXIT_INVENTORY_MISMATCH", required_reason_codes: %w[EXIT_INVENTORY_MISMATCH], required_controls: %w[deleted_return_named deleted_raise_named], probe: "deleted return and raise keys are named" },
        "F03" => { category: "checker", layer: "target and obligation coverage", expected: %w[OBLIGATION_DUPLICATE OBLIGATION_COVERAGE_MISMATCH TARGET_SET_MISMATCH], required_reason_codes: %w[OBLIGATION_DUPLICATE OBLIGATION_COVERAGE_MISMATCH TARGET_SET_MISMATCH], probe: "duplicate, missing, and unregistered targets rejected" },
        "F04" => { category: "checker", layer: "contract and theorem binding", expected: %w[CLAIM_MISMATCH PROOF_KERNEL_REPLAY_FAILED], required_reason_codes: %w[CLAIM_MISMATCH PROOF_KERNEL_REPLAY_FAILED], probe: "changed claim and forged proof type are detected while the accepted control replays" },
        "F05" => { category: "target_code", layer: "K translation correspondence", expected: "K_CORRESPONDENCE_MISMATCH", required_reason_codes: %w[K_CORRESPONDENCE_MISMATCH], required_statuses: %w[REFUTED], probe: "concrete source/IR disagreement" },
        "F06" => { category: "checker", layer: "assumption closure and feasibility", expected: %w[DEPENDENCY_CYCLE EXTERNAL_ASSUMPTIONS_PRESENT NO_NORMAL_EXIT], required_reason_codes: %w[DEPENDENCY_CYCLE EXTERNAL_ASSUMPTIONS_PRESENT NO_NORMAL_EXIT], probe: "cycle, external assumption, and no-normal-exit are identified" },
        "F07" => { category: "checker", layer: "solver isolation", expected: "UNKNOWN", required_reason_codes: %w[SMT_DOMAIN_CONTRADICTS_WITNESS], required_statuses: %w[UNKNOWN], required_controls: %w[empty_output_unknown false_unsat_exit4 timeout_unknown], probe: "false UNSAT conflict is isolated, malformed output and timeout cannot yield PROVED" },
        "F08" => { category: "checker", layer: "axiom and theorem audit", expected: %w[AXIOM_UNAPPROVED PROOF_ARTIFACT_TAMPERED], required_reason_codes: %w[AXIOM_UNAPPROVED PROOF_ARTIFACT_TAMPERED], required_controls: %w[native_evaluation_axiom_rejected foreign_same_name_axiom_rejected], probe: "unapproved dependency, native evaluation, foreign axiom, or artifact rejected" },
        "F09" => { category: "checker", layer: "evidence freshness and schema", expected: %w[CHECKER_DIGEST_MISMATCH OBLIGATION_DUPLICATE EXPECTED_KEYS_MISMATCH JSON_DUPLICATE_KEY_REJECTED JSON_TRUNCATION_REJECTED], required_reason_codes: %w[CHECKER_DIGEST_MISMATCH OBLIGATION_DUPLICATE EXPECTED_KEYS_MISMATCH JSON_DUPLICATE_KEY_REJECTED JSON_TRUNCATION_REJECTED], required_controls: %w[unknown_status_nonzero], probe: "stale, unknown, or malformed report rejected" },
        "F10" => { category: "checker", layer: "promotion-time integrity", expected: %w[SOURCE_DIGEST_MISMATCH SOURCE_MANIFEST_MISMATCH BUILD_SOURCE_DIGEST_CHANGED], required_reason_codes: %w[SOURCE_DIGEST_MISMATCH SOURCE_MANIFEST_MISMATCH BUILD_SOURCE_DIGEST_CHANGED], required_controls: %w[one_concurrent_winner post_gate_source_mutation_rejected], probe: "post-check source or dependency change blocks promotion" },
        "F11" => { category: "checker", layer: "consumer consistency", expected: %w[CONDITIONAL STALE UNKNOWN SMT_VALID], required_statuses: %w[CONDITIONAL STALE UNKNOWN SMT_VALID], required_controls: %w[consumer_warning_nonzero lsp_stale_warning ci_skip_rejected], probe: "non-PROVED consumer output remains warning and nonzero; CI skips fail" },
        "F12" => { category: "checker", layer: "positive and negative controls", expected: %w[SMT_VALID PROVED REFUTED], required_statuses: %w[REFUTED], acceptable_statuses: %w[SMT_VALID PROVED], required_controls: %w[absolute_control_accepted bigint_control_accepted exception_control_accepted identity_accepted nil_control_accepted short_circuit_control_accepted tenant_control_accepted withdraw_control_accepted], probe: "fixed positive examples pass and incorrect example is refuted" }
      }.freeze
      IDS = CASES.keys.freeze
      CATEGORIES = %w[target_code checker].freeze
      GENERAL_SOUNDNESS_WITNESS = <<~LEAN.freeze
        namespace RubyVow.Soundness
        theorem rubyvow_t54_expected_fullK_type
            (functions : StaticCall) (policy : FullKPolicy) (source : KExpr)
            (contract : FullKContract) (body : IRExpr)
            (expectedTargets : List String) (expectedSource : KExpr) (expectedContract : FullKContract)
            (expectedShapes : List (String × KShape)) (expectedTotal : Bool)
            (certificate : FullKCertificate functions policy source contract body)
            (haccepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal source contract body certificate = true) :
            fullKCovers policy certificate ∧
            (∃ environment, policy.admitted environment ∧ fullKPre functions contract environment) ∧
            (∀ environment, policy.admitted environment → fullKPre functions contract environment →
              (observationsK functions environment source = observationsIR functions environment body ∧
               (∀ outcome, outcome ∈ observationsIR functions environment body → fullKAllowed functions contract environment outcome) ∧
               (policy.requiresTotal = true → terminates functions environment body))) := by
          exact fullK_accept_sound functions policy source contract body expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate haccepted
        end RubyVow.Soundness
      LEAN

      module_function

      def case!(id)
        CASES.fetch(id.to_s) { raise ArgumentError, "unknown soundness mutation #{id}" }
      end

      def evidence(id, observed:, fired:, rejected:, reason_codes: [], statuses: [], controls: {}, details: {})
        definition = case!(id)
        raise ArgumentError, "#{id} mutation probe did not fire" unless fired == true
        raise ArgumentError, "#{id} rejection evidence is missing" if rejected.nil? || rejected == false || rejected == ""
        raise ArgumentError, "#{id} observed evidence is missing" if observed.nil? || observed == false || observed == ""
        raise ArgumentError, "#{id} reason codes must be strings" unless reason_codes.is_a?(Array) && reason_codes.all? { |item| item.is_a?(String) }
        raise ArgumentError, "#{id} statuses must be strings" unless statuses.is_a?(Array) && statuses.all? { |item| item.is_a?(String) }
        raise ArgumentError, "#{id} controls must be a string-keyed boolean map" unless controls.is_a?(Hash) &&
          controls.all? { |key, value| key.is_a?(String) && [true, false].include?(value) }
        {
          "id" => id.to_s,
          "category" => definition.fetch(:category),
          "layer" => definition.fetch(:layer),
          "expected" => definition.fetch(:expected),
          "observed" => observed,
          "observed_reason_codes" => reason_codes.uniq.sort,
          "observed_statuses" => statuses.uniq.sort,
          "observed_controls" => controls,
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
        normalized_records = Array(records).map { |item| stringify(item) }
        by_id = normalized_records.to_h { |item| [item.fetch("id"), item] }
        missing = IDS - by_id.keys
        unexpected = by_id.keys - IDS
        duplicate = normalized_records.length != by_id.length
        case_checks = IDS.filter_map do |id|
          record = by_id[id]
          next unless record
          definition = case!(id)
          actual_reasons = Array(record["observed_reason_codes"]).select { |item| item.is_a?(String) }.uniq.sort
          actual_statuses = Array(record["observed_statuses"]).select { |item| item.is_a?(String) }.uniq.sort
          actual_controls = record["observed_controls"].is_a?(Hash) ? record["observed_controls"] : {}
          required_reasons = Array(definition[:required_reason_codes]).sort
          required_statuses = Array(definition[:required_statuses]).sort
          acceptable_statuses = Array(definition[:acceptable_statuses])
          required_controls = Array(definition[:required_controls])
          missing_reasons = required_reasons - actual_reasons
          missing_statuses = required_statuses - actual_statuses
          matched_acceptable = acceptable_statuses & actual_statuses
          missing_controls = required_controls.reject { |name| actual_controls[name] == true }
          failed = record["category"] != definition.fetch(:category) || record["mutation_fired"] != true || record["observed"].nil? || record["observed"] == false ||
            record["observed"] == "" || record["rejection_evidence"].nil? || record["rejection_evidence"] == false ||
            record["rejection_evidence"] == "" || !missing_reasons.empty? || !missing_statuses.empty? ||
            (!acceptable_statuses.empty? && matched_acceptable.empty?) || !missing_controls.empty? ||
            record["expected"] != definition.fetch(:expected) || record["layer"] != definition.fetch(:layer)
          { "id" => id, "category" => definition.fetch(:category), "mutation_fired" => record["mutation_fired"] == true,
            "expected" => definition[:expected], "required_reason_codes" => required_reasons,
            "observed_reason_codes" => actual_reasons, "missing_reason_codes" => missing_reasons,
            "required_statuses" => required_statuses, "observed_statuses" => actual_statuses,
            "missing_statuses" => missing_statuses, "acceptable_statuses" => acceptable_statuses,
            "matched_acceptable_statuses" => matched_acceptable,
            "required_controls" => required_controls, "observed_controls" => actual_controls,
            "missing_controls" => missing_controls,
            "expected_metadata_matches" => record["expected"] == definition.fetch(:expected) && record["layer"] == definition.fetch(:layer),
            "status" => failed ? "FAILED" : "MATCHED" }
        end
        reason_mismatches = case_checks.select { |item| item.fetch("status") != "MATCHED" }.map do |item|
          { "id" => item.fetch("id"), "missing_reason_codes" => item.fetch("missing_reason_codes"),
            "missing_statuses" => item.fetch("missing_statuses"), "missing_controls" => item.fetch("missing_controls"),
            "mutation_fired" => item.fetch("mutation_fired") }
        end
        complete = missing.empty? && unexpected.empty? && !duplicate && case_checks.length == IDS.length && reason_mismatches.empty?
        category_summary = CATEGORIES.to_h do |category|
          expected_ids = IDS.select { |id| CASES.fetch(id).fetch(:category) == category }
          matched_ids = case_checks.select { |item| item.fetch("category") == category && item.fetch("status") == "MATCHED" }.map { |item| item.fetch("id") }
          surviving_ids = expected_ids - matched_ids
          [category, { "required_ids" => expected_ids, "observed_ids" => case_checks.select { |item| item.fetch("category") == category }.map { |item| item.fetch("id") },
            "matched_ids" => matched_ids, "required_count" => expected_ids.length, "observed_count" => matched_ids.length,
            "detected_count" => matched_ids.length, "surviving_ids" => surviving_ids, "surviving_count" => surviving_ids.length,
            "complete" => matched_ids.sort == expected_ids.sort }]
        end
        failed_ids = case_checks.select { |item| item.fetch("status") != "MATCHED" }.map { |item| item.fetch("id") }
        surviving_ids = (missing + failed_ids).uniq.sort
        detected_by_category = {
          "program_mutations" => category_summary.fetch("target_code"),
          "verifier_faults" => category_summary.fetch("checker")
        }
        {
          "schema" => 1,
          "suite" => "T54 checker-mutants",
          "mutation_ids" => IDS,
          "cases" => by_id.values.sort_by { |item| item.fetch("id") },
          "case_checks" => case_checks,
          "mutation_groups" => category_summary,
          "detected_by_category" => detected_by_category,
          "surviving_mutant_ids" => surviving_ids,
          "surviving_mutant_count" => surviving_ids.length,
          "reason_mismatches" => reason_mismatches,
          "required_count" => IDS.length,
          "observed_count" => by_id.length,
          "missing_ids" => missing,
          "unexpected_ids" => unexpected,
          "duplicate_ids" => duplicate,
          "all_mutations_fired" => complete,
          "protected_replay_complete" => false,
          "general_soundness_theorem_replayed" => general_soundness.is_a?(Hash) && general_soundness["status"] == "KERNEL_REPLAYED",
          "general_soundness" => general_soundness,
          "status" => complete ? "FINITE_CONTROLS_TESTED" : "INCOMPLETE"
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
      # tool. The appended exact-type witness is kernel checked, and the model
      # source is compared with the copy in this trusted checkout.
      def replay_general_soundness(source:, source_path: nil, timeout_seconds: 180)
        text = source.to_s
        reference = File.read(File.expand_path("../../../lean/RubyVow/KSemantics.lean", __dir__), encoding: "UTF-8")
        reference_digest = Digest::SHA256.hexdigest(reference.to_s)
        source_digest = Digest::SHA256.hexdigest(text)
        reference_matches = source_digest == reference_digest
        unless reference_matches
          return {
            "schema" => 1,
            "status" => "REJECTED",
            "theorem" => "RubyVow.Soundness.fullK_accept_sound",
            "supporting_theorems" => %w[RubyVow.Soundness.fullK_accept_sound RubyVow.Soundness.accept_sound
              RubyVow.Soundness.rubyvow_t54_expected_fullK_type],
            "generalized_parameters" => %w[functions policy source contract body certificate],
            "expected_type_witness_replayed" => false,
            "typed_witness_replayed" => false,
            "lean_valid" => false,
            "trusted_reference_matches" => false,
            "trusted_reference_digest" => reference_digest,
            "typed_witness_digest" => Digest::SHA256.hexdigest(GENERAL_SOUNDNESS_WITNESS),
            "source_digest" => source_digest,
            "source_path" => source_path && File.expand_path(source_path),
            "reason_codes" => ["TRUSTED_SOUNDNESS_SOURCE_MISMATCH"],
            "error" => "untrusted Lean source was not executed",
            "protected_replay_complete" => false
          }
        end
        replay_source = "#{text}\n#{GENERAL_SOUNDNESS_WITNESS}"
        lean = RubyVow::Verification::Lean.new.check(replay_source, timeout_seconds: timeout_seconds)
        required_declarations = %w[RubyVow.Soundness.fullK_accept_sound RubyVow.Soundness.accept_sound
          RubyVow.Soundness.rubyvow_t54_expected_fullK_type]
        audited = required_declarations.all? do |name|
          lean[:output].match?(/['`]?#{Regexp.escape(name)}['`]?(?: does not depend on any axioms| depends on axioms:)/i)
        end
        used = Array(lean[:used_axioms])
        unapproved = used.reject { |name| RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.key?(name) }
        # The appended witness has the independently fixed full proposition as
        # its result type and applies fullK_accept_sound to that type. Lean must
        # typecheck this term; name/signature/body substring matches are not
        # evidence of the theorem's meaning. In protected replay, the complete
        # modeled semantics source must also be byte-identical to the source
        # read from the trusted checkout, so definitions cannot be weakened in
        # lockstep with the theorem and witness.
        valid = lean[:valid] == true && audited && unapproved.empty?
        {
          "schema" => 1,
          "status" => valid ? "KERNEL_REPLAYED" : "REJECTED",
          "theorem" => "RubyVow.Soundness.fullK_accept_sound",
          "supporting_theorems" => required_declarations,
          "generalized_parameters" => %w[functions policy source contract body certificate],
          "expected_type_witness_replayed" => lean[:valid] == true,
          "trusted_reference_matches" => reference_matches,
          "trusted_reference_digest" => reference_digest,
          "lean_valid" => lean[:valid] == true,
          "typed_witness_replayed" => lean[:valid] == true,
          "typed_witness_digest" => Digest::SHA256.hexdigest(GENERAL_SOUNDNESS_WITNESS),
          "axiom_audit_complete" => audited,
          "used_axioms" => used,
          "unapproved_axioms" => unapproved,
          "lean_output" => lean[:output].to_s,
          "checker_output_digest" => Digest::SHA256.hexdigest(lean[:output].to_s),
          "source_digest" => source_digest,
          "source_path" => source_path && File.expand_path(source_path),
          "assurance_scope" => "Lean theorem over explicit FullKCertificate premises for KExpr/IRExpr; accompanying eval_preserved and erased_preserved lemmas relate this closed syntax to the restricted RubyExpr evaluator with unbounded integers and abstract static calls. Trusted-source identity is checked, but no Prism/source-to-K or CRuby correspondence is proved",
          "protected_replay_complete" => false
        }
      rescue StandardError => error
        { "schema" => 1, "status" => "REJECTED", "theorem" => "RubyVow.Soundness.fullK_accept_sound",
          "source_digest" => Digest::SHA256.hexdigest(source.to_s),
          "error" => "#{error.class}: #{error.message}", "protected_replay_complete" => false }
      end

      def stringify(value)
        case value
        when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
        when Array then value.map { |item| stringify(item) }
        else value
        end
      end
    end
  end
end
