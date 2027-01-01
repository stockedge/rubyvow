# frozen_string_literal: true

require 'base64'
require 'digest'
require 'json'
require 'openssl'
require_relative 'mutation_corpus'

module RubyVow
  module Soundness
    # Verifies an externally signed T54 replay receipt. This module never
    # creates keys or signatures; trust roots and expected bindings come from
    # protected job configuration.
    module ProtectedReceipt
      SCHEMA = 1
      KIND = 'rubyvow.t54.protected-replay'
      SUITES = %w[
        test/conformance/T48_test.rb
        test/conformance/T54_test.rb
        test/soundness/mutation_corpus_test.rb
        test/soundness/protected_receipt_test.rb
      ].freeze
      TOOL_NAMES = %w[ruby lean z3].freeze
      SOUNDNESS_SOURCE_PATH = 'lean/RubyVow/KSemantics.lean'
      GENERAL_SOUNDNESS_THEOREMS = %w[
        RubyVow.Soundness.fullK_accept_sound
        RubyVow.Soundness.accept_sound
        RubyVow.Soundness.rubyvow_t54_expected_fullK_type
      ].freeze
      GENERAL_SOUNDNESS_PARAMETERS = %w[functions policy source contract body certificate].freeze
      APPROVED_LEAN_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
      REQUIRED_CORPUS_TESTS = %w[
        test_f01_withdraw_addition_mutant_fires_and_matches_cruby_witness
        test_f02_deleted_early_return_is_named_by_independent_exit_inventory
        test_f03_duplicate_missing_and_unregistered_targets_fail_independent_coverage
        test_f04_contract_and_theorem_substitution_is_rejected
        test_f05_short_circuit_nullable_and_big_integer_mutations_have_concrete_differences
        test_f06_cycles_external_assumptions_and_no_entry_witness_do_not_pass
        test_f07_false_unsat_empty_output_and_timeout_never_prove
        test_f08_unapproved_axiom_and_changed_proof_artifact_are_rejected
        test_f09_stale_duplicate_and_truncated_reports_are_rejected
        test_f10_changed_source_digest_blocks_promotion
        test_f11_cli_lsp_and_ci_views_fail_closed_on_non_proved_states
        test_f12_positive_control_and_refuted_mutant_are_both_distinguished
        test_corpus_summary_does_not_mark_missing_mutations_complete
        test_invalidation_and_recovery_use_isolated_scratch_evidence
      ].freeze
      REQUIRED_T54_RECOVERY_TEST = 'test_recovery_invalidates_reverse_dependencies_then_replays_before_promotion'
      REQUIRED_T54_TESTS = %w[
        test_f02_independent_prism_inventory_catches_deleted_early_return
        test_f12_both_decision_mutants_are_killed_by_positive_and_negative_controls
        test_recovery_invalidates_reverse_dependencies_then_replays_before_promotion
        test_general_k_acceptance_soundness_is_kernel_checked_and_mutation_sensitive
      ].freeze
      REQUIRED_RECEIPT_TESTS = %w[
        test_valid_signed_receipt_binds_exact_commit_source_tools_and_checks
        test_trusted_job_payload_builder_preserves_the_candidate_and_source_bindings
        test_standalone_verifier_uses_only_external_environment_pins
        test_wrong_protected_binding_is_rejected_even_with_valid_signature
        test_stale_candidate_replay_or_cross_commit_receipt_is_rejected
        test_wrong_toolchain_and_inventory_pins_are_rejected
        test_general_soundness_reference_digest_is_bound_to_the_inventory
        test_changed_signature_and_receipt_or_key_bytes_are_rejected
        test_incomplete_corpus_or_missing_recovery_test_cannot_be_attested
        test_duplicate_json_keys_and_missing_external_pins_fail_closed
      ].freeze
      DIGEST = /\A[0-9a-f]{64}\z/.freeze
      COMMIT = /\A(?:[0-9a-f]{40}|[0-9a-f]{64})\z/.freeze

      module_function

      def verify(envelope_bytes:, public_key_bytes:, expected:)
        envelope = parse_object(envelope_bytes, 'receipt envelope')
        return rejected('RECEIPT_ENVELOPE_FIELDS_INVALID') unless envelope.keys.sort == %w[payload schema signature]
        return rejected('RECEIPT_SCHEMA_INVALID') unless envelope['schema'] == SCHEMA
        payload = envelope['payload']
        return rejected('RECEIPT_PAYLOAD_INVALID') unless payload.is_a?(Hash)
        return rejected('RECEIPT_SIGNATURE_INVALID') unless envelope['signature'].is_a?(String)

        required_pins = %w[receipt_sha256 public_key_sha256 source_inventory_sha256 candidate_inventory_sha256 toolchain_sha256]
        return rejected('PROTECTED_PINS_MISSING') unless expected.is_a?(Hash) &&
          required_pins.all? { |key| valid_pin?(expected[key]) } && %w[trusted_commit candidate_commit].all? do |key|
            expected[key].is_a?(String) && expected[key].match?(COMMIT)
          end
        return rejected('RECEIPT_DIGEST_MISMATCH') unless Digest::SHA256.hexdigest(envelope_bytes) == expected['receipt_sha256']
        return rejected('PUBLIC_KEY_DIGEST_MISMATCH') unless Digest::SHA256.hexdigest(public_key_bytes) == expected['public_key_sha256']

        public_key = OpenSSL::PKey.read(public_key_bytes)
        return rejected('PUBLIC_KEY_TYPE_INVALID') unless public_key.oid == 'ED25519'
        signature = decode_signature(envelope['signature'])
        signed_bytes = canonical_json(payload)
        return rejected('RECEIPT_SIGNATURE_INVALID') unless public_key.verify(nil, signature, signed_bytes)

        result = validate_payload(payload)
        return result unless result['valid']
        bindings = {
          'trusted_commit' => payload.dig('binding', 'trusted_commit'),
          'source_inventory_sha256' => payload.dig('binding', 'source_inventory_sha256'),
          'candidate_commit' => payload.dig('binding', 'candidate_commit'),
          'candidate_inventory_sha256' => payload.dig('binding', 'candidate_inventory_sha256'),
          'toolchain_sha256' => Digest::SHA256.hexdigest(canonical_json(payload.fetch('toolchain')))
        }
        mismatch = bindings.any? { |key, value| expected[key] != value }
        return rejected('PROTECTED_BINDING_MISMATCH', bindings: bindings) if mismatch

        { 'valid' => true, 'status' => 'T54_PROTECTED_REPLAY_VERIFIED',
          'receipt_sha256' => expected['receipt_sha256'], 'payload_sha256' => Digest::SHA256.hexdigest(signed_bytes),
          'bindings' => bindings, 'suite_count' => payload.fetch('suites').length,
          'mutation_count' => payload.dig('mutation_summary', 'observed_count'),
          'protected_replay_complete' => true, 'release_promotion' => false }
      rescue StandardError => error
        rejected('RECEIPT_VERIFICATION_ERROR', error: "#{error.class}: #{error.message}")
      end

      def validate_payload(payload)
        return rejected('RECEIPT_PAYLOAD_FIELDS_INVALID') unless payload.keys.sort ==
          %w[binding candidate_replay kind mutation_summary schema status suites toolchain]
        return rejected('RECEIPT_SCHEMA_INVALID') unless payload['schema'] == SCHEMA
        return rejected('RECEIPT_KIND_INVALID') unless payload['kind'] == KIND
        return rejected('RECEIPT_STATUS_INVALID') unless payload['status'] == 'T54_CHECKS_PASSED'
        return rejected('RECEIPT_BINDING_INVALID') unless valid_payload_binding?(payload['binding'])
        return rejected('CANDIDATE_REPLAY_INVALID') unless valid_candidate_replay?(payload['candidate_replay'], payload['binding'])
        return rejected('TOOLCHAIN_INVALID') unless valid_toolchain?(payload['toolchain'])
        return rejected('SUITE_EVIDENCE_INVALID') unless valid_suites?(payload['suites'])
        return rejected('MUTATION_SUMMARY_INVALID') unless valid_mutation_summary?(payload['mutation_summary'], payload['binding'])
        return rejected('RECOVERY_CHECK_MISSING') unless recovery_check_present?(payload['suites'])
        { 'valid' => true }
      end

      def valid_payload_binding?(binding)
        return false unless binding.is_a?(Hash) && binding.keys.sort == %w[
          candidate_bytes candidate_commit candidate_file_count candidate_files candidate_inventory_sha256
          source_bytes source_file_count source_files source_inventory_sha256 trusted_commit
        ].sort
        return false unless binding.is_a?(Hash) && binding['trusted_commit'].is_a?(String) && binding['trusted_commit'].match?(COMMIT) &&
          binding['candidate_commit'].is_a?(String) && binding['candidate_commit'].match?(COMMIT) &&
          valid_pin?(binding['source_inventory_sha256']) && binding['source_file_count'].is_a?(Integer) &&
          binding['source_file_count'].positive? && binding['source_bytes'].is_a?(Integer) && binding['source_bytes'].positive? &&
          valid_file_inventory?(binding['source_files'], binding['source_file_count'], binding['source_bytes'], binding['source_inventory_sha256']) &&
          valid_pin?(binding['candidate_inventory_sha256']) && binding['candidate_file_count'].is_a?(Integer) &&
          binding['candidate_file_count'].positive? && binding['candidate_bytes'].is_a?(Integer) && binding['candidate_bytes'].positive? &&
          valid_file_inventory?(binding['candidate_files'], binding['candidate_file_count'], binding['candidate_bytes'], binding['candidate_inventory_sha256'])
        true
      end

      def valid_file_inventory?(files, count, bytes, digest)
        return false unless files.is_a?(Array) && files.length == count
        return false unless files.all? { |item|
          item.is_a?(Hash) && item.keys.sort == %w[bytes path sha256] && item['path'].is_a?(String) &&
            !item['path'].start_with?('/') && !item['path'].split('/').include?('..') && !item['path'].include?('\\') &&
            item['bytes'].is_a?(Integer) && item['bytes'] >= 0 && valid_pin?(item['sha256'])
        }
        paths = files.map { |item| item.fetch('path') }
        paths == paths.sort && paths.uniq == paths && files.sum { |item| item.fetch('bytes') } == bytes &&
          Digest::SHA256.hexdigest(canonical_json(files)) == digest
      end

      def valid_candidate_replay?(receipt, binding)
        return false unless receipt.is_a?(Hash) && receipt['status'] == 'CANDIDATE_REPLAYED' && receipt['replay_result'] == 'CANDIDATE_REPLAYED' &&
          receipt['translation_replay_status'] == 'CANDIDATE_REPLAYED' && receipt['candidate_proof_replay'] == true &&
          receipt['complete'] == true && receipt['promotion_eligible'] == false && receipt['release_promotion'] == false &&
          receipt['trusted_checkout'] == binding['trusted_commit'] && receipt['candidate_checkout'] == binding['candidate_commit'] &&
          receipt['candidate_inventory_digest'] == binding['candidate_inventory_sha256'] &&
          valid_pin?(receipt['candidate_replay_digest']) && valid_pin?(receipt['checker_digest']) &&
          valid_pin?(receipt['source_manifest_digest'])
        inputs = receipt['input_manifest']
        return false unless inputs.is_a?(Array) && !inputs.empty? && inputs.all? { |item|
          item.is_a?(Hash) && item['path'].is_a?(String) && valid_pin?(item['digest']) &&
            binding['candidate_files'].any? { |file| file['path'] == item['path'] && file['sha256'] == item['digest'] }
        }
        Digest::SHA256.hexdigest(canonical_json(inputs)) == receipt['source_manifest_digest']
      end

      def valid_toolchain?(toolchain)
        return false unless toolchain.is_a?(Hash) && toolchain.keys.sort == %w[lean prism ruby z3]
        TOOL_NAMES.all? do |name|
          item = toolchain[name]
          item.is_a?(Hash) && item.keys.sort == %w[sha256 version] && item['version'].is_a?(String) &&
            !item['version'].empty? && valid_pin?(item['sha256'])
        end && toolchain['prism'].is_a?(Hash) && toolchain['prism'].keys.sort == %w[sha256 version] &&
          toolchain['prism']['version'].is_a?(String) && !toolchain['prism']['version'].empty? &&
          valid_pin?(toolchain['prism']['sha256'])
      end

      def valid_suites?(suites)
        return false unless suites.is_a?(Array) && suites.length == SUITES.length
        return false unless suites.map { |item| item.is_a?(Hash) ? item['suite'] : nil }.sort == SUITES.sort
        suites.all? do |item|
          names = item['test_names']
          item.keys.sort == %w[assertions errors exit_code failures process_exit_code runs skips suite test_names] &&
            item['exit_code'] == 0 && item['process_exit_code'] == 0 && item['runs'].is_a?(Integer) && item['runs'].positive? &&
            item['assertions'].is_a?(Integer) && item['assertions'].positive? && item['failures'] == 0 && item['errors'] == 0 &&
            item['skips'] == 0 && names.is_a?(Array) && names.length == item['runs'] && names.uniq == names &&
            names.all? { |name| name.is_a?(String) && name.match?(/\Atest_[a-zA-Z0-9_]+\z/) }
        end
      end

      def recovery_check_present?(suites)
        t54 = suites.find { |item| item['suite'] == 'test/conformance/T54_test.rb' }
        corpus = suites.find { |item| item['suite'] == 'test/soundness/mutation_corpus_test.rb' }
        receipt = suites.find { |item| item['suite'] == 'test/soundness/protected_receipt_test.rb' }
        t54 && (REQUIRED_T54_TESTS - t54.fetch('test_names')).empty? &&
          t54.fetch('test_names').include?(REQUIRED_T54_RECOVERY_TEST) && corpus &&
          (REQUIRED_CORPUS_TESTS - corpus.fetch('test_names')).empty? && receipt &&
          (REQUIRED_RECEIPT_TESTS - receipt.fetch('test_names')).empty?
      end

      def valid_mutation_summary?(summary, binding)
        ids = %w[F01 F02 F03 F04 F05 F06 F07 F08 F09 F10 F11 F12]
        return false unless summary.is_a?(Hash) && summary['status'] == 'FINITE_CONTROLS_TESTED' &&
          summary['mutation_ids'] == ids && summary['required_count'] == ids.length && summary['observed_count'] == ids.length &&
          summary['all_mutations_fired'] == true && summary['missing_ids'] == [] && summary['unexpected_ids'] == [] &&
          summary['duplicate_ids'] == false && summary['reason_mismatches'] == [] && summary['protected_replay_complete'] == false &&
          summary['surviving_mutant_ids'] == [] && summary['surviving_mutant_count'] == 0 &&
          summary['general_soundness_theorem_replayed'] == true && valid_pin?(summary['evidence_sha256']) &&
          summary.dig('general_soundness', 'status') == 'KERNEL_REPLAYED'
        cases = summary['case_checks']
        records = summary['cases']
        return false unless cases.is_a?(Array) && cases.map { |item| item.is_a?(Hash) ? item['id'] : nil } == ids &&
          cases.all? { |item| item['status'] == 'MATCHED' && item['mutation_fired'] == true } &&
          records.is_a?(Array) && records.length == ids.length
        recomputed = MutationCorpus.summarize(records)
        recomputed['status'] == 'FINITE_CONTROLS_TESTED' && recomputed['reason_mismatches'] == [] &&
          recomputed['observed_count'] == ids.length && recomputed['all_mutations_fired'] == true &&
          summary['case_checks'] == recomputed['case_checks'] &&
          summary['reason_mismatches'] == recomputed['reason_mismatches'] &&
          summary['detected_by_category'] == recomputed['detected_by_category'] &&
          summary['surviving_mutant_ids'] == recomputed['surviving_mutant_ids'] &&
          summary['surviving_mutant_count'] == recomputed['surviving_mutant_count'] &&
          summary['mutation_groups'] == recomputed['mutation_groups'] &&
          valid_general_soundness_receipt?(summary['general_soundness'], binding)
      rescue StandardError
        false
      end

      def valid_general_soundness_receipt?(receipt, binding)
        source_digest = receipt.is_a?(Hash) ? receipt['source_digest'] : nil
        source_record = binding.is_a?(Hash) && binding['source_files'].is_a?(Array) ?
          binding['source_files'].find { |item| item['path'] == SOUNDNESS_SOURCE_PATH } : nil
        axioms = receipt.is_a?(Hash) ? receipt['used_axioms'] : nil
        receipt.is_a?(Hash) && receipt['status'] == 'KERNEL_REPLAYED' &&
          receipt['theorem'] == 'RubyVow.Soundness.fullK_accept_sound' &&
          receipt['supporting_theorems'] == GENERAL_SOUNDNESS_THEOREMS &&
          receipt['generalized_parameters'] == GENERAL_SOUNDNESS_PARAMETERS &&
          receipt['expected_type_witness_replayed'] == true && receipt['trusted_reference_matches'] == true &&
          receipt['trusted_reference_digest'] == source_digest &&
          axioms.is_a?(Array) && (axioms - APPROVED_LEAN_AXIOMS).empty? && receipt['lean_valid'] == true &&
          receipt['typed_witness_replayed'] == true && receipt['axiom_audit_complete'] == true &&
          receipt['unapproved_axioms'] == [] && receipt['protected_replay_complete'] == false &&
          valid_pin?(source_digest) && source_record && source_record['sha256'] == source_digest &&
          receipt['source_path'].to_s.tr('\\', '/').end_with?(SOUNDNESS_SOURCE_PATH) &&
          receipt['typed_witness_digest'] == Digest::SHA256.hexdigest(MutationCorpus::GENERAL_SOUNDNESS_WITNESS) &&
          receipt['lean_output'].is_a?(String) && !receipt['lean_output'].empty? &&
          receipt['checker_output_digest'] == Digest::SHA256.hexdigest(receipt['lean_output'])
      end

      def parse_object(bytes, label)
        value = JSON.parse(bytes, allow_duplicate_key: false)
        raise ArgumentError, "#{label} must be a JSON object" unless value.is_a?(Hash)
        value
      end

      def valid_pin?(value)
        value.is_a?(String) && value.match?(DIGEST)
      end

      def decode_signature(value)
        raise ArgumentError, 'signature must be canonical Base64' unless value.match?(/\A[A-Za-z0-9+\/]+={0,2}\z/)
        bytes = Base64.strict_decode64(value)
        raise ArgumentError, 'signature must contain 64 bytes' unless bytes.bytesize == 64 && Base64.strict_encode64(bytes) == value
        bytes
      end

      def canonical_json(value)
        JSON.generate(canonicalize(value))
      end

      def canonicalize(value)
        case value
        when Hash then value.keys.sort.to_h { |key| [key, canonicalize(value.fetch(key))] }
        when Array then value.map { |item| canonicalize(item) }
        else value
        end
      end

      def rejected(reason, **details)
        { 'valid' => false, 'status' => 'REJECTED', 'reason_codes' => [reason],
          'protected_replay_complete' => false, 'release_promotion' => false }.merge(details.transform_keys(&:to_s))
      end
    end
  end
end
