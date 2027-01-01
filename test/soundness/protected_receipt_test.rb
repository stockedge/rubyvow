# frozen_string_literal: true

require 'minitest/autorun'
require 'base64'
require 'digest'
require 'json'
require 'open3'
require 'openssl'
require 'rbconfig'
require 'tmpdir'
require_relative '../../lib/rubyvow/soundness/protected_receipt'
require_relative '../../tools/trusted_checker_job'

class ProtectedT54ReceiptTest < Minitest::Test
  Receipt = RubyVow::Soundness::ProtectedReceipt

  def setup
    @private_key = OpenSSL::PKey.generate_key('ED25519')
    @public_bytes = @private_key.public_to_pem
    @payload = valid_payload
    @envelope_bytes = signed_envelope(@payload)
    @expected = expected_for(@envelope_bytes, @payload)
  end

  def test_valid_signed_receipt_binds_exact_commit_source_tools_and_checks
    result = Receipt.verify(envelope_bytes: @envelope_bytes, public_key_bytes: @public_bytes, expected: @expected)
    assert_equal true, result.fetch('valid'), result.inspect
    assert_equal 'T54_PROTECTED_REPLAY_VERIFIED', result.fetch('status')
    assert_equal 'a' * 40, result.dig('bindings', 'trusted_commit')
    assert_equal 12, result.fetch('mutation_count')
    assert_equal true, result.fetch('protected_replay_complete')
    assert_equal false, result.fetch('release_promotion')
  end

  def test_trusted_job_payload_builder_preserves_the_candidate_and_source_bindings
    binding = @payload.fetch('binding')
    assert RubyVowTrustedCheckerJob.valid_mutation_summary?(@payload.fetch('mutation_summary'))
    altered_summary = JSON.parse(JSON.generate(@payload.fetch('mutation_summary')))
    altered_summary.dig('detected_by_category', 'program_mutations')['detected_count'] = 1
    refute RubyVowTrustedCheckerJob.valid_mutation_summary?(altered_summary)
    trusted_inventory = { 'files' => binding.fetch('source_files'), 'file_count' => binding.fetch('source_file_count'),
      'bytes' => binding.fetch('source_bytes'), 'sha256' => binding.fetch('source_inventory_sha256') }
    tests = @payload.fetch('suites').map do |item|
      item.to_h { |key, value| [key.to_sym, value] }
    end
    payload = RubyVowTrustedCheckerJob.protected_receipt_payload(
      trusted_commit: binding.fetch('trusted_commit'), source_inventory: trusted_inventory,
      candidate_commit: binding.fetch('candidate_commit'), candidate_inventory: binding.fetch('candidate_files'),
      candidate_replay: @payload.fetch('candidate_replay'), toolchain: @payload.fetch('toolchain'),
      tests: tests, mutation_summary: @payload.fetch('mutation_summary'))
    envelope = signed_envelope(payload)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, payload))
    assert_equal true, result.fetch('valid'), result.inspect
    assert_equal binding.fetch('candidate_inventory_sha256'), result.dig('bindings', 'candidate_inventory_sha256')
  end

  def test_standalone_verifier_uses_only_external_environment_pins
    Dir.mktmpdir('rubyvow-t54-receipt-test-') do |directory|
      receipt_path = File.join(directory, 'receipt.json')
      key_path = File.join(directory, 'public.pem')
      File.binwrite(receipt_path, @envelope_bytes)
      File.binwrite(key_path, @public_bytes)
      env = {
        'RUBYVOW_T54_RECEIPT_SHA256' => @expected.fetch('receipt_sha256'),
        'RUBYVOW_T54_PUBLIC_KEY_FILE' => key_path,
        'RUBYVOW_T54_PUBLIC_KEY_SHA256' => @expected.fetch('public_key_sha256'),
        'RUBYVOW_T54_TRUSTED_COMMIT' => @expected.fetch('trusted_commit'),
        'RUBYVOW_T54_SOURCE_INVENTORY_SHA256' => @expected.fetch('source_inventory_sha256'),
        'RUBYVOW_T54_CANDIDATE_COMMIT' => @expected.fetch('candidate_commit'),
        'RUBYVOW_T54_CANDIDATE_INVENTORY_SHA256' => @expected.fetch('candidate_inventory_sha256'),
        'RUBYVOW_T54_TOOLCHAIN_SHA256' => @expected.fetch('toolchain_sha256')
      }
      stdout, stderr, status = Open3.capture3(env, RbConfig.ruby, 'tools/verify_t54_receipt.rb',
        '--receipt', receipt_path, chdir: File.expand_path('../..', __dir__))
      assert status.success?, "#{stderr}\n#{stdout}"
      result = JSON.parse(stdout)
      assert_equal 'T54_PROTECTED_REPLAY_VERIFIED', result.fetch('status')
      assert_equal false, result.fetch('release_promotion')

      no_pins = %w[
        RUBYVOW_T54_RECEIPT_SHA256 RUBYVOW_T54_PUBLIC_KEY_FILE RUBYVOW_T54_PUBLIC_KEY_SHA256
        RUBYVOW_T54_TRUSTED_COMMIT RUBYVOW_T54_SOURCE_INVENTORY_SHA256 RUBYVOW_T54_CANDIDATE_COMMIT
        RUBYVOW_T54_CANDIDATE_INVENTORY_SHA256 RUBYVOW_T54_TOOLCHAIN_SHA256
      ].to_h { |name| [name, nil] }
      _missing_out, _missing_err, missing_status = Open3.capture3(no_pins, RbConfig.ruby,
        'tools/verify_t54_receipt.rb', '--receipt', receipt_path, chdir: File.expand_path('../..', __dir__))
      refute missing_status.success?, 'verifier accepted a receipt without protected pins'
    end
  end

  def test_wrong_protected_binding_is_rejected_even_with_valid_signature
    altered = @expected.merge('trusted_commit' => 'b' * 40)
    result = Receipt.verify(envelope_bytes: @envelope_bytes, public_key_bytes: @public_bytes, expected: altered)
    assert_equal 'PROTECTED_BINDING_MISMATCH', result.fetch('reason_codes').first
    refute result.fetch('protected_replay_complete')
  end

  def test_stale_candidate_replay_or_cross_commit_receipt_is_rejected
    stale = JSON.parse(JSON.generate(@payload))
    stale['candidate_replay']['candidate_checkout'] = 'c' * 40
    envelope = signed_envelope(stale)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, stale))
    assert_equal 'CANDIDATE_REPLAY_INVALID', result.fetch('reason_codes').first

    expected = expected_for(@envelope_bytes, @payload).merge('candidate_commit' => 'd' * 40)
    result = Receipt.verify(envelope_bytes: @envelope_bytes, public_key_bytes: @public_bytes, expected: expected)
    assert_equal 'PROTECTED_BINDING_MISMATCH', result.fetch('reason_codes').first

    changed_inventory = JSON.parse(JSON.generate(@payload))
    changed_inventory['binding']['candidate_files'].first['sha256'] = 'c' * 64
    changed_inventory['binding']['candidate_inventory_sha256'] = Digest::SHA256.hexdigest(
      Receipt.canonical_json(changed_inventory['binding']['candidate_files']))
    envelope = signed_envelope(changed_inventory)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, changed_inventory))
    assert_equal 'CANDIDATE_REPLAY_INVALID', result.fetch('reason_codes').first
  end

  def test_wrong_toolchain_and_inventory_pins_are_rejected
    toolchain = JSON.parse(JSON.generate(@payload.fetch('toolchain')))
    toolchain['ruby']['sha256'] = 'f' * 64
    payload = @payload.merge('toolchain' => toolchain)
    envelope = signed_envelope(payload)
    expected = expected_for(envelope, payload).merge('toolchain_sha256' => 'e' * 64)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes, expected: expected)
    assert_equal 'PROTECTED_BINDING_MISMATCH', result.fetch('reason_codes').first

    expected = expected_for(@envelope_bytes, @payload).merge('source_inventory_sha256' => 'c' * 64)
    result = Receipt.verify(envelope_bytes: @envelope_bytes, public_key_bytes: @public_bytes, expected: expected)
    assert_equal 'PROTECTED_BINDING_MISMATCH', result.fetch('reason_codes').first

    changed_inventory = JSON.parse(JSON.generate(@payload))
    changed_inventory['binding']['source_files'].first['sha256'] = 'f' * 64
    envelope = signed_envelope(changed_inventory)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, changed_inventory))
    assert_equal 'RECEIPT_BINDING_INVALID', result.fetch('reason_codes').first
  end

  def test_changed_signature_and_receipt_or_key_bytes_are_rejected
    envelope = JSON.parse(@envelope_bytes)
    envelope['signature'] = Base64.strict_encode64('x' * 64)
    bytes = JSON.generate(envelope)
    expected = expected_for(bytes, @payload)
    result = Receipt.verify(envelope_bytes: bytes, public_key_bytes: @public_bytes, expected: expected)
    assert_equal 'RECEIPT_SIGNATURE_INVALID', result.fetch('reason_codes').first

    expected = @expected.merge('receipt_sha256' => '0' * 64)
    result = Receipt.verify(envelope_bytes: @envelope_bytes, public_key_bytes: @public_bytes, expected: expected)
    assert_equal 'RECEIPT_DIGEST_MISMATCH', result.fetch('reason_codes').first

    result = Receipt.verify(envelope_bytes: @envelope_bytes, public_key_bytes: @public_bytes + "\n", expected: @expected)
    assert_equal 'PUBLIC_KEY_DIGEST_MISMATCH', result.fetch('reason_codes').first
  end

  def test_incomplete_corpus_or_missing_recovery_test_cannot_be_attested
    summary = JSON.parse(JSON.generate(@payload.fetch('mutation_summary')))
    summary.fetch('case_checks').last['status'] = 'FAILED'
    payload = @payload.merge('mutation_summary' => summary)
    envelope = signed_envelope(payload)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, payload))
    assert_equal 'MUTATION_SUMMARY_INVALID', result.fetch('reason_codes').first

    survivor = JSON.parse(JSON.generate(@payload.fetch('mutation_summary')))
    survivor['surviving_mutant_ids'] = ['F01']
    survivor['surviving_mutant_count'] = 1
    payload = @payload.merge('mutation_summary' => survivor)
    envelope = signed_envelope(payload)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, payload))
    assert_equal 'MUTATION_SUMMARY_INVALID', result.fetch('reason_codes').first

    mismatched_checks = JSON.parse(JSON.generate(@payload.fetch('mutation_summary')))
    mismatched_checks.fetch('case_checks').first['observed_statuses'] = ['UNKNOWN']
    payload = @payload.merge('mutation_summary' => mismatched_checks)
    envelope = signed_envelope(payload)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, payload))
    assert_equal 'MUTATION_SUMMARY_INVALID', result.fetch('reason_codes').first

    suites = JSON.parse(JSON.generate(@payload.fetch('suites')))
    suites.find { |suite| suite.fetch('suite') == 'test/conformance/T54_test.rb' }['test_names'].delete(
      'test_recovery_invalidates_reverse_dependencies_then_replays_before_promotion')
    suites.find { |suite| suite.fetch('suite') == 'test/conformance/T54_test.rb' }['runs'] -= 1
    payload = @payload.merge('suites' => suites)
    envelope = signed_envelope(payload)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, payload))
    assert_equal 'RECOVERY_CHECK_MISSING', result.fetch('reason_codes').first

    groups = JSON.parse(JSON.generate(@payload.fetch('mutation_summary')))
    groups.dig('mutation_groups', 'target_code')['observed_count'] = 0
    payload = @payload.merge('mutation_summary' => groups)
    envelope = signed_envelope(payload)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, payload))
    assert_equal 'MUTATION_SUMMARY_INVALID', result.fetch('reason_codes').first
  end

  def test_general_soundness_reference_digest_is_bound_to_the_inventory
    summary = JSON.parse(JSON.generate(@payload.fetch('mutation_summary')))
    summary.dig('general_soundness')['trusted_reference_digest'] = 'b' * 64
    payload = @payload.merge('mutation_summary' => summary)
    envelope = signed_envelope(payload)
    result = Receipt.verify(envelope_bytes: envelope, public_key_bytes: @public_bytes,
      expected: expected_for(envelope, payload))
    assert_equal 'MUTATION_SUMMARY_INVALID', result.fetch('reason_codes').first
  end

  def test_duplicate_json_keys_and_missing_external_pins_fail_closed
    result = Receipt.verify(envelope_bytes: '{"schema":1,"schema":1}', public_key_bytes: @public_bytes, expected: @expected)
    assert_equal 'RECEIPT_VERIFICATION_ERROR', result.fetch('reason_codes').first
    result = Receipt.verify(envelope_bytes: @envelope_bytes, public_key_bytes: @public_bytes, expected: {})
    assert_equal 'PROTECTED_PINS_MISSING', result.fetch('reason_codes').first
  end

  private

  def expected_for(envelope_bytes, payload)
    { 'receipt_sha256' => Digest::SHA256.hexdigest(envelope_bytes),
      'public_key_sha256' => Digest::SHA256.hexdigest(@public_bytes),
      'trusted_commit' => payload.dig('binding', 'trusted_commit'),
      'candidate_commit' => payload.dig('binding', 'candidate_commit'),
      'source_inventory_sha256' => payload.dig('binding', 'source_inventory_sha256'),
      'candidate_inventory_sha256' => payload.dig('binding', 'candidate_inventory_sha256'),
      'toolchain_sha256' => Digest::SHA256.hexdigest(Receipt.canonical_json(payload.fetch('toolchain'))) }
  end

  def signed_envelope(payload)
    signature = @private_key.sign(nil, Receipt.canonical_json(payload))
    JSON.generate('schema' => Receipt::SCHEMA, 'payload' => payload,
      'signature' => Base64.strict_encode64(signature))
  end

  def valid_payload
    names = {
      'test/conformance/T48_test.rb' => %w[test_candidate_replay test_artifact_binding],
      'test/conformance/T54_test.rb' => Receipt::REQUIRED_T54_TESTS,
      'test/soundness/mutation_corpus_test.rb' => Receipt::REQUIRED_CORPUS_TESTS,
      'test/soundness/protected_receipt_test.rb' => Receipt::REQUIRED_RECEIPT_TESTS
    }
    records = RubyVow::Soundness::MutationCorpus::IDS.map do |id|
      definition = RubyVow::Soundness::MutationCorpus.case!(id)
      statuses = Array(definition[:required_statuses])
      statuses += Array(definition[:acceptable_statuses]).first(1)
      controls = Array(definition[:required_controls]).to_h { |name| [name, true] }
      RubyVow::Soundness::MutationCorpus.evidence(id, observed: 'observed', fired: true, rejected: 'rejected',
        reason_codes: Array(definition[:required_reason_codes]), statuses: statuses, controls: controls)
    end
    summary = RubyVow::Soundness::MutationCorpus.summarize(records)
    summary['general_soundness_theorem_replayed'] = true
    summary['evidence_sha256'] = 'a' * 64
    lean_output = 'test-only Lean replay output'
    trusted_source_digest = Digest::SHA256.file(File.expand_path('../../lean/RubyVow/KSemantics.lean', __dir__)).hexdigest
    summary['general_soundness'] = { 'status' => 'KERNEL_REPLAYED',
      'theorem' => 'RubyVow.Soundness.fullK_accept_sound',
      'supporting_theorems' => Receipt::GENERAL_SOUNDNESS_THEOREMS,
      'generalized_parameters' => Receipt::GENERAL_SOUNDNESS_PARAMETERS,
      'expected_type_witness_replayed' => true,
      'trusted_reference_matches' => true,
      'trusted_reference_digest' => trusted_source_digest,
      'used_axioms' => Receipt::APPROVED_LEAN_AXIOMS, 'lean_valid' => true,
      'typed_witness_replayed' => true, 'axiom_audit_complete' => true, 'unapproved_axioms' => [],
      'protected_replay_complete' => false, 'source_digest' => trusted_source_digest,
      'source_path' => '/trusted/lean/RubyVow/KSemantics.lean',
      'typed_witness_digest' => Digest::SHA256.hexdigest(RubyVow::Soundness::MutationCorpus::GENERAL_SOUNDNESS_WITNESS),
      'lean_output' => lean_output, 'checker_output_digest' => Digest::SHA256.hexdigest(lean_output) }
    source_files = [{ 'path' => Receipt::SOUNDNESS_SOURCE_PATH, 'bytes' => 12, 'sha256' => trusted_source_digest }]
    candidate_files = [{ 'path' => 'examples/verified_withdraw.rbv', 'bytes' => 12, 'sha256' => '7' * 64 }]
    source_inventory_sha = Digest::SHA256.hexdigest(Receipt.canonical_json(source_files))
    candidate_inventory_sha = Digest::SHA256.hexdigest(Receipt.canonical_json(candidate_files))
    candidate_input_manifest = [{ 'path' => 'examples/verified_withdraw.rbv', 'digest' => '7' * 64 }]
    candidate_replay = { 'status' => 'CANDIDATE_REPLAYED', 'replay_result' => 'CANDIDATE_REPLAYED',
      'translation_replay_status' => 'CANDIDATE_REPLAYED', 'candidate_proof_replay' => true,
      'complete' => true, 'promotion_eligible' => false, 'release_promotion' => false,
      'trusted_checkout' => 'a' * 40, 'candidate_checkout' => 'b' * 40,
      'candidate_inventory_digest' => candidate_inventory_sha, 'candidate_replay_digest' => '8' * 64,
      'checker_digest' => '9' * 64, 'input_manifest' => candidate_input_manifest,
      'source_manifest_digest' => Digest::SHA256.hexdigest(Receipt.canonical_json(candidate_input_manifest)) }
    {
      'schema' => 1, 'kind' => Receipt::KIND, 'status' => 'T54_CHECKS_PASSED',
      'binding' => { 'trusted_commit' => 'a' * 40, 'source_inventory_sha256' => source_inventory_sha,
        'source_file_count' => 1, 'source_bytes' => 12, 'source_files' => source_files,
        'candidate_commit' => 'b' * 40, 'candidate_inventory_sha256' => candidate_inventory_sha,
        'candidate_file_count' => 1, 'candidate_bytes' => 12, 'candidate_files' => candidate_files },
      'candidate_replay' => candidate_replay,
      'toolchain' => {
        'ruby' => { 'version' => '3.4.13', 'sha256' => '1' * 64 },
        'lean' => { 'version' => 'Lean 4.37.1', 'sha256' => '2' * 64 },
        'z3' => { 'version' => 'Z3 4.13.4', 'sha256' => '3' * 64 },
        'prism' => { 'version' => '2.1.0', 'sha256' => 'a' * 64 }
      },
      'suites' => Receipt::SUITES.map do |suite|
        tests = names.fetch(suite)
        { 'suite' => suite, 'exit_code' => 0, 'process_exit_code' => 0, 'runs' => tests.length,
          'assertions' => 10, 'failures' => 0, 'errors' => 0, 'skips' => 0, 'test_names' => tests }
      end,
      'mutation_summary' => summary
    }
  end
end
