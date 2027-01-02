# frozen_string_literal: true

require "minitest/autorun"
require "base64"
require "digest"
require "json"
require "open3"
require "openssl"
require "tmpdir"
require "stringio"
require_relative "../lib/rubyvow/acceptance"
require_relative "../lib/rubyvow/core"
require_relative "../lib/rubyvow/evidence"

class AcceptanceSummaryTest < Minitest::Test
  ProcessStatus = Struct.new(:ok) do
    def success? = ok
  end

  def test_local_suite_checkpoint_is_bound_to_source_test_and_target_mutations
    Dir.mktmpdir("rubyvow-checkpoint-binding") do |root|
      FileUtils.mkdir_p(File.join(root, "test/conformance"))
      FileUtils.mkdir_p(File.join(root, "lib/rubyvow"))
      test_path = File.join(root, "test/conformance/T01_test.rb")
      File.write(test_path, "puts 'original test'\n")
      File.write(File.join(root, "lib/rubyvow/source.rb"), "VALUE = 1\n")
      File.write(File.join(root, "Gemfile.lock"), "DEPENDENCY VERSION 1\n")
      first = RubyVow::Acceptance.checkpoint_fingerprint("t01", target: "full-spec", root: root)
      assert_equal first, RubyVow::Acceptance.checkpoint_fingerprint("t01", target: "full-spec", root: root)
      refute_equal first, RubyVow::Acceptance.checkpoint_fingerprint("t01", target: "2.0", root: root)

      checkpoint_dir = File.join(root, "checkpoints")
      result = { name: "t01", status: "TESTED", expected: 1, executed: 1, failed: 0,
        skipped: 0, exit_code: 0, output: "1 runs, 1 assertions, 0 failures, 0 errors, 0 skips" }
      RubyVow::Acceptance.write_suite_checkpoint(checkpoint_dir, "t01", first, result)
      assert_equal "t01", RubyVow::Acceptance.read_suite_checkpoint(checkpoint_dir, "t01", first)[:name]
      refute RubyVow::Acceptance.read_suite_checkpoint(checkpoint_dir, "t01", "0" * 64)

      File.write(test_path, "puts 'mutated test'\n")
      mutated_test = RubyVow::Acceptance.checkpoint_fingerprint("t01", target: "full-spec", root: root)
      refute_equal first, mutated_test
      refute RubyVow::Acceptance.read_suite_checkpoint(checkpoint_dir, "t01", mutated_test)

      File.write(File.join(root, "lib/rubyvow/source.rb"), "VALUE = 2\n")
      mutated_source = RubyVow::Acceptance.checkpoint_fingerprint("t01", target: "full-spec", root: root)
      refute_equal mutated_test, mutated_source

      File.write(File.join(root, "Gemfile.lock"), "DEPENDENCY VERSION 2\n")
      mutated_toolchain = RubyVow::Acceptance.checkpoint_fingerprint("t01", target: "full-spec", root: root)
      refute_equal mutated_source, mutated_toolchain

      original_lean = ENV["RUBYVOW_LEAN"]
      begin
        ENV["RUBYVOW_LEAN"] = "lean-checkpoint-mutant"
        changed_environment = RubyVow::Acceptance.checkpoint_fingerprint("t01", target: "full-spec", root: root)
        refute_equal mutated_toolchain, changed_environment
      ensure
        original_lean ? ENV["RUBYVOW_LEAN"] = original_lean : ENV.delete("RUBYVOW_LEAN")
      end
    end
  end

  def test_acceptance_cli_rejects_checkpoints_for_single_suite
    root = RubyVow::Acceptance.repository_root
    Dir.mktmpdir("rubyvow-checkpoint-cli") do |directory|
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, File.join(root, "bin/acceptance"),
        "--suite", "t01", "--checkpoint-dir", directory)
      assert_equal 2, status.exitstatus
      assert_match(/available only for --all runs/, JSON.parse(stdout).dig("errors", 0, "message"))
      assert_equal "", stderr
    end
  end

  def test_final_assurance_validator_rejects_resumed_report_even_if_complete_is_tampered
    summary = RubyVow::Acceptance.final_report_assurance
    report = { "complete" => true, "status" => "PROVED", "local_diagnostic_resume" => true,
      "final_report_assurance" => summary,
      "final_report_assurance_digest" => RubyVow::Acceptance.final_report_assurance_digest(summary) }
    refute RubyVow::Acceptance.validate_final_report_assurance!(report)

    report.delete("local_diagnostic_resume")
    report["suites"] = [{ "name" => "t01", "resumed" => true }]
    refute RubyVow::Acceptance.validate_final_report_assurance!(report)
  end

  def test_end_to_end_counts_only_outer_minitest_summary_after_embedded_child_output
    child_summary = "2 runs, 18 assertions, 0 failures, 0 errors, 0 skips"
    output = <<~TEXT
      nested child diagnostic:
      #{child_summary}
      another duplicate child report: #{child_summary}
      1 runs, 48 assertions, 0 failures, 0 errors, 0 skips
    TEXT
    result = RubyVow::Acceptance.summarize_outputs(
      "end-to-end",
      ["test/named/end_to_end_test.rb"],
      [[output, "", ProcessStatus.new(true)]]
    )
    assert_equal 1, result[:expected]
    assert_equal 1, result[:executed]
    assert_equal 48, result[:assertions]
    assert_equal 0, result[:failed]
    assert_equal 0, result[:skipped]
  end

  def test_zero_run_or_missing_process_cannot_be_masked_by_another_cli_test
    one_run = ["1 runs, 2 assertions, 0 failures, 0 errors, 0 skips\n", "", ProcessStatus.new(true)]
    zero_runs = ["0 runs, 0 assertions, 0 failures, 0 errors, 0 skips\n", "", ProcessStatus.new(true)]
    tests = RubyVow::Acceptance::CLI_TESTS.take(2)
    result = RubyVow::Acceptance.summarize_outputs("cli", tests, [one_run, zero_runs])
    assert_equal "REFUTED", result.fetch(:status)
    assert_equal 1, result.fetch(:failed)

    missing = RubyVow::Acceptance.summarize_outputs("cli", tests, [one_run])
    assert_equal "REFUTED", missing.fetch(:status)
    assert_equal 1, missing.fetch(:failed)
  end

  def test_cli_manifest_binds_new_direct_source_dependencies
    %w[initializer.rb build.rb frontend/source.rb analysis/source_effects.rb analysis/effect_inputs.rb analysis/yield_counts.rb analysis/contract_synthesis.rb analysis/contract_repair.rb].each do |path|
      assert_includes RubyVow::Acceptance::CLI_SHARED_SOURCES, path
    end
    assert_includes RubyVow::Acceptance::CLI_TESTS, "test/cli_contract_synthesis_test.rb"
    %w[test/analysis/contract_synthesis_test.rb test/analysis/contract_repair_test.rb].each do |path|
      assert_includes RubyVow::Acceptance::CORE_TESTS, path
    end
  end

  def test_t47_acceptance_includes_generic_service_replay_regressions
    expected = %w[
      test/conformance/T47_test.rb
      test/verification/generic_service_replay_test.rb
    ]
    assert_equal expected, RubyVow::Acceptance::T47_TESTS
    assert_equal expected, RubyVow::Acceptance.suite_test_paths("t47")
    assert_includes RubyVow::Acceptance::SUITES, "t47"
  end

  def test_all_report_contains_evidence_bound_scope_assumptions_assets_and_risks
    acceptance = RubyVow::Acceptance
    original = acceptance.method(:run_test_suite)
    acceptance.define_singleton_method(:run_test_suite) do |name|
      { name: name, status: "TESTED", expected: 1, executed: 1, unexecuted_suites: 0,
        unexecuted_tests: 0, failed: 0, skipped: 0, assertions: 1 }
    end
    output, = capture_io { assert_equal 3, acceptance.run(["--all", "--target", "2.0"]) }
    report = JSON.parse(output)
    summary = report.fetch("final_report_assurance")
    assert_equal acceptance::SUITES.sort, report.fetch("suites").map { |item| item.fetch("name") }.sort
    assert_equal acceptance::SUITES.length, report.dig("totals", "suites_expected")
    assert_equal false, summary.fetch("release_promotion")
    assert_equal %w[proof_kernel_exclusions assumptions upstream_asset_decisions remaining_risks evidence_refs release_promotion scope].sort,
      summary.keys.sort
    assert_equal %w[EXCLUDED EXCLUDED EXCLUDED], summary.fetch("proof_kernel_exclusions").map { |item| item.fetch("status") }
    assert_equal %w[ADOPTED_LIMITED REFERENCE_ONLY], summary.fetch("upstream_asset_decisions").map { |item| item.fetch("decision") }.sort
    assert_equal "415f583d81b16fcb8185e1ba1e2969c956b95342",
      summary.fetch("upstream_asset_decisions").first { |item| item.fetch("id") == "RUBYLEMMA_VERSIONED_CLI" }.fetch("upstream_revision")
    assert summary.fetch("assumptions").all? { |item| item.fetch("status") == "ASSUMED" }
    assert summary.fetch("remaining_risks").all? { |item| item.fetch("status") == "UNKNOWN" }
    summary.fetch("evidence_refs").each do |item|
      path = File.expand_path(item.fetch("path"), acceptance.repository_root)
      assert_equal item.fetch("sha256"), Digest::SHA256.file(path).hexdigest
    end
    assert_equal acceptance.final_report_assurance_digest(summary), report.fetch("final_report_assurance_digest")
  ensure
    acceptance.define_singleton_method(:run_test_suite, original) if acceptance && original
  end

  def test_evidence_replay_recomputes_final_assurance_summary_and_rejects_tampering
    acceptance = RubyVow::Acceptance
    source_inventory = acceptance.source_inventory
    summary = acceptance.final_report_assurance
    report = { "schema" => 3, "run_id" => "acceptance-summary-test", "target" => "full-spec",
      "status" => "UNKNOWN", "complete" => false, "suites" => acceptance::SUITES.map do |name|
        { "name" => name, "status" => "UNSUPPORTED", "expected" => nil, "executed" => 0,
          "unexecuted_suites" => 1, "unexecuted_tests" => nil, "failed" => 0, "skipped" => 1 }
      end,
      "source_digest" => acceptance.source_inventory_digest(source_inventory),
      "repository_manifest" => source_inventory,
      "repository_manifest_digest" => acceptance.source_inventory_digest(source_inventory),
      "plan_digest" => acceptance.plan_digest,
      "final_report_assurance" => summary,
      "final_report_assurance_digest" => acceptance.final_report_assurance_digest(summary) }
    Dir.mktmpdir("rubyvow-final-summary-replay-") do |directory|
      path = File.join(directory, "final.json")
      File.write(path, JSON.generate(report))
      stdout, = capture_io { assert_equal 3, RubyVow::Evidence.replay(["--input", path]) }
      assert_equal "REPLAY_INCOMPLETE", JSON.parse(stdout).fetch("status")

      tampered = Marshal.load(Marshal.dump(report))
      tampered.dig("final_report_assurance", "proof_kernel_exclusions", 0)["scope"] = "all Ruby source is proved"
      tampered["final_report_assurance_digest"] = acceptance.final_report_assurance_digest(tampered.fetch("final_report_assurance"))
      File.write(path, JSON.generate(tampered))
      stdout, = capture_io { assert_equal 3, RubyVow::Evidence.replay(["--input", path]) }
      rejected = JSON.parse(stdout)
      assert_equal "REJECTED", rejected.fetch("status")
      assert_equal "EVIDENCE_REJECTED", rejected.dig("errors", 0, "code")
      assert_match(/final report assurance summary mismatch/, rejected.dig("errors", 0, "message"))
    end
  end

  def test_t37_is_not_accepted_without_all_hash_pinned_artifacts
    previous = ENV["RUBYVOW_T37_ARTIFACT_DIR"]
    Dir.mktmpdir("rubyvow-empty-t37") do |directory|
      ENV["RUBYVOW_T37_ARTIFACT_DIR"] = directory
      refute RubyVow::Acceptance.supported_suite?("t37")
    end
  ensure
    previous ? ENV["RUBYVOW_T37_ARTIFACT_DIR"] = previous : ENV.delete("RUBYVOW_T37_ARTIFACT_DIR")
  end

  def test_t48_and_t54_require_independently_pinned_receipt_and_exact_checkout_inventory
    names = %w[RUBYVOW_T54_RECEIPT_FILE RUBYVOW_T54_PUBLIC_KEY_FILE RUBYVOW_T54_RECEIPT_SHA256
      RUBYVOW_T54_PUBLIC_KEY_SHA256 RUBYVOW_T54_TRUSTED_COMMIT RUBYVOW_T54_SOURCE_INVENTORY_SHA256
      RUBYVOW_T54_CANDIDATE_COMMIT RUBYVOW_T54_CANDIDATE_INVENTORY_SHA256 RUBYVOW_T54_TOOLCHAIN_SHA256]
    previous = names.to_h { |name| [name, ENV[name]] }
    names.each { |name| ENV.delete(name) }
    refute RubyVow::Acceptance.supported_suite?("t48")
    refute RubyVow::Acceptance.supported_suite?("t54")
    assert_match(/independently pinned protected receipt/, RubyVow::Acceptance.unsupported_suite_reason("t48"))
  ensure
    previous&.each { |name, value| value ? ENV[name] = value : ENV.delete(name) }
  end

  def test_t40_requires_its_own_externally_pinned_installed_gem_receipt
    names = %w[RUBYVOW_T40_RECEIPT_FILE RUBYVOW_T40_PUBLIC_KEY_FILE RUBYVOW_T40_RECEIPT_SHA256
      RUBYVOW_T40_PUBLIC_KEY_SHA256 RUBYVOW_T40_TRUSTED_COMMIT RUBYVOW_T40_CANDIDATE_COMMIT
      RUBYVOW_T40_SOURCE_INVENTORY_SHA256 RUBYVOW_T40_CANDIDATE_INVENTORY_SHA256 RUBYVOW_T40_TOOLCHAIN_SHA256]
    previous = names.to_h { |name| [name, ENV[name]] }
    names.each { |name| ENV.delete(name) }
    refute RubyVow::Acceptance.supported_suite?("t40")
    assert_match(/T40 installed-gem receipt/, RubyVow::Acceptance.unsupported_suite_reason("t40"))
  ensure
    previous&.each { |name, value| value ? ENV[name] = value : ENV.delete(name) }
  end

  def test_t40_receipt_coverage_requires_every_named_installed_gem_test_without_skips
    runs = RubyVow::Acceptance::T40_TEST_NAMES.map do |path, names|
      { "path" => path, "test_names" => names, "runs" => names.length, "assertions" => names.length,
        "exit_code" => 0, "failures" => 0, "errors" => 0, "skips" => 0 }
    end
    assert RubyVow::Acceptance.valid_t40_suite_runs?(runs)
    refute RubyVow::Acceptance.valid_t40_suite_runs?(runs[0...-1])
    skipped = Marshal.load(Marshal.dump(runs))
    skipped.first["skips"] = 1
    refute RubyVow::Acceptance.valid_t40_suite_runs?(skipped)
    duplicate = Marshal.load(Marshal.dump(runs))
    duplicate[1]["path"] = duplicate[0]["path"]
    refute RubyVow::Acceptance.valid_t40_suite_runs?(duplicate)
  end

  def test_t48_t54_acceptance_requires_valid_signed_receipt_exact_inventory_and_pins
    with_signed_t54_receipt do |payload, private_key, public_bytes, receipt_path, key_path|
      configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      assert RubyVow::Acceptance.supported_suite?("t48")
      assert RubyVow::Acceptance.supported_suite?("t54")

      ENV["RUBYVOW_T54_TRUSTED_COMMIT"] = "c" * 40
      refute RubyVow::Acceptance.supported_suite?("t48"), "a different trusted commit must reject"
      configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      ENV["RUBYVOW_T54_CANDIDATE_COMMIT"] = "c" * 40
      refute RubyVow::Acceptance.supported_suite?("t48"), "candidate commit must match checkout HEAD"
      configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      wrong_head = Marshal.load(Marshal.dump(payload))
      wrong_head.dig("binding")["candidate_commit"] = "c" * 40
      wrong_head.dig("candidate_replay")["candidate_checkout"] = "c" * 40
      configure_t54_receipt(wrong_head, private_key, public_bytes, receipt_path, key_path)
      refute RubyVow::Acceptance.supported_suite?("t48"), "a correctly signed receipt for another HEAD must reject"
      configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      ENV["RUBYVOW_T54_TOOLCHAIN_SHA256"] = "e" * 64
      refute RubyVow::Acceptance.supported_suite?("t54"), "a different toolchain pin must reject"
      configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)

      missing_coverage = Marshal.load(Marshal.dump(payload))
      missing_coverage["suites"].reject! { |suite| suite["suite"] == "test/conformance/T48_test.rb" }
      write_signed_receipt(missing_coverage, private_key, receipt_path)
      ENV["RUBYVOW_T54_RECEIPT_SHA256"] = Digest::SHA256.file(receipt_path).hexdigest
      refute RubyVow::Acceptance.supported_suite?("t48"), "a validly signed receipt with missing T48 coverage must reject"

      write_signed_receipt(payload, private_key, receipt_path)
      configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      wrong_key = OpenSSL::PKey.generate_key("ED25519").public_to_pem
      File.binwrite(key_path, wrong_key)
      refute RubyVow::Acceptance.supported_suite?("t48"), "a key whose bytes do not match the external pin must reject"
    end
  ensure
    clear_receipt_environment("T54")
  end

  def test_t48_and_t54_verify_and_parse_one_receipt_byte_snapshot
    with_signed_t54_receipt do |payload, private_key, public_bytes, receipt_path, key_path|
      configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      verifier = RubyVow::Soundness::ProtectedReceipt
      original_verify = verifier.method(:verify)
      verifier.define_singleton_method(:verify) do |**arguments|
        result = original_verify.call(**arguments)
        File.binwrite(receipt_path, "tampered after verifier snapshot")
        result
      end
      assert RubyVow::Acceptance.supported_suite?("t48"),
        "suite selection must parse the same bytes already signature-verified"
    ensure
      verifier.define_singleton_method(:verify, original_verify) if verifier && original_verify
    end
  ensure
    clear_receipt_environment("T54")
  end

  def test_gitless_replay_inventory_is_content_bound_and_rejects_symlinks
    Dir.mktmpdir("rubyvow-gitless-inventory-") do |root|
      File.write(File.join(root, "tracked.rb"), "VALUE = 1\n")
      Dir.mkdir(File.join(root, "nested"))
      File.write(File.join(root, "nested", "fixture.json"), "{}\n")
      inventory = RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: "a" * 40)
      assert_equal %w[nested/fixture.json tracked.rb], inventory.map { |item| item.fetch("path") }
      assert_equal 2, inventory.length
      assert_equal Digest::SHA256.file(File.join(root, "tracked.rb")).hexdigest, inventory.last.fetch("sha256")
      Dir.mkdir(File.join(root, "artifacts"))
      File.write(File.join(root, "artifacts", "final.json"), "generated report\n")
      Dir.mkdir(File.join(root, "work"))
      Dir.mkdir(File.join(root, "work", "rubyvow-t37-gem-home"))
      File.write(File.join(root, "work", "rubyvow-t37-gem-home", "gem.rb"), "generated install\n")
      Dir.mkdir(File.join(root, "work", "rubyvow-t54-recovery-test"))
      File.write(File.join(root, "work", "rubyvow-t54-recovery-test", "capture.json"), "scratch recovery\n")
      File.write(File.join(root, "ignored.tmp"), "temporary\n")
      with_artifacts = RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: "a" * 40)
      assert_equal Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(inventory)),
        Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(with_artifacts)),
        "known generated artifacts must not invalidate a clean content replay"
      File.write(File.join(root, "untracked.txt"), "extra\n")
      expanded = RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: "a" * 40)
      refute_equal Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(inventory)),
        Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(expanded)),
        "a git-less snapshot still has to match the complete signed file inventory"
    end
  end

  def test_gitless_signed_replay_accepts_only_exact_receipt_file_inventory
    Dir.mktmpdir("rubyvow-gitless-checkout-") do |checkout|
      FileUtils.mkdir_p(File.join(checkout, "examples"))
      FileUtils.mkdir_p(File.join(checkout, "test", "conformance"))
      File.write(File.join(checkout, "examples", "verified_withdraw.rbv"), "verified source fixture\n")
      File.write(File.join(checkout, "test", "conformance", "T48_test.rb"), "trusted replay suite fixture\n")
      File.write(File.join(checkout, "test", "conformance", "T54_test.rb"), "trusted soundness suite fixture\n")
      refute File.exist?(File.join(checkout, ".git"))

      original_root = RubyVow::Acceptance.method(:repository_root)
      RubyVow::Acceptance.define_singleton_method(:repository_root) { checkout }
      Dir.mktmpdir("rubyvow-gitless-receipt-") do |receipt_directory|
        key = OpenSSL::PKey.generate_key("ED25519")
        public_bytes = key.public_to_pem
        payload = acceptance_t54_payload(root: checkout, candidate_commit: "b" * 40)
        receipt_path = File.join(receipt_directory, "receipt.json")
        key_path = File.join(receipt_directory, "public.pem")
        write_signed_receipt(payload, key, receipt_path)
        File.binwrite(key_path, public_bytes)
        configure_t54_pins(payload, public_bytes, receipt_path, key_path)
        FileUtils.mkdir_p(File.join(checkout, "artifacts"))
        File.write(File.join(checkout, "artifacts", "previous-final.json"), "previous test output\n")
        FileUtils.mkdir_p(File.join(checkout, "work", "rubyvow-t37-gem-home"))
        File.write(File.join(checkout, "work", "rubyvow-t37-gem-home", "installed.gem"), "ignored test output\n")
        FileUtils.mkdir_p(File.join(checkout, "work", "rubyvow-t54-recovery-test"))
        File.write(File.join(checkout, "work", "rubyvow-t54-recovery-test", "capture.json"), "scratch recovery\n")
        File.write(File.join(checkout, "test", "conformance", "T48.evidence.json"), "generated suite evidence\n")
        File.write(File.join(checkout, "temporary.tmp"), "ignored temporary\n")
        assert RubyVow::Acceptance.supported_suite?("t48")

        FileUtils.mkdir_p(File.join(checkout, "lib"))
        File.write(File.join(checkout, "lib", "injected.rb"), "EXTRA = true\n")
        refute RubyVow::Acceptance.supported_suite?("t48"),
          "a Git-less replay must reject a file absent from the signed candidate inventory"
      end
    ensure
      RubyVow::Acceptance.define_singleton_method(:repository_root, original_root) if original_root
      clear_receipt_environment("T54")
    end
  end

  def test_git_checkout_allows_generated_ignored_artifacts_but_rejects_untracked_source
    Dir.mktmpdir("rubyvow-git-candidate-") do |root|
      create_candidate_checkout(root)
      head = acceptance_head(root)
      baseline = RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: head)
      FileUtils.mkdir_p(File.join(root, "artifacts"))
      File.write(File.join(root, "artifacts", "final.json"), "generated report\n")
      FileUtils.mkdir_p(File.join(root, "work", "rubyvow-t37-gem-home"))
      File.write(File.join(root, "work", "rubyvow-t37-gem-home", "installed.gem"), "generated package\n")
      assert_equal baseline, RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: head)
      File.write(File.join(root, "lib", "injected.rb"), "INJECTED = true\n")
      assert_raises(ArgumentError) do
        RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: head)
      end
      assert_raises(ArgumentError) do
        RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: "a" * 40)
      end
    end
  end

  def test_t40_acceptance_requires_signed_scenario_coverage_and_all_external_bindings
    with_t40_signed_receipt do |payload, private_key, public_bytes, receipt_path, key_path|
      configure_t40_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      assert RubyVow::Acceptance.supported_suite?("t40")

      %w[RUBYVOW_T40_TRUSTED_COMMIT RUBYVOW_T40_CANDIDATE_COMMIT RUBYVOW_T40_SOURCE_INVENTORY_SHA256
        RUBYVOW_T40_TOOLCHAIN_SHA256 RUBYVOW_T40_CANDIDATE_INVENTORY_SHA256].each do |name|
        original = ENV.fetch(name)
        ENV[name] = original == "a" * 64 ? "b" * 64 : "a" * 64
        refute RubyVow::Acceptance.supported_suite?("t40"), "#{name} mismatch must reject"
        configure_t40_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      end

      wrong_head = Marshal.load(Marshal.dump(payload))
      wrong_head["candidate_commit"] = "e" * 40
      configure_t40_receipt(wrong_head, private_key, public_bytes, receipt_path, key_path)
      refute RubyVow::Acceptance.supported_suite?("t40"), "a correctly signed receipt for another HEAD must reject"
      configure_t40_receipt(payload, private_key, public_bytes, receipt_path, key_path)

      missing_child = Marshal.load(Marshal.dump(payload))
      missing_child.fetch("scenario_receipts").delete("B_concurrency")
      write_signed_receipt(missing_child, private_key, receipt_path)
      ENV["RUBYVOW_T40_RECEIPT_SHA256"] = Digest::SHA256.file(receipt_path).hexdigest
      refute RubyVow::Acceptance.supported_suite?("t40"), "missing scenario evidence must reject"

      altered_coverage = Marshal.load(Marshal.dump(payload))
      altered_coverage.fetch("suite_runs").first.fetch("test_names").clear
      write_signed_receipt(altered_coverage, private_key, receipt_path)
      ENV["RUBYVOW_T40_RECEIPT_SHA256"] = Digest::SHA256.file(receipt_path).hexdigest
      refute RubyVow::Acceptance.supported_suite?("t40"), "altered run coverage must reject"

      configure_t40_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      File.binwrite(receipt_path, File.binread(receipt_path).sub("T40_CHECKS_PASSED", "T40_CHECKS_FAILED"))
      refute RubyVow::Acceptance.supported_suite?("t40"), "receipt tampering must reject"

      configure_t40_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      File.binwrite(key_path, OpenSSL::PKey.generate_key("ED25519").public_to_pem)
      refute RubyVow::Acceptance.supported_suite?("t40"), "a public key that differs from its external pin must reject"
    end
  ensure
    clear_receipt_environment("T40")
  end

  def test_t40_receipt_rejects_stale_or_omitted_candidate_inventory_files
    with_t40_signed_receipt do |payload, private_key, public_bytes, receipt_path, key_path, candidate_root|
      configure_t40_receipt(payload, private_key, public_bytes, receipt_path, key_path)
      assert RubyVow::Acceptance.supported_suite?("t40")

      source = File.join(candidate_root, "lib", "fixture.rb")
      original = File.binread(source)
      File.binwrite(source, original + "# changed after the signed inventory\n")
      refute RubyVow::Acceptance.supported_suite?("t40"),
        "a receipt must reject when a candidate source digest is stale"

      File.binwrite(source, original)
      File.delete(source)
      refute RubyVow::Acceptance.supported_suite?("t40"),
        "a receipt must reject when an inventoried candidate file is omitted"
    end
  ensure
    clear_receipt_environment("T40")
  end

  def test_t35_runs_the_bridge_matrix_and_requires_its_kernel_sources
    expected_tests = %w[
      test/conformance/T35_test.rb
      test/verification/prism_bridge_test.rb
      test/verification/t35_bridge_matrix_test.rb
      test/named/full_k_proof_test.rb
      test/lean/k_semantics_totality_test.rb
    ]
    expected_sources = %w[lean/RubyVow/KSemantics.lean lean/RubyVow/PrismBridge.lean]
    assert_equal expected_tests, RubyVow::Acceptance::T35_TESTS
    assert_equal expected_sources, RubyVow::Acceptance::T35_LEAN_SOURCES
    assert_equal(expected_tests + expected_sources, RubyVow::Acceptance.t35_components)

    root = File.expand_path("..", __dir__)
    assert RubyVow::Acceptance.t35_components_available?(root: root)
    status = ProcessStatus.new(true)
    outputs = expected_tests.map { ["1 runs, 1 assertions, 0 failures, 0 errors, 0 skips\n", "", status] }
    result = RubyVow::Acceptance.summarize_outputs("t35", expected_tests, outputs)
    source_root = File.join(root, "lib/rubyvow")
    shared_sources = Dir[File.join(source_root, "**/*.rb")].map do |path|
      "lib/rubyvow/#{path.delete_prefix(source_root + File::SEPARATOR)}"
    end
    fixtures = Dir[File.join(root, "test/conformance/fixtures/T35*")].map do |path|
      path.delete_prefix(root + File::SEPARATOR)
    end
    fixtures.concat(Dir[File.join(root, "test/fixtures/**/*")].select { |path| File.file?(path) }.map do |path|
      path.delete_prefix(root + File::SEPARATOR)
    end)
    manifest = (expected_tests + expected_sources + shared_sources + fixtures + ["upstream.lock.json"]).sort.map do |path|
      "#{path}:#{Digest::SHA256.file(File.join(root, path)).hexdigest}"
    end.join("\n")
    assert_equal Digest::SHA256.hexdigest(manifest), result[:test_manifest_digest]

    Dir.mktmpdir("rubyvow-incomplete-t35") do |directory|
      expected_tests.each do |path|
        destination = File.join(directory, path)
        FileUtils.mkdir_p(File.dirname(destination))
        File.write(destination, "")
      end
      refute RubyVow::Acceptance.t35_components_available?(root: directory),
        "missing Lean bridge sources must keep T35 unsupported"
    end
  end

  def test_rv37_rv38_gates_run_dedicated_lean_replays_and_bind_their_sources
    assert_equal %w[test/conformance/T49_test.rb test/lean/acceptance_soundness_test.rb], RubyVow::Acceptance::T49_TESTS
    assert_equal %w[test/conformance/T50_test.rb test/verification/typed_totality_test.rb
      test/lean/k_semantics_totality_test.rb], RubyVow::Acceptance::T50_TESTS
    assert_includes RubyVow::Acceptance::T49_LEAN_SOURCES, "lean/RubyVow/AcceptanceSoundness.lean"
    assert_includes RubyVow::Acceptance::T49_LEAN_SOURCES, "lean/RubyVow/ValueContractSoundness.lean"
    assert_equal ["lean/RubyVow/KSemantics.lean"], RubyVow::Acceptance::T50_LEAN_SOURCES
    assert_equal "t49", RubyVow::Acceptance.canonical_suite_name("v37")
    assert_equal "t50", RubyVow::Acceptance.canonical_suite_name("v38")
    refute_includes RubyVow::Acceptance::SUITES, "v37"
    refute_includes RubyVow::Acceptance::SUITES, "v38"
    %w[t49 v37 t50 v38].each { |name| assert RubyVow::Acceptance.supported_suite?(name), name }
    assert_includes RubyVow::Acceptance.base_suite_tests("proofs"), "test/lean/acceptance_soundness_test.rb"
    assert_includes RubyVow::Acceptance.base_suite_tests("proofs"), "test/lean/k_semantics_totality_test.rb"
    assert_includes RubyVow::Acceptance.base_suite_tests("proofs"), "test/verification/typed_totality_test.rb"

    status = ProcessStatus.new(true)
    expected_runs = { "t49" => 2, "v37" => 2, "t50" => 3, "v38" => 3 }
    expected_runs.each do |name, count|
      tests = name.match?(/\A(?:t49|v37)\z/) ? RubyVow::Acceptance::T49_TESTS : RubyVow::Acceptance::T50_TESTS
      outputs = tests.map { ["1 runs, 3 assertions, 0 failures, 0 errors, 0 skips\n", "", status] }
      result = RubyVow::Acceptance.summarize_outputs(name, tests, outputs)
      assert_equal count, result.fetch(:expected), name
      assert_equal count, result.fetch(:executed), name
      assert_equal count * 3, result.fetch(:assertions), name
      assert_equal "TESTED", result.fetch(:status), name
      refute_empty result.fetch(:test_manifest_digest), name
    end

    Dir.mktmpdir("rubyvow-incomplete-rv37") do |directory|
      refute RubyVow::Acceptance.task_components_available?(RubyVow::Acceptance::T49_TESTS,
        RubyVow::Acceptance::T49_LEAN_SOURCES, root: directory)
    end
  end

  def test_runtime_ownership_and_linear_regressions_are_registered_for_acceptance_and_replay
    expected = {
      "concurrency" => %w[test/named/concurrency_test.rb test/runtime/concurrency_model_test.rb test/runtime/scheduler_replay_test.rb test/runtime/ractor_ownership_test.rb],
      "linear" => %w[test/named/linear_test.rb],
      "ownership" => %w[test/named/ownership_test.rb test/conformance/T29_exception_unwinding_regression_test.rb],
      "lsp" => %w[test/named/lsp_test.rb test/lsp_adjudication_test.rb]
    }
    nested = {
      "concurrency" => %w[test/conformance/T34_test.rb test/integration/rv22_concurrency_integration_test.rb],
      "linear" => %w[test/conformance/T42_test.rb],
      "ownership" => %w[test/conformance/T29_test.rb],
      "lsp" => []
    }
    %w[lib/rubyvow/build.rb lib/rubyvow/runtime/concurrency_model.rb lib/rubyvow/runtime/scheduler_replay.rb lib/rubyvow/runtime/ractor_ownership.rb
       lib/rubyvow/runtime/linear_resources.rb lib/rubyvow/analysis/linear_resources.rb].each do |path|
      assert_includes RubyVow::Core::CHECKER_FILES, path
    end
    assert_match(/\A[0-9a-f]{64}\z/, RubyVow::Core.checker_digest_for(root: RubyVow::Acceptance.repository_root))
    expected.each do |name, paths|
      assert_equal paths, RubyVow::Acceptance.named_suite_tests(name)
      assert_equal paths + nested.fetch(name), RubyVow::Acceptance.named_suite_replay_tests(name)
      assert RubyVow::Acceptance.supported_suite?(name), name
      outputs = paths.map { ["1 runs, 1 assertions, 0 failures, 0 errors, 0 skips\n", "", ProcessStatus.new(true)] }
      first = RubyVow::Acceptance.summarize_outputs(name, paths, outputs)
      replay = RubyVow::Acceptance.summarize_outputs(name, paths, outputs)
      assert_equal "TESTED", first.fetch(:status), name
      assert_equal "TESTED", replay.fetch(:status), name
      assert_equal paths.length, first.fetch(:command).split(" && ").length, name
      assert_includes first.fetch(:command), "test/conformance/T29_exception_unwinding_regression_test.rb" if name == "ownership"
      assert_equal first.fetch(:expected), replay.fetch(:expected), name
      assert_equal first.fetch(:test_manifest_digest), replay.fetch(:test_manifest_digest), name
      assert_equal first.fetch(:evidence_digest), replay.fetch(:evidence_digest), name
      assert_equal first.fetch(:execution_log_digest), replay.fetch(:execution_log_digest), name
    end
  end

  def test_cli_and_core_regressions_are_registered_and_missing_tests_fail_closed
    assert_equal %w[
      test/cli_boundary_test.rb
      test/cli_backend_test.rb
      test/cli_source_effects_test.rb
      test/cli_integer_effects_test.rb
      test/effect_row_cli_test.rb
      test/init_cli_test.rb
      test/plan_validation_test.rb
      test/cli_contract_synthesis_test.rb
      test/verification/rv39_solver_conflict_test.rb
      test/cli_infer_test.rb
    ], RubyVow::Acceptance::CLI_TESTS
    assert_equal %w[
      test/core_test.rb
      test/build_test.rb
      test/conformance/T02_build_duplicates_test.rb
      test/build_effect_rows_test.rb
      test/analysis/types_test.rb
      test/analysis/contract_synthesis_test.rb
      test/analysis/property_cli_test.rb
      test/analysis/contract_repair_test.rb
      test/frontend_lexical_preservation_test.rb
      test/verification/rv01_sidecar_resolution_test.rb
      test/frontend_effect_rows_test.rb
      test/analysis/source_effect_soundness_test.rb
      test/analysis/effect_row_override_test.rb
      test/analysis/yield_counts_test.rb
      test/analysis/yield_runtime_comparison_test.rb
      test/analysis/override_checker_test.rb
      test/checker_digest_test.rb
    ], RubyVow::Acceptance::CORE_TESTS
    assert RubyVow::Acceptance.supported_suite?("cli")
    assert RubyVow::Acceptance.supported_suite?("core")
    Dir.mktmpdir("rubyvow-missing-suite-test") do |root|
      FileUtils.mkdir_p(File.join(root, "test"))
      RubyVow::Acceptance::CORE_TESTS.each do |path|
        destination = File.join(root, path)
        FileUtils.mkdir_p(File.dirname(destination))
        File.write(destination, "")
      end
      assert RubyVow::Acceptance.suite_test_files_available?(RubyVow::Acceptance::CORE_TESTS, root: root)
      File.delete(File.join(root, "test/checker_digest_test.rb"))
      refute RubyVow::Acceptance.suite_test_files_available?(RubyVow::Acceptance::CORE_TESTS, root: root)
    end
  end

  def test_t37_preflight_requires_pinned_lock_artifacts_and_isolated_gem_home
    prior_artifacts = ENV["RUBYVOW_T37_ARTIFACT_DIR"]
    prior_home = ENV["RUBYVOW_T37_GEM_HOME"]
    Dir.mktmpdir("rubyvow-t37-preflight") do |dir|
      artifact_dir = File.join(dir, "artifacts")
      gem_home = File.join(dir, "gem-home")
      Dir.mkdir(artifact_dir)
      Dir.mkdir(gem_home)
      ENV["RUBYVOW_T37_ARTIFACT_DIR"] = artifact_dir
      ENV["RUBYVOW_T37_GEM_HOME"] = gem_home
      refute RubyVow::Acceptance.t37_artifacts_available?

      lock = JSON.parse(File.read(File.expand_path("../test/fixtures/spec_packages/t37_runtime_lock.json", __dir__)))
      lock.fetch("packages").each do |package|
        File.write(File.join(artifact_dir, package.fetch("artifact")), "pinned")
      end
      refute RubyVow::Acceptance.t37_artifacts_available?, "unverified artifact bytes must not satisfy T37 preflight"
    end
  ensure
    ENV["RUBYVOW_T37_ARTIFACT_DIR"] = prior_artifacts
    ENV["RUBYVOW_T37_GEM_HOME"] = prior_home
  end

  private

  def with_signed_t54_receipt
    Dir.mktmpdir("rubyvow-acceptance-t54-outer-") do |directory|
      key = OpenSSL::PKey.generate_key("ED25519")
      public_bytes = key.public_to_pem
      candidate_root = File.join(directory, "checkout")
      create_candidate_checkout(candidate_root)
      original_root = RubyVow::Acceptance.method(:repository_root)
      RubyVow::Acceptance.define_singleton_method(:repository_root) { candidate_root }
      payload = acceptance_t54_payload(root: candidate_root)
      receipt_path = File.join(directory, "receipt.json")
      key_path = File.join(directory, "public.pem")
      File.binwrite(key_path, public_bytes)
      write_signed_receipt(payload, key, receipt_path)
      yield payload, key, public_bytes, receipt_path, key_path
    ensure
      RubyVow::Acceptance.define_singleton_method(:repository_root, original_root) if original_root
    end
  end

  def acceptance_t54_payload(root: RubyVow::Acceptance.repository_root, candidate_commit: acceptance_head)
    receipt = RubyVow::Soundness::ProtectedReceipt
    names = {
      "test/conformance/T48_test.rb" => %w[test_candidate_replay test_artifact_binding],
      "test/conformance/T54_test.rb" => receipt::REQUIRED_T54_TESTS,
      "test/soundness/mutation_corpus_test.rb" => receipt::REQUIRED_CORPUS_TESTS,
      "test/soundness/protected_receipt_test.rb" => receipt::REQUIRED_RECEIPT_TESTS
    }
    records = RubyVow::Soundness::MutationCorpus::IDS.map do |id|
      definition = RubyVow::Soundness::MutationCorpus.case!(id)
      statuses = Array(definition[:required_statuses]) + Array(definition[:acceptable_statuses]).first(1)
      controls = Array(definition[:required_controls]).to_h { |name| [name, true] }
      RubyVow::Soundness::MutationCorpus.evidence(id, observed: "observed", fired: true,
        rejected: "rejected", reason_codes: Array(definition[:required_reason_codes]), statuses: statuses, controls: controls)
    end
    summary = RubyVow::Soundness::MutationCorpus.summarize(records)
    summary["general_soundness_theorem_replayed"] = true
    summary["evidence_sha256"] = "a" * 64
    lean_output = "test-only kernel replay fixture"
    source_digest = Digest::SHA256.file(File.expand_path("../lean/RubyVow/KSemantics.lean", __dir__)).hexdigest
    summary["general_soundness"] = {
      "status" => "KERNEL_REPLAYED", "theorem" => "RubyVow.Soundness.fullK_accept_sound",
      "supporting_theorems" => receipt::GENERAL_SOUNDNESS_THEOREMS,
      "generalized_parameters" => receipt::GENERAL_SOUNDNESS_PARAMETERS,
      "expected_type_witness_replayed" => true,
      "trusted_reference_matches" => true,
      "trusted_reference_digest" => source_digest,
      "used_axioms" => receipt::APPROVED_LEAN_AXIOMS, "lean_valid" => true,
      "typed_witness_replayed" => true, "axiom_audit_complete" => true, "unapproved_axioms" => [],
      "protected_replay_complete" => false, "source_digest" => source_digest,
      "source_path" => "/trusted/#{receipt::SOUNDNESS_SOURCE_PATH}",
      "typed_witness_digest" => Digest::SHA256.hexdigest(RubyVow::Soundness::MutationCorpus::GENERAL_SOUNDNESS_WITNESS),
      "lean_output" => lean_output, "checker_output_digest" => Digest::SHA256.hexdigest(lean_output)
    }
    source_files = [{ "path" => receipt::SOUNDNESS_SOURCE_PATH, "bytes" => File.size(File.expand_path("../lean/RubyVow/KSemantics.lean", __dir__)), "sha256" => source_digest }]
    candidate_files = RubyVow::Acceptance.protected_candidate_inventory(root, expected_commit: candidate_commit)
    candidate_digest = Digest::SHA256.hexdigest(receipt.canonical_json(candidate_files))
    candidate_example = candidate_files.find { |item| item.fetch("path") == "examples/verified_withdraw.rbv" }
    raise "candidate example missing from fixture inventory" unless candidate_example
    input_manifest = [{ "path" => candidate_example.fetch("path"), "digest" => candidate_example.fetch("sha256") }]
    toolchain = {
      "ruby" => { "version" => RUBY_DESCRIPTION, "sha256" => "1" * 64 },
      "lean" => { "version" => "Lean test fixture", "sha256" => "2" * 64 },
      "z3" => { "version" => "Z3 test fixture", "sha256" => "3" * 64 },
      "prism" => { "version" => "test fixture", "sha256" => "4" * 64 }
    }
    {
      "schema" => 1, "kind" => receipt::KIND, "status" => "T54_CHECKS_PASSED",
      "binding" => { "trusted_commit" => "a" * 40, "source_inventory_sha256" => Digest::SHA256.hexdigest(receipt.canonical_json(source_files)),
        "source_file_count" => source_files.length, "source_bytes" => source_files.sum { |item| item.fetch("bytes") },
        "source_files" => source_files, "candidate_commit" => candidate_commit,
        "candidate_inventory_sha256" => candidate_digest, "candidate_file_count" => candidate_files.length,
        "candidate_bytes" => candidate_files.sum { |item| item.fetch("bytes") }, "candidate_files" => candidate_files },
      "candidate_replay" => { "status" => "CANDIDATE_REPLAYED", "replay_result" => "CANDIDATE_REPLAYED",
        "translation_replay_status" => "CANDIDATE_REPLAYED", "candidate_proof_replay" => true,
        "complete" => true, "promotion_eligible" => false, "release_promotion" => false,
        "trusted_checkout" => "a" * 40, "candidate_checkout" => candidate_commit,
        "candidate_inventory_digest" => candidate_digest, "candidate_replay_digest" => "5" * 64,
        "checker_digest" => "6" * 64, "input_manifest" => input_manifest,
        "source_manifest_digest" => Digest::SHA256.hexdigest(receipt.canonical_json(input_manifest)) },
      "toolchain" => toolchain,
      "suites" => receipt::SUITES.map do |suite|
        tests = names.fetch(suite)
        { "suite" => suite, "exit_code" => 0, "process_exit_code" => 0, "runs" => tests.length,
          "assertions" => [tests.length, 1].max, "failures" => 0, "errors" => 0, "skips" => 0, "test_names" => tests }
      end,
      "mutation_summary" => summary
    }
  end

  def configure_t54_receipt(payload, private_key, public_bytes, receipt_path, key_path)
    write_signed_receipt(payload, private_key, receipt_path)
    File.binwrite(key_path, public_bytes)
    configure_t54_pins(payload, public_bytes, receipt_path, key_path)
  end

  def configure_t54_pins(payload, public_bytes, receipt_path, key_path)
    binding = payload.fetch("binding")
    toolchain_digest = Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(payload.fetch("toolchain")))
    {
      "RUBYVOW_T54_RECEIPT_FILE" => receipt_path,
      "RUBYVOW_T54_PUBLIC_KEY_FILE" => key_path,
      "RUBYVOW_T54_RECEIPT_SHA256" => Digest::SHA256.file(receipt_path).hexdigest,
      "RUBYVOW_T54_PUBLIC_KEY_SHA256" => Digest::SHA256.hexdigest(public_bytes),
      "RUBYVOW_T54_TRUSTED_COMMIT" => binding.fetch("trusted_commit"),
      "RUBYVOW_T54_SOURCE_INVENTORY_SHA256" => binding.fetch("source_inventory_sha256"),
      "RUBYVOW_T54_CANDIDATE_COMMIT" => binding.fetch("candidate_commit"),
      "RUBYVOW_T54_CANDIDATE_INVENTORY_SHA256" => binding.fetch("candidate_inventory_sha256"),
      "RUBYVOW_T54_TOOLCHAIN_SHA256" => toolchain_digest
    }.each { |name, value| ENV[name] = value }
  end

  def with_t40_signed_receipt
    Dir.mktmpdir("rubyvow-acceptance-t40-outer-") do |directory|
      key = OpenSSL::PKey.generate_key("ED25519")
      public_bytes = key.public_to_pem
      candidate_root = File.join(directory, "checkout")
      create_candidate_checkout(candidate_root)
      original_root = RubyVow::Acceptance.method(:repository_root)
      RubyVow::Acceptance.define_singleton_method(:repository_root) { candidate_root }
      files = RubyVow::Acceptance.protected_candidate_inventory(candidate_root)
      candidate_digest = Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(files))
      candidate_commit = acceptance_head
      payload = {
        "schema" => 1, "kind" => "rubyvow.t40.protected-installed-gem", "status" => "T40_CHECKS_PASSED",
        "trusted_commit" => "a" * 40, "candidate_commit" => candidate_commit,
        "source_inventory_sha256" => "c" * 64, "candidate_inventory_sha256" => candidate_digest,
        "toolchain_sha256" => "d" * 64,
        "suite_runs" => RubyVow::Acceptance::T40_TEST_NAMES.map do |path, names|
          { "path" => path, "test_names" => names, "runs" => names.length, "assertions" => names.length,
            "exit_code" => 0, "failures" => 0, "errors" => 0, "skips" => 0 }
        end,
        "scenario_receipts" => %w[A_permission B_orders B_concurrency C_install_remove D_tasks_replay].to_h do |name|
          [name, { "status" => "PASSED", "evidence_sha256" => Digest::SHA256.hexdigest(name), "release_promotion" => false }]
        end
      }
      receipt_path = File.join(directory, "t40-receipt.json")
      key_path = File.join(directory, "t40-public.pem")
      File.binwrite(key_path, public_bytes)
      write_signed_receipt(payload, key, receipt_path)
      yield payload, key, public_bytes, receipt_path, key_path, candidate_root
    ensure
      RubyVow::Acceptance.define_singleton_method(:repository_root, original_root) if original_root
    end
  end

  def configure_t40_receipt(payload, private_key, public_bytes, receipt_path, key_path)
    write_signed_receipt(payload, private_key, receipt_path)
    File.binwrite(key_path, public_bytes)
    {
      "RUBYVOW_T40_RECEIPT_FILE" => receipt_path,
      "RUBYVOW_T40_PUBLIC_KEY_FILE" => key_path,
      "RUBYVOW_T40_RECEIPT_SHA256" => Digest::SHA256.file(receipt_path).hexdigest,
      "RUBYVOW_T40_PUBLIC_KEY_SHA256" => Digest::SHA256.hexdigest(public_bytes),
      "RUBYVOW_T40_TRUSTED_COMMIT" => payload.fetch("trusted_commit"),
      "RUBYVOW_T40_CANDIDATE_COMMIT" => payload.fetch("candidate_commit"),
      "RUBYVOW_T40_SOURCE_INVENTORY_SHA256" => payload.fetch("source_inventory_sha256"),
      "RUBYVOW_T40_CANDIDATE_INVENTORY_SHA256" => payload.fetch("candidate_inventory_sha256"),
      "RUBYVOW_T40_TOOLCHAIN_SHA256" => payload.fetch("toolchain_sha256")
    }.each { |name, value| ENV[name] = value }
  end

  def write_signed_receipt(payload, private_key, path)
    signature = private_key.sign(nil, RubyVow::Soundness::ProtectedReceipt.canonical_json(payload))
    File.binwrite(path, JSON.generate("schema" => 1, "payload" => payload, "signature" => Base64.strict_encode64(signature)))
  end

  def acceptance_head(root = RubyVow::Acceptance.repository_root)
    return "b" * 40 unless File.exist?(File.join(root, ".git"))
    output, error, status = Open3.capture3("git", "-C", root, "rev-parse", "--verify", "HEAD")
    raise "could not resolve test checkout HEAD: #{error}" unless status.success?
    output.strip
  end

  def create_candidate_checkout(root)
    FileUtils.mkdir_p(File.join(root, "examples"))
    FileUtils.mkdir_p(File.join(root, "test", "conformance"))
    FileUtils.mkdir_p(File.join(root, "test", "soundness"))
    FileUtils.mkdir_p(File.join(root, "lib"))
    File.write(File.join(root, "examples", "verified_withdraw.rbv"), "verified source fixture\n")
    File.write(File.join(root, "test", "conformance", "T48_test.rb"), "trusted replay suite fixture\n")
    File.write(File.join(root, "test", "conformance", "T54_test.rb"), "trusted soundness suite fixture\n")
    File.write(File.join(root, "test", "soundness", "mutation_corpus_test.rb"), "trusted corpus fixture\n")
    File.write(File.join(root, "test", "soundness", "protected_receipt_test.rb"), "trusted receipt fixture\n")
    File.write(File.join(root, "lib", "fixture.rb"), "VALUE = :candidate\n")
    run_git(root, "init")
    run_git(root, "config", "user.name", "Acceptance fixture")
    run_git(root, "config", "user.email", "fixture@example.invalid")
    run_git(root, "add", "-A")
    run_git(root, "commit", "-m", "fixture candidate")
  end

  def run_git(root, *arguments)
    output, error, status = Open3.capture3("git", "-C", root, *arguments)
    raise "git #{arguments.first} failed: #{error}\n#{output}" unless status.success?
    output
  end

  def clear_receipt_environment(prefix)
    %w[RECEIPT_FILE PUBLIC_KEY_FILE RECEIPT_SHA256 PUBLIC_KEY_SHA256 TRUSTED_COMMIT SOURCE_INVENTORY_SHA256
      CANDIDATE_COMMIT CANDIDATE_INVENTORY_SHA256 TOOLCHAIN_SHA256].each do |suffix|
      ENV.delete("RUBYVOW_#{prefix}_#{suffix}")
    end
  end
end
