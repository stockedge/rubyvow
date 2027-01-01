# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../../lib/rubyvow/evidence_checker"
require_relative "../../lib/rubyvow/cli"
require_relative "../../lib/rubyvow/verification/full_k_proof"

class T50IndependentCoverageFaultInjectionTest < Minitest::Test
  SOURCE = <<~RBV.freeze
    # rubyvow: 1
    class T50Account
      verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
        pure
        requires balance >= 0
        requires amount > 0
        requires amount <= balance
        ensures result == balance - amount
        ensures result >= 0
        balance - amount
      end
    end
  RBV

  def setup
    @dir = Dir.mktmpdir("rubyvow-t50")
    @path = File.join(@dir, "account.rbv")
    File.write(@path, SOURCE)
    expected = RubyVow::EvidenceChecker.expected_from_source(@path)
    @expected = expected[:obligations]
    @base = {
      "schema" => 3, "target" => ["T50Account.withdraw"], "policy_digest" => expected[:digest],
      "goal_digest" => goal_digest(@expected),
      "expected_keys" => @expected.map { |item| item["id"] }, "checked_keys" => [],
      "proof_ref" => @expected.map { |item| { "obligation_id" => item["id"], "artifact_digest" => nil } },
      "obligations" => @expected.map do |item|
        { "id" => item["id"], "claim" => "requires -> #{item['claim']}", "status" => "UNKNOWN",
          "source_digest" => expected[:digest], "scope" => "ir", "requested_scope" => "ir",
          "basis" => nil, "axioms" => [], "dependency_ids" => [] }
      end
    }
  end

  def teardown
    FileUtils.remove_entry(@dir) if @dir && File.directory?(@dir)
  end

  def test_independent_checker_accepts_exact_target_and_contract_coverage
    assert_equal 2, @expected.length
    result = RubyVow::EvidenceChecker.verify(@path, @base)
    assert result[:valid], result[:errors].inspect
    isolated = RubyVow::EvidenceChecker.verify_isolated(@path, @base)
    assert isolated[:valid], isolated[:errors].inspect
  end

  def test_equal_count_swapped_claims_are_rejected
    report = Marshal.load(Marshal.dump(@base))
    report["obligations"].reverse!
    report["obligations"].each_with_index do |obligation, index|
      obligation["claim"] = "requires -> #{@expected[index]['claim']}"
    end
    result = RubyVow::EvidenceChecker.verify(@path, report)
    refute result[:valid]
    assert result[:errors].any? { |error| error.start_with?("CLAIM_MISMATCH:") }
  end

  def test_equal_count_duplicate_and_omitted_obligation_is_rejected
    report = Marshal.load(Marshal.dump(@base))
    report["obligations"][1]["id"] = report["obligations"][0]["id"]
    result = RubyVow::EvidenceChecker.verify(@path, report)
    refute result[:valid]
    assert_includes result[:errors], "OBLIGATION_DUPLICATE"
    assert_includes result[:errors], "OBLIGATION_COVERAGE_MISMATCH"
  end

  def test_zero_or_unregistered_targets_are_rejected
    [[], ["T50Account.deposit"]].each do |targets|
      report = Marshal.load(Marshal.dump(@base)).merge("target" => targets)
      result = RubyVow::EvidenceChecker.verify(@path, report)
      refute result[:valid]
      assert_includes result[:errors], "TARGET_SET_MISMATCH"
    end
  end

  def test_module_namespaces_and_exit_kinds_come_from_source_tree
    source = <<~RBV
      # rubyvow: 1
      module Admin
        class Policy
          verified def self.allow(value: Integer) -> Integer
            requires value >= 0
            ensures result >= 0
            if value == 0
              raise ArgumentError
            else
              return value
            end
          end
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-module") do |directory|
      path = File.join(directory, "policy.rbv")
      File.write(path, source)
      expected = RubyVow::EvidenceChecker.expected_from_source(path)
      produced = RubyVow::Verification::FullKProof.source_coverage_inventory(File.binread(path))
      method_targets = expected.fetch(:coverage_inventory).fetch("rows")
        .select { |row| row.fetch("kind") == "method" }.map { |row| row.fetch("target") }
      assert_equal ["Admin::Policy.allow"], method_targets
      assert_equal expected.fetch(:coverage_inventory).fetch("rows"), produced.fetch(:rows)
      assert_equal expected.fetch(:coverage_inventory).fetch("digest"), produced.fetch(:digest)
      assert_equal ["Admin::Policy.allow"], expected.fetch(:obligations).map { |item| item.fetch("target") }.uniq

      report = {
        "schema" => 3, "target" => ["Admin::Policy.allow"], "policy_digest" => expected.fetch(:digest),
        "goal_digest" => goal_digest(expected.fetch(:obligations)),
        "expected_keys" => expected.fetch(:obligations).map { |item| item.fetch("id") }, "checked_keys" => [],
        "proof_ref" => expected.fetch(:obligations).map { |item| { "obligation_id" => item.fetch("id"), "artifact_digest" => nil } },
        "obligations" => expected.fetch(:obligations).map do |item|
          { "id" => item.fetch("id"), "claim" => "requires -> #{item.fetch('claim')}", "status" => "UNKNOWN",
            "source_digest" => expected.fetch(:digest), "scope" => "ir", "requested_scope" => "ir",
            "basis" => nil, "axioms" => [], "dependency_ids" => [] }
        end
      }
      assert RubyVow::EvidenceChecker.verify(path, report).fetch(:valid)
      misqualified = Marshal.load(Marshal.dump(report)).merge("target" => ["Policy.allow"])
      assert_includes RubyVow::EvidenceChecker.verify(path, misqualified).fetch(:errors), "TARGET_SET_MISMATCH"

      exits = RubyVow::EvidenceChecker.expected_exit_inventory(source)
      expected_return = "Admin::Policy.allow:return@#{source.index('return value')}"
      expected_raise = "Admin::Policy.allow:raise@#{source.index('raise ArgumentError')}"
      assert_includes exits.map { |item| item.fetch("key") }, expected_return
      assert_includes exits.map { |item| item.fetch("key") }, expected_raise
      exit_rows = expected.fetch(:coverage_inventory).fetch("rows").select { |row| row.fetch("kind") == "exit" }
      assert_equal %w[raise return], exit_rows.map { |row| row.fetch("exit_kind") }.sort
      missing_exit = RubyVow::EvidenceChecker.verify_source_coverage_inventory(
        source, expected.fetch(:coverage_inventory).fetch("rows") - [exit_rows.find { |row| row.fetch("exit_kind") == "return" }],
        expected.fetch(:coverage_inventory).fetch("digest"))
      refute missing_exit.fetch(:valid)
      assert_includes missing_exit.fetch(:errors), "SOURCE_COVERAGE_MISSING_KEYS"
      return_offset = source.index("return value")
      missing_exit_node = RubyVow::EvidenceChecker.verify_source_coverage_inventory(
        source, expected.fetch(:coverage_inventory).fetch("rows").reject do |row|
          row.fetch("kind") == "node" && row.dig("position", "offset") == return_offset
        end, expected.fetch(:coverage_inventory).fetch("digest"))
      refute missing_exit_node.fetch(:valid)
      assert_includes missing_exit_node.fetch(:errors), "SOURCE_EXIT_INVENTORY_MISMATCH"
      missing_return = exits.reject { |item| item.fetch("kind") == "return" }.map { |item| item.fetch("key") }
      checked = RubyVow::EvidenceChecker.verify_exit_inventory(source, missing_return)
      refute checked.fetch("valid")
      assert_includes checked.fetch("reason_codes"), "EXIT_INVENTORY_MISMATCH"
    end
  end

  def test_independent_exit_inventory_names_control_transfers_and_nonlocal_calls
    source = <<~RUBY
      # rubyvow: 1
      module Control
        class Flow
          verified def self.run(values: Array) -> Integer
            requires true
            ensures result >= 0
            values.each do |value|
              next if value.nil?
              break if value == 0
            end
            throw :finished
            exit!('fatal')
            abort 'fatal'
          end
        end
      end
    RUBY
    exits = RubyVow::EvidenceChecker.expected_exit_inventory(source)
    assert_equal %w[abort break exit! next throw], exits.map { |item| item.fetch("kind") }.sort
    assert exits.all? { |item| item.fetch("key").start_with?("Control::Flow.run:") }
    inventory = RubyVow::EvidenceChecker.expected_coverage_inventory(source)
    coverage_check = RubyVow::EvidenceChecker.verify_source_coverage_inventory(source, inventory.fetch("rows"), inventory.fetch("digest"))
    assert coverage_check.fetch(:valid), "#{coverage_check.fetch(:errors).inspect}: #{coverage_check.fetch(:missing_exit_keys).inspect}"
    missing = exits.reject { |item| item.fetch("kind") == "break" }.map { |item| item.fetch("key") }
    checked = RubyVow::EvidenceChecker.verify_exit_inventory(source, missing)
    refute checked.fetch("valid")
    assert_includes checked.fetch("missing_keys").first, ":break@"
    break_offset = exits.find { |item| item.fetch("kind") == "break" }.fetch("offset")
    missing_node = RubyVow::EvidenceChecker.verify_source_coverage_inventory(source,
      inventory.fetch("rows").reject { |row| row.fetch("kind") == "node" && row.dig("position", "offset") == break_offset },
      inventory.fetch("digest"))
    assert_includes missing_node.fetch(:errors), "SOURCE_EXIT_INVENTORY_MISMATCH"
  end

  def test_cli_does_not_promote_partial_coverage_to_proved
    obligations = @expected.map do |item|
      { "id" => item["id"], "claim" => "requires -> #{item['claim']}", "status" => "PROVED",
        "scope" => "ir", "backend" => "lean", "assurance" => "kernel_checked", "basis" => "independent_checker",
        "source_digest" => "a" * 64, "spec_digest" => "b" * 64, "assumptions" => [] }
    end
    result = { "obligations" => obligations, "expected_keys" => obligations.map { |item| item["id"] },
      "checked_keys" => [obligations.first["id"]], "independent_checker" => true, "complete" => true }
    assert_equal 3, RubyVow::CLI.adjudicate(result)
  end

  def test_source_derived_expected_types_accept_real_proofs_and_reject_tampering
    report = proof_report
    accepted = RubyVow::EvidenceChecker.verify(@path, report)
    assert accepted[:valid], accepted[:errors].inspect

    forged_precondition = Marshal.load(Marshal.dump(report))
    forged_precondition.fetch("obligations").each do |obligation|
      original = obligation.fetch("evidence").fetch("lean_source")
      proof = original.gsub(/\(hpre : .*?\) →/, "(hpre : _root_.False) →")
      refute_equal original, proof
      obligation["evidence"]["lean_source"] = proof
      obligation["artifact_digest"] = Digest::SHA256.hexdigest(proof)
    end
    refresh_proof_refs!(forged_precondition)
    rejected = RubyVow::EvidenceChecker.verify(@path, forged_precondition)
    refute rejected[:valid]
    assert rejected[:errors].any? { |error| error.start_with?("PROOF_KERNEL_REPLAY_FAILED:") }
  end

  def test_source_body_and_admissibility_witness_are_independently_checked
    report = proof_report
    obligation = report.fetch("obligations").first
    proof = obligation.fetch("evidence").fetch("lean_source").sub("Int.sub", "Int.add")
    obligation["evidence"]["lean_source"] = proof
    obligation["artifact_digest"] = Digest::SHA256.hexdigest(proof)
    refresh_proof_refs!(report)
    rejected_body = RubyVow::EvidenceChecker.verify(@path, report)
    refute rejected_body[:valid]
    assert rejected_body[:errors].any? { |error| error.start_with?("PROOF_KERNEL_REPLAY_FAILED:") }

    report = proof_report
    obligation = report.fetch("obligations").first
    proof = obligation.fetch("evidence").fetch("lean_source")
      .sub("theorem rubyvow_post_1 : ((balance : _root_.Int)", "theorem rubyvow_post_1 : ((balance : _root_.Nat)")
    refute_equal obligation.fetch("evidence").fetch("lean_source"), proof
    obligation["evidence"]["lean_source"] = proof
    obligation["artifact_digest"] = Digest::SHA256.hexdigest(proof)
    refresh_proof_refs!(report)
    rejected_type = RubyVow::EvidenceChecker.verify(@path, report)
    refute rejected_type[:valid]
    assert rejected_type[:errors].any? { |error| error.start_with?("PROOF_KERNEL_REPLAY_FAILED:") }

    report = proof_report
    report.fetch("obligations").first.fetch("evidence")["witness"] = { "balance" => 0, "amount" => 1 }
    rejected_witness = RubyVow::EvidenceChecker.verify(@path, report)
    refute rejected_witness[:valid]
    assert rejected_witness[:errors].any? { |error| error.start_with?("PROOF_ADMISSIBILITY_WITNESS_INVALID:") }
  end

  def test_boolean_literal_is_reconstructed_as_a_bool_in_boolean_comparisons
    source = "# rubyvow: 1\nverified def active(flag: Bool) -> Bool\nrequires flag == true\nensures result == flag\nflag\nend\n"
    Dir.mktmpdir("rubyvow-t50-bool") do |directory|
      path = File.join(directory, "bool.rbv")
      File.write(path, source)
      expected = RubyVow::EvidenceChecker.expected_from_source(path)
      model = expected.fetch(:proof_models).values.first
      check = RubyVow::EvidenceChecker.independent_proof_check_source("", model, 1,
        expected.fetch(:source), witness: { "flag" => true })
      assert_includes check.fetch("expected_type"), "_root_.Bool.true"
      assert check.fetch("witness_valid")
    end
  end

  def test_three_preconditions_accept_right_associated_source_derived_type
    report = proof_report
    expected = RubyVow::EvidenceChecker.expected_from_source(@path)
    model = expected.fetch(:proof_models).fetch("T50Account.withdraw")
    right_type = RubyVow::EvidenceChecker.independent_proof_check_source("", model, 1,
      expected.fetch(:source), witness: { "balance" => 2, "amount" => 1 },
      precondition_association: :right).fetch("expected_type")
    proof = "import Std\nset_option autoImplicit false\n" \
      "theorem rubyvow_post_1 : #{right_type} := by\n  intro balance amount hpre\n  rfl\n"
    obligation = report.fetch("obligations").first
    obligation.fetch("evidence")["lean_source"] = proof
    obligation["artifact_digest"] = Digest::SHA256.hexdigest(proof)
    refresh_proof_refs!(report)
    result = RubyVow::EvidenceChecker.verify(@path, report)
    assert result.fetch(:valid), result.fetch(:errors).inspect
  end

  def test_real_core_artifact_rejects_forged_precondition_after_digest_refresh
    z3 = ENV["RUBYVOW_Z3"]
    assert z3 && !z3.empty?, "RUBYVOW_Z3 must identify the configured solver"
    z3_available = File.file?(z3) || ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).any? do |directory|
      File.file?(File.join(directory, z3)) || (Gem.win_platform? && File.file?(File.join(directory, "#{z3}.exe")))
    end
    assert z3_available, "configured Z3 executable is unavailable"
    path = File.expand_path("../withdraw.rbv", __dir__)
    produced = RubyVow::Core.check(path)
    report = JSON.parse(JSON.generate(produced))
    original = RubyVow::EvidenceChecker.verify(path, report)
    assert original.fetch(:valid), original.fetch(:errors).inspect
    assert report.fetch("obligations").any? { |obligation| obligation.dig("evidence", "lean_source").is_a?(String) }

    changed = Marshal.load(Marshal.dump(report))
    changed.fetch("obligations").each do |obligation|
      evidence = obligation.fetch("evidence")
      next unless evidence["lean_source"].is_a?(String)
      proof = evidence.fetch("lean_source")
      forged = proof.gsub(/\(hpre : .*?\) : /, "(hpre : False) : ")
      refute_equal proof, forged
      standalone = RubyVow::Verification::Lean.new.check(forged, timeout_seconds: 90)
      assert standalone.fetch(:valid), standalone.fetch(:output)
      evidence["lean_source"] = forged
      obligation["artifact_digest"] = Digest::SHA256.hexdigest(forged)
    end
    rejected = RubyVow::EvidenceChecker.verify(path, changed)
    refute rejected.fetch(:valid)
    assert rejected.fetch(:errors).any? { |error| error.start_with?("PROOF_KERNEL_REPLAY_FAILED:") }
  end

  private

  def proof_report
    expected = RubyVow::EvidenceChecker.expected_from_source(@path)
    report = Marshal.load(Marshal.dump(@base))
    report["obligations"].each_with_index do |obligation, index|
      model = expected.fetch(:proof_models).fetch(obligation.fetch("id").split(":ensures:", 2).first)
      ordinal = index + 1
      expected_type = RubyVow::EvidenceChecker.independent_proof_check_source("", model, ordinal,
        expected.fetch(:source), witness: { "balance" => 2, "amount" => 1 }).fetch("expected_type")
      tactic = ordinal == 1 ? "rfl" : "exact _root_.Int.sub_nonneg.mpr hpre.right"
      proof = "import Std\nset_option autoImplicit false\n" \
        "theorem rubyvow_post_#{ordinal} : #{expected_type} := by\n" \
        "  intro balance amount hpre\n  #{tactic}\n"
      replay = RubyVow::EvidenceChecker.independent_proof_check_source(proof, model, ordinal,
        expected.fetch(:source), witness: { "balance" => 2, "amount" => 1 })
      checked = RubyVow::Verification::Lean.new.check(replay.fetch("source"), timeout_seconds: 90)
      raise "T50 proof fixture failed: #{checked[:output]}" unless checked[:valid]
      obligation["status"] = "PROVED"
      obligation["basis"] = "relative_to_tcb"
      obligation["backend"] = "lean"
      obligation["assurance"] = "kernel_checked"
      obligation["artifact_digest"] = Digest::SHA256.hexdigest(proof)
      obligation["axioms"] = checked.fetch(:used_axioms)
      obligation["evidence"] = { "lean_source" => proof, "witness" => { "balance" => 2, "amount" => 1 } }
    end
    refresh_proof_refs!(report)
    report["checked_keys"] = report.fetch("expected_keys").dup
    report
  end

  def goal_digest(obligations)
    material = {
      "targets" => obligations.map do |item|
        item.fetch("id").sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, "")
      end.uniq.sort,
      "goals" => obligations.map { |item| { "id" => item.fetch("id"), "claim" => "requires -> #{item.fetch('claim')}" } }.sort_by { |item| item.fetch("id") }
    }
    Digest::SHA256.hexdigest(JSON.generate(material))
  end

  def refresh_proof_refs!(report)
    report["proof_ref"] = report.fetch("obligations").map do |item|
      { "obligation_id" => item.fetch("id"), "artifact_digest" => item["artifact_digest"] }
    end
  end
end
