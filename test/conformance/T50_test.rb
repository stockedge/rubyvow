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

  def test_unresolved_dynamic_method_definition_cannot_disappear_from_cli_replay_inventory
    source = <<~RBV
      # rubyvow: 1
      class T50DynamicApi
        define_method(:hidden) { raise ArgumentError, "untracked exit" }

        verified def self.run(value: Integer) -> Integer
          requires value >= 0
          ensures result == value
          value
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-dynamic") do |directory|
      path = File.join(directory, "dynamic.rbv")
      File.write(path, source)

      error = assert_raises(RuntimeError) do
        RubyVow::EvidenceChecker.expected_coverage_inventory(source)
      end
      assert_match(/SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED/, error.message)
      coverage = RubyVow::EvidenceChecker.verify_source_coverage_inventory(source, [], nil)
      assert coverage.fetch(:errors).first.match?(/SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED@\d+/)
      assert_raises(RuntimeError) { RubyVow::EvidenceChecker.expected_exit_inventory(source) }
      assert_raises(RuntimeError) { RubyVow::EvidenceChecker.expected_call_precondition_inventory(source) }
      assert_raises(RuntimeError) { RubyVow::EvidenceChecker.expected_from_source(path) }

      [
        source.sub('define_method(:hidden)', 'send(:define_method, :hidden)'),
        source.sub('define_method(:hidden)', 'public_send("define_method", :hidden)'),
        source.sub('define_method(:hidden)', 'public_send("define\\x5fmethod", :hidden)'),
        source.sub('define_method(:hidden)', 'send(%s{define_method}, :hidden)'),
        source.sub('define_method(:hidden)', 'send("#{method_name}", :hidden)'),
        source.sub('define_method(:hidden)', 'send(method_name, :hidden)'),
        source.sub('define_method(:hidden)', 'send(:send, :define_method, :hidden)'),
        source.sub('define_method(:hidden)', 'method(:send).call(:define_method, :hidden) { 1 }'),
        source.sub('define_method(:hidden)', 'm = method(:define_method); m.call(:hidden) { 1 }'),
        source.sub('define_method(:hidden)', 'method(:define_method)[:hidden] { 1 }'),
        source.sub('define_method(:hidden)', 'instance_method(:define_method)'),
        source.sub('define_method(:hidden)', 'public_instance_method(:define_method)'),
        source.sub('define_method(:hidden)', 'attr :hidden'),
        source.sub('define_method(:hidden)', 'alias_method(:hidden, :run)'),
        source.sub('define_method(:hidden)', 'remove_method(:run)'),
        source.sub('define_method(:hidden)', 'undef_method(:run)'),
        source.sub('define_method(:hidden)', 'alias hidden run')
      ].each do |dynamic_source|
        dynamic_error = assert_raises(RuntimeError) do
          RubyVow::EvidenceChecker.expected_coverage_inventory(dynamic_source)
        end
        assert_match(/SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED/, dynamic_error.message)
      end

      ordinary_source = <<~RBV
        # rubyvow: 1
        class T50OrdinaryCall
          verified def self.run(value: Integer) -> Integer
            requires value >= 0
            ensures result == value
            message = "define_method(:hidden)"
            value.to_s
            value.send(:to_s)
            value
          end
        end
      RBV
      ordinary_rows = RubyVow::EvidenceChecker.expected_coverage_inventory(ordinary_source).fetch('rows')
      assert ordinary_rows.any? do |row|
        row['kind'] == 'method' && row['target'] == 'T50OrdinaryCall.run'
      end
      assert ordinary_rows.any? { |row| row['kind'] == 'callee' && row['callee'] == 'value.to_s' }
      assert ordinary_rows.any? { |row| row['kind'] == 'callee' && row['callee'] == 'value.send' }

      replay = RubyVow::EvidenceChecker.verify_isolated(path, {})
      refute replay.fetch(:valid)
      assert replay.fetch(:errors).any? { |item| item.include?("SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED") }

      code = nil
      output, = capture_io do
        code = RubyVow::CLI.run(["verify", path, "--backend", "lean", "--format", "json"])
      end
      assert_equal 3, code, output
      payload = JSON.parse(output)
      refute_equal "PROVED", payload.fetch("status")
      assert_equal "REJECTED", payload.fetch("replay_result")
      assert payload.fetch("errors").flat_map { |item| Array(item["details"]) }
        .any? { |detail| detail.include?("SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED") }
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

  def test_real_exception_exit_is_in_independent_key_set_and_rejects_deletion_or_duplication
    source = <<~RBV
      # rubyvow: 1
      class T50Exception
        verified def self.reject(value: Integer) -> Integer
          fails ArgumentError
          ensures_on ArgumentError, value == old(value)
          raise ArgumentError
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-exception") do |directory|
      path = File.join(directory, "exception.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      expected = RubyVow::EvidenceChecker.expected_from_source(path)
      exception_id = "T50Exception.reject:ensures_on:ArgumentError:1"
      assert_includes expected.fetch(:obligations).map { |item| item.fetch("id") }, exception_id
      valid = RubyVow::EvidenceChecker.verify_isolated(path, report)
      assert valid.fetch(:valid), valid.fetch(:errors).inspect

      deleted = Marshal.load(Marshal.dump(report))
      deleted.fetch("obligations").reject! { |item| item.fetch("id") == exception_id }
      missing = RubyVow::EvidenceChecker.verify(path, deleted)
      refute missing.fetch(:valid)
      assert_includes missing.fetch(:errors), "OBLIGATION_COVERAGE_MISMATCH"

      duplicated = Marshal.load(Marshal.dump(report))
      duplicated.fetch("obligations") << Marshal.load(Marshal.dump(duplicated.fetch("obligations").find { |item| item.fetch("id") == exception_id }))
      extra = RubyVow::EvidenceChecker.verify(path, duplicated)
      refute extra.fetch(:valid)
      assert_includes extra.fetch(:errors), "OBLIGATION_DUPLICATE"
      assert_includes extra.fetch(:errors), "OBLIGATION_COVERAGE_MISMATCH"
    end
  end

  def test_exception_counterexample_requires_the_source_declared_exit
    source = <<~RBV
      # rubyvow: 1
      class T50ExceptionCounterexample
        verified def self.reject(value: Integer) -> Integer
          requires value == 0
          fails ArgumentError
          ensures_on ArgumentError, value > 0
          raise ArgumentError
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-exception-counterexample") do |directory|
      path = File.join(directory, "exception.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      exception = report.fetch("obligations").find { |item| item.fetch("id").include?(":ensures_on:") }
      refute_nil exception
      assert_equal "REFUTED", exception.fetch("status")
      accepted = RubyVow::EvidenceChecker.verify(path, report)
      assert accepted.fetch(:valid), accepted.fetch(:errors).inspect

      wrong_exit = Marshal.load(Marshal.dump(report))
      counterexample = wrong_exit.fetch("obligations").find { |item| item.fetch("id").include?(":ensures_on:") }.fetch("counterexample")
      counterexample["exit"] = "normal"
      rejected = RubyVow::EvidenceChecker.verify(path, wrong_exit)
      refute rejected.fetch(:valid)
      assert rejected.fetch(:errors).any? { |error| error.start_with?("COUNTEREXAMPLE_REPLAY_FAILED:") }
    end
  end

  def test_exception_replay_selects_the_exact_exit_and_ordinal_per_obligation
    source = <<~RBV
      # rubyvow: 1
      class T50MixedExit
        verified def self.check(value: Integer) -> Integer
          requires value >= 0
          ensures result == value
          fails ArgumentError
          ensures_on ArgumentError, value >= 0
          ensures_on RuntimeError, value > 0
          raise ArgumentError
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-mixed-exit") do |directory|
      path = File.join(directory, "mixed.rbv")
      File.write(path, source)
      expected = RubyVow::EvidenceChecker.expected_from_source(path)
      model = expected.fetch(:proof_models).fetch("T50MixedExit.check")
      normal_ordinal, normal_model = RubyVow::EvidenceChecker.proof_model_for_obligation(model, "T50MixedExit.check:ensures:1")
      error_ordinal, error_model = RubyVow::EvidenceChecker.proof_model_for_obligation(model, "T50MixedExit.check:ensures_on:ArgumentError:1")
      runtime_ordinal, runtime_model = RubyVow::EvidenceChecker.proof_model_for_obligation(model, "T50MixedExit.check:ensures_on:RuntimeError:1")
      assert_equal [1, "normal", 1], [normal_ordinal, normal_model.fetch("replay_kind"), normal_model.fetch("ensures").length]
      assert_equal [1, "exception", "ArgumentError"], [error_ordinal, error_model.fetch("replay_kind"), error_model.fetch("exception_exit")]
      assert_equal [1, "exception", "RuntimeError"], [runtime_ordinal, runtime_model.fetch("replay_kind"), runtime_model.fetch("exception_exit")]
      assert RubyVow::EvidenceChecker.direct_declared_exception_exit?(error_model.fetch("exception_body"),
        "ArgumentError", error_model.fetch("declared_exceptions"), source)
      refute RubyVow::EvidenceChecker.direct_declared_exception_exit?(runtime_model.fetch("exception_body"),
        "RuntimeError", runtime_model.fetch("declared_exceptions"), source)
    end
  end

  def test_real_no_raise_row_replays_source_and_rejects_missing_or_forged_rows
    source = <<~RBV
      # rubyvow: 1
      class T50NoRaise
        verified def self.increment(value: Integer) -> Integer
          no_raise
          ensures result == value + 1
          value + 1
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-no-raise") do |directory|
      path = File.join(directory, "no_raise.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      no_raise_id = "T50NoRaise.increment:no_raise"
      no_raise = report.fetch("obligations").find { |item| item.fetch("id") == no_raise_id }
      refute_nil no_raise
      assert_equal "CONDITIONAL", no_raise.fetch("status")
      accepted = RubyVow::EvidenceChecker.verify_isolated(path, report)
      assert accepted.fetch(:valid), accepted.fetch(:errors).inspect

      missing = Marshal.load(Marshal.dump(report))
      missing.fetch("obligations").reject! { |item| item.fetch("id") == no_raise_id }
      rejected_missing = RubyVow::EvidenceChecker.verify(path, missing)
      refute rejected_missing.fetch(:valid)
      assert_includes rejected_missing.fetch(:errors), "OBLIGATION_COVERAGE_MISMATCH"

      forged = Marshal.load(Marshal.dump(report))
      row = forged.fetch("obligations").find { |item| item.fetch("id") == no_raise_id }
      row["evidence"]["calls"] = ["safe_to_ignore"]
      rejected_forgery = RubyVow::EvidenceChecker.verify(path, forged)
      refute rejected_forgery.fetch(:valid)
      assert_includes rejected_forgery.fetch(:errors), "NO_RAISE_REPLAY_MISMATCH:#{no_raise_id}"

      claimed_success = Marshal.load(Marshal.dump(report))
      success_row = claimed_success.fetch("obligations").find { |item| item.fetch("id") == no_raise_id }
      success_row["status"] = "PROVED"
      success_row["basis"] = "relative_to_tcb"
      success_row["assurance"] = "kernel_checked"
      rejected_success = RubyVow::EvidenceChecker.verify(path, claimed_success)
      refute rejected_success.fetch(:valid)
      assert_includes rejected_success.fetch(:errors), "NO_RAISE_REPLAY_MISMATCH:#{no_raise_id}"
    end
  end

  def test_no_raise_with_unmodeled_call_stays_unknown
    source = <<~RBV
      # rubyvow: 1
      class T50NoRaiseUnknown
        verified def self.call(value: Integer) -> Integer
          no_raise
          value.abs
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-no-raise-unknown") do |directory|
      path = File.join(directory, "no_raise_unknown.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      row = report.fetch("obligations").find { |item| item.fetch("id") == "T50NoRaiseUnknown.call:no_raise" }
      assert_nil row
      assert_equal "ERROR", report.fetch("status")
      assert report.fetch("errors").any? { |error| error.fetch("code") == "MISSING_ENSURES" }
      rejected = RubyVow::EvidenceChecker.verify(path, report)
      refute rejected.fetch(:valid)
      assert_includes rejected.fetch(:errors), "TARGET_SET_MISMATCH"
    end
  end

  def test_no_raise_with_contract_and_unmodeled_call_stays_unknown
    source = <<~RBV
      # rubyvow: 1
      class T50NoRaiseWithPost
        verified def self.call(value: Integer) -> Integer
          no_raise
          ensures result >= 0
          value.abs
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-no-raise-post") do |directory|
      path = File.join(directory, "no_raise_post.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      row = report.fetch("obligations").find { |item| item.fetch("id") == "T50NoRaiseWithPost.call:no_raise" }
      refute_nil row
      assert_equal "UNKNOWN", row.fetch("status")
      assert_equal "source", row.fetch("scope")
      assert_equal "lean", row.fetch("backend")
      assert_equal ["abs"], row.dig("evidence", "calls")
      accepted = RubyVow::EvidenceChecker.verify(path, report)
      assert accepted.fetch(:valid), accepted.fetch(:errors).inspect
    end
  end

  def test_real_unknown_report_still_binds_every_source_call_edge
    source = <<~RBV
      # rubyvow: 1
      class T50CallEdge
        verified def self.absolute(value: Integer) -> Integer
          ensures result >= 0
          value.abs
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-call-edge") do |directory|
      path = File.join(directory, "call_edge.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      expected = RubyVow::EvidenceChecker.expected_from_source(path)
      inventory = expected.fetch(:coverage_inventory)
      call_row = inventory.fetch("rows").find { |row| row.fetch("kind") == "callee" && row.fetch("callee") == "value.abs" }
      refute_nil call_row
      report["full_k_proof"] = { "source_coverage_inventory" => inventory.fetch("rows"),
        "source_coverage_digest" => inventory.fetch("digest") }
      accepted = RubyVow::EvidenceChecker.verify(path, report)
      assert accepted.fetch(:valid), accepted.fetch(:errors).inspect

      dropped = Marshal.load(Marshal.dump(report))
      dropped.fetch("full_k_proof").fetch("source_coverage_inventory").reject! do |row|
        row.fetch("key") == call_row.fetch("key")
      end
      rejected = RubyVow::EvidenceChecker.verify(path, dropped)
      refute rejected.fetch(:valid)
      assert_includes rejected.fetch(:errors), "SOURCE_COVERAGE_MISSING_KEYS"
      assert_includes rejected.fetch(:errors), "SOURCE_COVERAGE_INVENTORY_MISMATCH"
    end
  end

  def test_static_call_preconditions_are_replayed_from_both_contracts
    source = <<~RBV
      # rubyvow: 1
      class T50CallPreconditions
        # 日本語 prefix checks byte offsets in the producer and replay walks.
        verified def self.positive(value: Integer) -> Integer
          requires value > 0
          ensures result == value
          value
        end

        verified def self.wrapper(value: Integer) -> Integer
          requires value > 1
          ensures result == value
          self.positive(value)
        end

        verified def self.multiline(value: Integer) -> Integer
          requires value > 1
          ensures result == value
          self.positive(
            value
          )
        end

        verified def self.abs(value: Integer) -> Integer
          requires value > 0
          ensures result == value
          value
        end

        verified def self.wrapper_abs(value: Integer) -> Integer
          requires value > 1
          ensures result == value
          self.abs(value)
        end

        verified def self.ready() -> Integer
          ensures result == 1
          1
        end

        verified def self.wrapper_ready() -> Integer
          ensures result == 1
          ready
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-call-preconditions") do |directory|
      path = File.join(directory, "call_preconditions.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      call_rows = report.fetch("obligations").select { |item| item.fetch("id").include?(":call_precondition@") }
      assert_equal 4, call_rows.length, call_rows.inspect
      assert call_rows.all? { |item| item.fetch("status") == "SMT_VALID" }, call_rows.inspect
      assert call_rows.any? { |item| item.fetch("id").start_with?("T50CallPreconditions.multiline:") }
      assert call_rows.any? { |item| item.fetch("id").include?("wrapper_abs") && item.fetch("id").end_with?("T50CallPreconditions.abs") }
      assert call_rows.any? { |item| item.fetch("id").include?("wrapper_ready") && item.fetch("id").end_with?("T50CallPreconditions.ready") }
      id = call_rows.find { |item| item.fetch("id").include?("wrapper:") }
      refute_nil id
      assert_equal "z3", id.fetch("backend")
      assert_match(/unsat/i, id.dig("evidence", "z3"))
      assert_match(/sat/i, id.dig("evidence", "entry_domain_z3"))
      accepted = RubyVow::EvidenceChecker.verify(path, report)
      assert accepted.fetch(:valid), accepted.fetch(:errors).inspect

      missing = Marshal.load(Marshal.dump(report))
      missing.fetch("obligations").reject! { |item| item.fetch("id") == id.fetch("id") }
      rejected = RubyVow::EvidenceChecker.verify(path, missing)
      refute rejected.fetch(:valid)
      assert_includes rejected.fetch(:errors), "OBLIGATION_COVERAGE_MISMATCH"

      forged = Marshal.load(Marshal.dump(report))
      forged_row = forged.fetch("obligations").find { |item| item.fetch("id") == id.fetch("id") }
      forged_row.fetch("evidence")["entry_domain_z3"] = "unsat\\n"
      rejected_forgery = RubyVow::EvidenceChecker.verify(path, forged)
      refute rejected_forgery.fetch(:valid)
      assert rejected_forgery.fetch(:errors).any? { |error| error.include?(id.fetch("id")) }
    end
  end

  def test_call_precondition_rows_stay_unknown_after_reassignment_or_inside_block
    source = <<~RBV
      # rubyvow: 1
      class T50CallGuards
        verified def self.positive(value: Integer) -> Integer
          requires value > 0
          ensures result == value
          value
        end

        verified def self.reassigned(value: Integer) -> Integer
          requires value > 0
          ensures result == value
          value, scratch = -1, 0
          self.positive(value)
        end

        verified def self.blocked(value: Integer) -> Integer
          requires value > 0
          ensures result == value
          1.times { self.positive(value) }
          value
        end

        verified def self.inconsistent(value: Integer) -> Integer
          requires value > 0 && value < 0
          ensures result == value
          self.positive(value)
        end

        verified def self.repeated(value: Integer) -> Integer
          requires value > 0
          ensures result == value
          while value > 0
            self.positive(value)
            value = -1
          end
          value
        end

        verified def self.changed_between_calls(value: Integer) -> Integer
          requires value > 0
          ensures result == value
          self.positive(value)
          value = -1
          self.positive(value)
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-call-guards") do |directory|
      path = File.join(directory, "call_guards.rbv")
      File.write(path, source)
      report = JSON.parse(JSON.generate(RubyVow::Core.check(path)))
      rows = report.fetch("obligations").select { |item| item.fetch("id").include?(":call_precondition@") }
      guarded = rows.select do |item|
        %w[T50CallGuards.reassigned T50CallGuards.blocked T50CallGuards.inconsistent T50CallGuards.repeated].any? do |target|
          item.fetch("id").start_with?("#{target}:") && item.fetch("id").end_with?("T50CallGuards.positive")
        end
      end
      assert_equal 4, guarded.length, guarded.inspect
      assert guarded.all? { |item| item.fetch("status") == "UNKNOWN" }, guarded.inspect
      changed = rows.select { |item| item.fetch("id").start_with?("T50CallGuards.changed_between_calls:") }
      assert_equal 2, changed.length, changed.inspect
      assert_equal %w[SMT_VALID UNKNOWN], changed.sort_by { |item| item.fetch("id") }.map { |item| item.fetch("status") }
      replay = RubyVow::EvidenceChecker.verify(path, report)
      assert replay.fetch(:valid), replay.fetch(:errors).inspect
    end
  end

  def test_independent_call_inventory_handles_predicate_method_names
    source = <<~RBV
      # rubyvow: 1
      class T50PredicateCall
        verified def self.allowed?(enabled: Bool) -> Bool
          pure
          requires true
          ensures result == enabled
          enabled
        end
      end
    RBV
    Dir.mktmpdir("rubyvow-t50-predicate-call") do |directory|
      path = File.join(directory, "predicate_call.rbv")
      File.write(path, source)
      report = RubyVow::Core.check(path)
      assert_equal "SMT_VALID", report.fetch(:status), report.inspect
      replay = RubyVow::EvidenceChecker.verify(path, JSON.parse(JSON.generate(report)))
      assert replay.fetch(:valid), replay.fetch(:errors).inspect
    end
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
