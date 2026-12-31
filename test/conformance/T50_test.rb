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
      "expected_keys" => @expected.map { |item| item["id"] }, "checked_keys" => [],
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
        "expected_keys" => expected.fetch(:obligations).map { |item| item.fetch("id") }, "checked_keys" => [],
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
end
