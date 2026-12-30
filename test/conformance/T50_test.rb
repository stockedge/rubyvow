# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../../lib/rubyvow/evidence_checker"
require_relative "../../lib/rubyvow/cli"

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
