# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "digest"
require "open3"
require_relative "../../lib/rubyvow/analysis/contract_repair"

class RubyVowContractRepairTest < Minitest::Test
  class FakeSynthesis
    def initialize(result)
      @result = result
    end

    def synthesize(**)
      @result
    end
  end

  def contract
    <<~RBV
      # rubyvow: 1
      class AccountMath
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
  end

  def with_source(source = contract.sub("balance - amount\n  end", "balance + amount\n  end"))
    Dir.mktmpdir("contract-repair-", File.expand_path("../../work", __dir__)) do |dir|
      path = File.join(dir, "account_math.rbv")
      File.binwrite(path, source)
      yield path
      assert_equal source, File.binread(path), "repair proposal must leave source untouched"
    end
  end

  def test_rejects_stale_dependency_pin_before_synthesis
    with_source do |path|
      repair = RubyVow::Analysis::ContractRepair.new(synthesizer: FakeSynthesis.new({}))
      result = repair.propose(path: path, target: "AccountMath.withdraw", counterexamples: [{ "balance" => 1, "amount" => 2 }],
        pins: { "verifier" => { "path" => path, "sha256" => "0" * 64 } })
      assert_equal "PIN_STALE", result.fetch("status")
      refute result.fetch("approved")
      refute result.fetch("diff_accepted")
    end
  end

  def test_rejects_ambiguous_candidate_set_without_diff
    with_source do |path|
      synthesis = { "status" => "AMBIGUOUS", "candidates" => ["result == balance - amount", "result == amount - balance"] }
      result = RubyVow::Analysis::ContractRepair.new(synthesizer: FakeSynthesis.new(synthesis)).propose(
        path: path, target: "AccountMath.withdraw", counterexamples: [{ "balance" => 4, "amount" => 2 }])
      assert_equal "AMBIGUOUS", result.fetch("status")
      refute result.fetch("approved")
      refute result.fetch("diff_accepted")
      refute result.key?("diff")
    end
  end

  def test_proposes_verified_body_expression_without_editing_source
    with_source do |path|
      dependency = File.join(File.dirname(path), "dependency.lock")
      File.write(dependency, "locked dependency\n")
      dependency_digest = Digest::SHA256.file(dependency).hexdigest
      result = RubyVow::Analysis::ContractRepair.new.propose(
        path: path, target: "AccountMath.withdraw", counterexamples: [{ "balance" => 4, "amount" => 2 }],
        pins: { "dependency" => { "path" => dependency, "sha256" => dependency_digest } })
      assert_equal "PROPOSED_REPAIR", result.fetch("status")
      refute result.fetch("approved")
      refute result.fetch("diff_accepted")
      assert_equal "NOT_PROVED", result.fetch("proof_status")
      assert_includes result.fetch("diff"), "@@ -7,6 +7,6 @@"
      assert_includes result.fetch("diff"), "-    balance + amount"
      assert_includes result.fetch("diff"), "+    (balance - amount)"
      assert_equal "SMT_VALID", result.dig("evidence", "rerun", "status")
      assert_equal dependency_digest, Digest::SHA256.file(dependency).hexdigest
      assert_equal dependency_digest, result.dig("evidence", "pins", 0, "sha256")
      assert_equal Digest::SHA256.file(path).hexdigest, result.fetch("source_sha256")
      assert_equal false, result.fetch("approved")
      assert_equal false, result.fetch("diff_accepted")
      stdout, stderr, status = Open3.capture3("git", "-c", "core.autocrlf=false", "apply", "--check", "-",
        stdin_data: result.fetch("diff"), binmode: true, chdir: File.expand_path("../..", __dir__))
      assert status.success?, "git apply --check failed: #{stdout}#{stderr}"
    end
  end

  def test_missing_target_fails_closed
    with_source do |path|
      result = RubyVow::Analysis::ContractRepair.new(synthesizer: FakeSynthesis.new({})).propose(
        path: path, target: "AccountMath.deposit", counterexamples: [{ "balance" => 4 }])
      assert_equal "TARGET_NOT_FOUND", result.fetch("status")
    end
  end

  def test_rejects_counterexample_outside_declared_preconditions
    with_source do |path|
      result = RubyVow::Analysis::ContractRepair.new(synthesizer: FakeSynthesis.new({})).propose(
        path: path, target: "AccountMath.withdraw", counterexamples: [{ "balance" => 4, "amount" => 0 }])
      assert_equal "COUNTEREXAMPLE_NOT_VIOLATION", result.fetch("status")
    end
  end

  def test_rejects_candidate_that_attempts_to_add_a_clause
    with_source do |path|
      synthesis = { "status" => "UNIQUE_CANDIDATE", "candidates" => ["balance - amount\nensures true"] }
      result = RubyVow::Analysis::ContractRepair.new(synthesizer: FakeSynthesis.new(synthesis)).propose(
        path: path, target: "AccountMath.withdraw", counterexamples: [{ "balance" => 4, "amount" => 2 }])
      assert_equal "INVALID_CANDIDATE", result.fetch("status")
      refute result.fetch("approved")
      refute result.fetch("diff_accepted")
    end
  end

  def test_diff_applies_without_changing_crlf_or_missing_final_newline_bytes
    broken = contract.sub("balance - amount\n  end", "balance + amount\n  end")
    [broken.gsub("\n", "\r\n"), broken.chomp].each do |source|
      with_source(source) do |path|
        result = RubyVow::Analysis::ContractRepair.new.propose(
          path: path, target: "AccountMath.withdraw", counterexamples: [{ "balance" => 4, "amount" => 2 }])
        assert_equal "PROPOSED_REPAIR", result.fetch("status"), result.inspect
        rel = result.fetch("diff")[/^--- a\/(.+)$/, 1]
        patched = File.join(File.dirname(path), "patched.rbv")
        File.binwrite(patched, source)
        apply_diff = result.fetch("diff").gsub(rel, File.basename(patched))
        _stdout, stderr, status = Open3.capture3("git", "-c", "core.autocrlf=false", "apply", "-",
          stdin_data: apply_diff, binmode: true, chdir: File.dirname(path))
        assert status.success?, "git apply failed: #{stderr}"
        assert_equal result.fetch("candidate_sha256"), Digest::SHA256.file(patched).hexdigest
      ensure
        File.delete(patched) if patched && File.exist?(patched)
      end
    end
  end
end
