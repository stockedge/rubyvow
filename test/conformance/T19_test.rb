# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "digest"
require_relative "../../lib/rubyvow/verification/lean"
require_relative "../../lib/rubyvow/evidence_checker"
require_relative "../../lib/rubyvow/core"

class T19LeanEvidenceTest < Minitest::Test
  def setup
    @lean = RubyVow::Verification::Lean.new
  end

  def test_valid_closed_proof_is_kernel_checked
    result = @lean.check("import Std\ntheorem closed_true : True := by trivial\n")
    assert result[:valid], result[:output]
  end

  def test_sorry_and_axiom_escape_hatches_are_refused
    sorry = @lean.check("import Std\ntheorem fake : False := by\n  sorry\n")
    axiom = @lean.check("import Std\naxiom fake : False\ntheorem fake_is_true : False := fake\n")
    refute sorry[:valid]
    refute axiom[:valid]
    assert_match(/escape hatch|unapproved theorem axioms/, sorry[:output])
    assert_match(/escape hatch|unapproved theorem axioms/, axiom[:output])
  end

  def test_wrong_proof_is_rejected_by_kernel
    result = @lean.check("import Std\ntheorem false_is_true : False := by\n  exact True.intro\n")
    refute result[:valid]
  end

  def test_valid_proof_of_another_proposition_cannot_satisfy_source_claim
    report, path = source_report(nil)
    obligation = report.fetch("obligations").fetch(0)
    wrong_theorem = "import Std\ntheorem rubyvow_post_1 (x : Int) (hpre : True) : True := by trivial\n"
    obligation.fetch("evidence")["lean_source"] = wrong_theorem
    obligation["artifact_digest"] = Digest::SHA256.hexdigest(wrong_theorem)
    result = RubyVow::EvidenceChecker.verify(path, report)
    refute result[:valid]
    assert_includes result[:errors], "PROOF_KERNEL_REPLAY_FAILED:Policy.value:ensures:1"
  ensure
    File.delete(path) if path && File.file?(path)
  end

  def test_missing_or_sorry_proof_artifact_is_rejected
    report, path = source_report(nil)
    missing = RubyVow::EvidenceChecker.verify(path, report)
    assert_includes missing[:errors], "PROOF_ARTIFACT_MISSING_OR_TAMPERED:Policy.value:ensures:1"
    source = "import Std\ntheorem rubyvow_post_1 : (7 = 7) := by\n  sorry\n"
    report["obligations"][0].fetch("evidence")["lean_source"] = source
    report["obligations"][0]["artifact_digest"] = Digest::SHA256.hexdigest(source)
    sorry = RubyVow::EvidenceChecker.verify(path, report)
    refute sorry[:valid]
    assert_includes sorry[:errors], "PROOF_KERNEL_REPLAY_FAILED:Policy.value:ensures:1"
  ensure
    File.delete(path) if path && File.file?(path)
  end

  def test_indirect_unapproved_axiom_is_rejected_during_replay
    source = "import Std\naxiom hidden : ∀ x : Int, x = x\ntheorem rubyvow_post_1 (x : Int) : x = x := hidden x\n"
    proof = @lean.check(source)
    refute proof[:valid]
    assert_match(/unapproved theorem axioms/, proof[:output])
  end

  private

  def source_report(proof)
    dir = Dir.mktmpdir("rubyvow-t19")
    path = File.join(dir, "policy.rbv")
    File.write(path, <<~RUBY)
      # rubyvow: 1
      class Policy
        verified def self.value(x: Integer) -> Integer
          pure
          ensures result == 7
          7
        end
      end
    RUBY
    source = RubyVow::EvidenceChecker.expected_from_source(path)
    evidence = { "witness" => { "x" => 0 } }
    evidence["lean_source"] = proof if proof
    obligation = { "id" => "Policy.value:ensures:1", "claim" => "requires -> result == 7", "status" => "PROVED",
      "scope" => "ir", "backend" => "lean", "assurance" => "kernel_checked", "basis" => "relative_to_tcb",
      "source_digest" => source[:digest], "spec_digest" => "spec", "artifact_digest" => proof && Digest::SHA256.hexdigest(proof), "evidence" => evidence }
    [{ "target" => ["Policy.value"], "policy_digest" => source[:digest], "expected_keys" => [obligation["id"]],
      "checked_keys" => [obligation["id"]], "obligations" => [obligation] }, path]
  end
end
