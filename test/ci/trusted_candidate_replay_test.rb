# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "digest"
require_relative "../../tools/trusted_candidate_replay"

class TrustedCandidateReplayTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)

  def test_candidate_source_is_regenerated_and_replayed_without_execution_or_promotion
    Dir.mktmpdir("rubyvow-candidate-replay") do |candidate|
      source = File.join(candidate, "withdraw.rbv")
      marker = File.join(candidate, "candidate-code-ran")
      original = File.read(File.join(ROOT, "examples", "verified_withdraw.rbv"))
      File.write(source, original)
      File.write(File.join(candidate, "candidate_payload.rb"), "File.write(#{marker.inspect}, 'ran')\n")
      inventory = Dir.children(candidate).sort.map do |name|
        path = File.join(candidate, name)
        { "path" => name, "bytes" => File.size(path), "sha256" => Digest::SHA256.file(path).hexdigest }
      end
      inventory_digest = Digest::SHA256.hexdigest(JSON.generate(inventory))

      receipt = RubyVowTrustedCandidateReplay.replay(candidate_root: candidate,
        source_relative_path: "withdraw.rbv", trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, candidate_inventory_digest: inventory_digest,
        expected_source_digest: Digest::SHA256.file(source).hexdigest)

      assert_equal "CANDIDATE_REPLAYED", receipt.fetch("status"), receipt.inspect
      assert_equal 3, receipt.fetch("schema")
      assert receipt.fetch("complete")
      assert receipt.fetch("candidate_proof_replay")
      refute receipt.fetch("promotion_eligible")
      refute receipt.fetch("release_promotion")
      assert_equal "CANDIDATE_REPLAYED", receipt.fetch("replay_result")
      assert_equal "CANDIDATE_REPLAYED", receipt.fetch("translation_replay_status")
      assert_empty receipt.fetch("reason_codes")
      assert_equal "a" * 40, receipt.fetch("trusted_checkout")
      assert_equal "b" * 40, receipt.fetch("candidate_checkout")
      assert_equal inventory_digest, receipt.fetch("candidate_inventory_digest")
      assert_match(/\A[0-9a-f]{64}\z/, receipt.fetch("candidate_replay_digest"))
      assert_operator receipt.fetch("proof_ref").length, :>, 0
      assert_equal "withdraw.rbv", receipt.dig("input_manifest", 0, "path")
      refute File.exist?(marker)
      refute receipt.to_s.include?("File.write")
    end
  end

  def test_unsafe_and_non_rubyvow_paths_are_rejected_before_replay
    Dir.mktmpdir("rubyvow-candidate-replay") do |candidate|
      File.write(File.join(candidate, "ordinary.rb"), "File.write('candidate-ran', 'yes')\n")
      File.write(File.join(candidate, "changed.rbv"), "module Candidate; end\n")
      base = { candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, candidate_inventory_digest: "c" * 64,
        expected_source_digest: Digest::SHA256.file(File.join(candidate, "ordinary.rb")).hexdigest }
      traversal = RubyVowTrustedCandidateReplay.replay(**base, source_relative_path: "../outside.rbv")
      ordinary = RubyVowTrustedCandidateReplay.replay(**base, source_relative_path: "ordinary.rb")
      mismatch = RubyVowTrustedCandidateReplay.replay(**base, source_relative_path: "changed.rbv",
        expected_source_digest: "d" * 64)
      assert_equal "REJECTED", traversal.fetch("status")
      assert_includes traversal.fetch("reason_codes"), "CANDIDATE_SOURCE_INVALID"
      assert_equal "REJECTED", ordinary.fetch("status")
      assert_includes ordinary.fetch("reason_codes"), "CANDIDATE_SOURCE_INVALID"
      assert_equal "REJECTED", mismatch.fetch("status")
      assert_includes mismatch.fetch("reason_codes"), "CANDIDATE_INVENTORY_SOURCE_MISMATCH"
      refute File.exist?(File.join(candidate, "candidate-ran"))
    end
  end

  def test_parseable_candidate_code_is_never_executed
    Dir.mktmpdir("rubyvow-candidate-replay") do |candidate|
      marker = File.join(candidate, "candidate-code-ran")
      File.write(File.join(candidate, "untrusted.rbv"), "File.write(#{marker.inspect}, 'ran')\n")
      receipt = RubyVowTrustedCandidateReplay.replay(candidate_root: candidate,
        source_relative_path: "untrusted.rbv", trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, candidate_inventory_digest: "c" * 64,
        expected_source_digest: Digest::SHA256.file(File.join(candidate, "untrusted.rbv")).hexdigest)
      refute_equal "CANDIDATE_REPLAYED", receipt.fetch("status")
      refute File.exist?(marker)
    end
  end

  def test_rejected_translation_replay_stays_conditional_and_non_promoting
    report = {
      "target" => ["AccountMath.withdraw"], "policy_digest" => "p" * 64,
      "expected_keys" => [], "checked_keys" => [], "goal_digest" => "g" * 64,
      "proof_ref" => [], "obligations" => [], "tcb" => [],
      "translation_certificate_replay" => { "status" => "REJECTED" }
    }
    receipt = RubyVowTrustedCandidateReplay.receipt(report, { "generated_artifacts" => [] },
      "withdraw.rbv", "s" * 64, "a" * 40, "b" * 40, "i" * 64)

    assert_equal "CONDITIONAL", receipt.fetch("status")
    assert_equal "CANDIDATE_IR_REPLAYED", receipt.fetch("replay_result")
    refute receipt.fetch("complete")
    refute receipt.fetch("promotion_eligible")
    refute receipt.fetch("release_promotion")
    assert_includes receipt.fetch("reason_codes"), "TRANSLATION_REPLAY_INCOMPLETE"
  end
end
