# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "digest"
require_relative "../../tools/trusted_candidate_replay"

class TrustedCandidateReplayTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)

  def test_candidate_source_is_regenerated_and_replayed_without_execution_or_promotion
    Dir.mktmpdir("rubyvow-candidate-replay") do |workspace|
      candidate = File.join(workspace, "candidate")
      trusted = File.join(workspace, "trusted")
      FileUtils.mkdir_p([candidate, trusted])
      source = File.join(candidate, "withdraw.rbv")
      marker = File.join(candidate, "candidate-code-ran")
      original = File.read(File.join(ROOT, "examples", "verified_withdraw.rbv"))
      File.write(source, original)
      File.write(File.join(trusted, "withdraw.rbv"), original)
      File.write(File.join(candidate, "candidate_payload.rb"), "File.write(#{marker.inspect}, 'ran')\n")
      candidate_inventory = inventory_for(candidate)
      trusted_inventory = inventory_for(trusted)
      inventory_digest = inventory_digest_for(candidate_inventory)

      receipt = RubyVowTrustedCandidateReplay.replay(candidate_root: candidate,
        trusted_root: trusted,
        source_relative_path: "withdraw.rbv", trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest,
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
      assert receipt.fetch("protected_baseline").fetch("valid")
      assert_equal "exact trusted pre-change targets", receipt.dig("protected_receipt_scope", "target_set")
      assert_includes receipt.fetch("scope"), "local replay does not approve spec changes"
      assert_equal [], receipt.dig("protected_baseline", "approved_exclusions")
      assert_match(/\A[0-9a-f]{64}\z/, receipt.dig("protected_baseline", "baseline_digest"))
      assert_match(/\A[0-9a-f]{64}\z/, receipt.fetch("candidate_replay_digest"))
      assert_operator receipt.fetch("proof_ref").length, :>, 0
      assert_equal "withdraw.rbv", receipt.dig("input_manifest", 0, "path")
      refute File.exist?(marker)
      refute receipt.to_s.include?("File.write")
    end
  end

  def test_unsafe_and_non_rubyvow_paths_are_rejected_before_replay
    Dir.mktmpdir("rubyvow-candidate-replay") do |candidate|
      trusted = File.join(candidate, "trusted")
      FileUtils.mkdir_p(trusted)
      File.write(File.join(candidate, "ordinary.rb"), "File.write('candidate-ran', 'yes')\n")
      File.write(File.join(candidate, "changed.rbv"), "module Candidate; end\n")
      File.write(File.join(trusted, "changed.rbv"), "module Candidate; end\n")
      candidate_inventory = inventory_for(candidate).reject { |item| item.fetch("path").start_with?("trusted/") }
      trusted_inventory = inventory_for(trusted)
      base = { candidate_root: candidate, trusted_root: trusted, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory),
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
      trusted = File.join(candidate, "trusted")
      FileUtils.mkdir_p(trusted)
      marker = File.join(candidate, "candidate-code-ran")
      File.write(File.join(candidate, "untrusted.rbv"), "File.write(#{marker.inspect}, 'ran')\n")
      File.write(File.join(trusted, "untrusted.rbv"), "File.write(#{marker.inspect}, 'ran')\n")
      candidate_inventory = inventory_for(candidate).reject { |item| item.fetch("path").start_with?("trusted/") }
      trusted_inventory = inventory_for(trusted)
      receipt = RubyVowTrustedCandidateReplay.replay(candidate_root: candidate,
        trusted_root: trusted,
        source_relative_path: "untrusted.rbv", trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory),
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
    assert_includes receipt.fetch("reason_codes"), "PROTECTED_BASELINE_UNAVAILABLE"
    assert_nil receipt.fetch("protected_receipt_scope")

    no_baseline = RubyVowTrustedCandidateReplay.receipt(
      report.merge("translation_certificate_replay" => { "status" => "CANDIDATE_REPLAYED" }),
      { "generated_artifacts" => [] }, "withdraw.rbv", "s" * 64, "a" * 40, "b" * 40, "i" * 64)
    assert_equal "CONDITIONAL", no_baseline.fetch("status")
    refute no_baseline.fetch("complete")
    refute no_baseline.fetch("promotion_eligible")
    assert_includes no_baseline.fetch("reason_codes"), "PROTECTED_BASELINE_UNAVAILABLE"
  end

  def test_prechange_scope_rejects_dropped_target_and_candidate_supplied_exclusion
    Dir.mktmpdir("rubyvow-protected-baseline") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      trusted_source = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            requires value >= 0
            ensures result >= 0
            value
          end
        end
      RBV
      File.write(File.join(trusted, "policy.rbv"), trusted_source)
      File.write(File.join(candidate, "policy.rbv"), "# rubyvow: 1\nclass ProtectedPolicy; end\n")
      File.write(File.join(candidate, ".rubyvow-scope.json"), JSON.generate({ "approved_exclusions" => [
        { "path" => "policy.rbv", "target" => "ProtectedPolicy.allow" }
      ] }))
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)
      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      refute result.fetch("valid")
      assert_includes result.fetch("errors"), "BASELINE_TARGET_DROPPED"
      assert_equal [{ "path" => "policy.rbv", "target" => "ProtectedPolicy.allow" }], result.fetch("missing_targets")
      assert_equal [], result.fetch("approved_exclusions")
      refute result.fetch("baseline_digest").nil?
    end
  end

  def test_prechange_scope_rejects_dropped_contract_or_exit_and_binds_pins
    Dir.mktmpdir("rubyvow-protected-baseline") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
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
      RBV
      changed = original.sub("ensures result >= 0", "ensures result == value")
        .sub("raise ArgumentError", "0")
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), changed)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)
      trusted_digest = inventory_digest_for(trusted_inventory)
      base = { trusted_root: trusted, candidate_root: candidate,
        trusted_commit: "a" * 40, candidate_commit: "b" * 40,
        trusted_inventory: trusted_inventory, trusted_inventory_digest: trusted_digest,
        candidate_inventory: candidate_inventory, candidate_inventory_digest: inventory_digest_for(candidate_inventory) }
      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(**base)
      refute result.fetch("valid")
      assert_includes result.fetch("errors"), "BASELINE_CLAUSE_DROPPED"
      assert_includes result.fetch("errors"), "BASELINE_EXIT_DROPPED"
      assert_equal trusted_digest, result.fetch("trusted_inventory_sha256")

      bad_pin = RubyVow::Soundness::ProtectedSourceBaseline.compare(**base.merge(trusted_inventory_digest: "f" * 64))
      refute bad_pin.fetch("valid")
      assert bad_pin.fetch("errors").any? { |error| error.start_with?("PROTECTED_BASELINE_INVALID:") }
    end
  end

  def test_prechange_scope_rejects_extra_targets_changed_clauses_and_policy_mode
    Dir.mktmpdir("rubyvow-protected-baseline") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = verified_source("ProtectedPolicy", "allow")
      changed = original.sub("verified def", "total def")
        .sub("ensures result >= 0", "ensures result >= 0\n      ensures result >= value")
      changed = changed.sub(/\nend\n?\z/, <<~RBV)

          verified def self.extra(value: Integer) -> Integer
            ensures result == value
            value
          end
        end
      RBV
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), changed)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)

      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      refute result.fetch("valid")
      assert_includes result.fetch("errors"), "BASELINE_TARGET_ADDED"
      assert_includes result.fetch("errors"), "BASELINE_POLICY_CHANGED"
      assert_includes result.fetch("errors"), "BASELINE_CLAUSE_ADDED"
      assert_equal [{ "path" => "policy.rbv", "target" => "ProtectedPolicy.extra" }], result.fetch("added_targets")
      assert_equal ["verified"], result.fetch("changed_policies").map { |item| item.fetch("trusted") }
      assert_equal ["total"], result.fetch("changed_policies").map { |item| item.fetch("candidate") }
    end
  end

  def test_prechange_scope_rejects_changed_inline_parameter_and_return_types
    Dir.mktmpdir("rubyvow-protected-signature") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            requires value >= 0
            ensures result >= 0
            value
          end
        end
      RBV
      [original.sub("value: Integer", "value: Bool"), original.sub("-> Integer", "-> Bool")].each do |changed|
        File.write(File.join(trusted, "policy.rbv"), original)
        File.write(File.join(candidate, "policy.rbv"), changed)
        trusted_inventory = inventory_for(trusted)
        candidate_inventory = inventory_for(candidate)
        result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
          trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
          candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
          trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
          candidate_inventory_digest: inventory_digest_for(candidate_inventory))

        refute result.fetch("valid"), result.inspect
        assert_includes result.fetch("errors"), "BASELINE_SIGNATURE_CHANGED"
        assert_equal [{ "path" => "policy.rbv", "target" => "ProtectedPolicy.allow" }],
          result.fetch("changed_signatures")
      end
    end
  end

  def test_prechange_scope_binds_every_line_of_multiline_parameters
    Dir.mktmpdir("rubyvow-protected-multiline-signature") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(
            left: Integer,
            right: Integer
          ) -> Integer
            requires left >= 0
            requires right >= 0
            ensures result >= 0
            left + right
          end
        end
      RBV
      changed = original.sub("right: Integer", "right: Bool")
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), changed)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)
      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      refute result.fetch("valid"), result.inspect
      assert_includes result.fetch("errors"), "BASELINE_SIGNATURE_CHANGED"
      assert_equal [{ "path" => "policy.rbv", "target" => "ProtectedPolicy.allow" }],
        result.fetch("changed_signatures")
    end
  end

  def test_candidate_and_recomputed_expected_source_cannot_override_protected_scope
    Dir.mktmpdir("rubyvow-protected-caller-boundary") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      trusted_source = verified_source("ProtectedPolicy", "allow")
      candidate_source = trusted_source.sub("verified def", "total def")
        .sub("ensures result >= 0", "ensures result >= 0\n      ensures result >= value")
        .sub(/\nend\n?\z/, <<~RBV)

            verified def self.extra(value: Integer) -> Integer
              ensures result == value
              value
            end
          end
        RBV
      File.write(File.join(trusted, "policy.rbv"), trusted_source)
      File.write(File.join(candidate, "policy.rbv"), candidate_source)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)
      checker_calls = 0
      fake_check = lambda do |_path, **_options|
        checker_calls += 1
        { status: "SMT_VALID", target: ["ProtectedPolicy.allow", "ProtectedPolicy.extra"],
          candidate_replay: { status: "CANDIDATE_REPLAYED", valid: true },
          translation_certificate_replay: { status: "CANDIDATE_REPLAYED" } }
      end

      result = with_core_check(fake_check) do
        RubyVowTrustedCandidateReplay.replay(candidate_root: candidate, trusted_root: trusted,
          source_relative_path: "policy.rbv", trusted_commit: "a" * 40, candidate_commit: "b" * 40,
          trusted_inventory: trusted_inventory, trusted_inventory_digest: inventory_digest_for(trusted_inventory),
          candidate_inventory: candidate_inventory, candidate_inventory_digest: inventory_digest_for(candidate_inventory),
          # The caller recomputes this digest from the changed candidate.
          expected_source_digest: Digest::SHA256.file(File.join(candidate, "policy.rbv")).hexdigest)
      end

      assert_equal "REJECTED", result.fetch("status")
      assert_includes result.fetch("reason_codes"), "PROTECTED_BASELINE_MISMATCH"
      assert_includes result.dig("protected_baseline", "errors"), "BASELINE_TARGET_ADDED"
      assert_includes result.dig("protected_baseline", "errors"), "BASELINE_POLICY_CHANGED"
      assert_includes result.dig("protected_baseline", "errors"), "BASELINE_CLAUSE_ADDED"
      assert_equal 0, checker_calls, "local replay must not establish an unapproved protected scope"
    end
  end

  def test_protected_scope_allows_body_refactoring_that_keeps_the_same_return_obligation
    Dir.mktmpdir("rubyvow-protected-refactor") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = verified_source("ProtectedPolicy", "allow")
      refactored = original.sub("    value\n", "    if value >= 0\n      return value\n    else\n      value\n    end\n")
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), refactored)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)

      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      assert result.fetch("valid"), result.inspect
      assert_empty result.fetch("errors")
    end
  end

  def test_protected_scope_rejects_reduced_call_and_exit_occurrence_counts
    Dir.mktmpdir("rubyvow-protected-occurrences") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      trusted_source = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.calls(value: Integer) -> Integer
            ensures result >= 0
            if value == 0
              helper(value)
            else
              helper(value)
            end
          end

          verified def self.exits(value: Integer) -> Integer
            ensures result >= 0
            if value == 0
              return value
            else
              return value
            end
          end
        end
      RBV
      candidate_source = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.calls(value: Integer) -> Integer
            ensures result >= 0
            helper(value)
          end

          verified def self.exits(value: Integer) -> Integer
            ensures result >= 0
            return value
          end
        end
      RBV
      File.write(File.join(trusted, "policy.rbv"), trusted_source)
      File.write(File.join(candidate, "policy.rbv"), candidate_source)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)

      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      refute result.fetch("valid")
      assert_includes result.fetch("errors"), "BASELINE_CALL_EDGE_DROPPED"
      assert_includes result.fetch("errors"), "BASELINE_EXIT_DROPPED"
    end
  end

  def test_protected_scope_accepts_complete_branch_coverage_for_trusted_path
    Dir.mktmpdir("rubyvow-protected-occurrence-refactor") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            ensures result >= 0
            helper(value)
          end
        end
      RBV
      expanded = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            ensures result >= 0
            if value == 0
              helper(value)
            else
              helper(value)
            end
          end
        end
      RBV
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), expanded)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)

      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      assert result.fetch("valid"), result.inspect
      assert_empty result.fetch("errors")
    end
  end

  def test_protected_scope_rejects_call_moved_to_only_one_branch
    Dir.mktmpdir("rubyvow-protected-one-branch-call") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            ensures result >= 0
            helper(value)
          end
        end
      RBV
      changed = original.sub("helper(value)", "if value == 0\n      helper(value)\n    else\n      value\n    end")
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), changed)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)

      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      refute result.fetch("valid"), result.inspect
      assert_includes result.fetch("errors"), "BASELINE_CALL_EDGE_DROPPED"
      assert_includes result.fetch("errors"), "BASELINE_CALL_EDGE_ADDED"
      assert_equal [{ "condition" => "value == 0", "branch" => "true" }],
        result.fetch("added_call_edges").first.dig("record", "path")
    end
  end

  def test_protected_scope_preserves_duplicate_call_obligation_counts
    Dir.mktmpdir("rubyvow-protected-duplicate-calls") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            ensures result >= 0
            helper(value)
            helper(value)
          end
        end
      RBV
      [1, 3].each do |count|
        body_call = "    helper(value)"
        changed = original.sub("#{body_call}\n#{body_call}", Array.new(count, body_call).join("\n"))
        File.write(File.join(trusted, "policy.rbv"), original)
        File.write(File.join(candidate, "policy.rbv"), changed)
        trusted_inventory = inventory_for(trusted)
        candidate_inventory = inventory_for(candidate)
        result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
          trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
          candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
          trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
          candidate_inventory_digest: inventory_digest_for(candidate_inventory))

        refute result.fetch("valid"), result.inspect
        expected = count == 1 ? "BASELINE_CALL_EDGE_DROPPED" : "BASELINE_CALL_EDGE_ADDED"
        assert_includes result.fetch("errors"), expected
      end
    end
  end

  def test_protected_scope_tracks_calls_after_conditional_return_on_fallthrough_path
    Dir.mktmpdir("rubyvow-protected-fallthrough-call") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            ensures result >= 0
            if value == 0
              return value
            end
            helper(value)
          end
        end
      RBV
      changed = original.sub("            end\n            helper(value)",
        "            else\n              helper(value)\n            end")
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), changed)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)
      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      assert result.fetch("valid"), result.inspect
    end
  end

  def test_protected_scope_allows_expression_only_implementation_change
    Dir.mktmpdir("rubyvow-protected-expression-refactor") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      original = <<~RBV
        # rubyvow: 1
        class ProtectedPolicy
          verified def self.allow(value: Integer) -> Integer
            ensures result >= 0
            value
          end
        end
      RBV
      changed = original.sub("            value\n", "            value + 0\n")
      File.write(File.join(trusted, "policy.rbv"), original)
      File.write(File.join(candidate, "policy.rbv"), changed)
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)

      result = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted, candidate_root: candidate, trusted_commit: "a" * 40,
        candidate_commit: "b" * 40, trusted_inventory: trusted_inventory,
        trusted_inventory_digest: inventory_digest_for(trusted_inventory), candidate_inventory: candidate_inventory,
        candidate_inventory_digest: inventory_digest_for(candidate_inventory))

      assert result.fetch("valid"), result.inspect
      assert_empty result.fetch("errors")
    end
  end

  def test_replay_visits_every_target_bearing_source_and_target
    Dir.mktmpdir("rubyvow-all-target-replay") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      first = verified_source("FirstPolicy", "first")
      second = verified_source("SecondPolicy", "second")
      %w[first.rbv second.rbv].zip([first, second]).each do |name, source|
        File.write(File.join(trusted, name), source)
        File.write(File.join(candidate, name), source)
      end
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)
      checked = []
      fake_check = lambda do |path, **_options|
        relative = File.basename(path)
        checked << relative
        target = relative == "first.rbv" ? "FirstPolicy.first" : "SecondPolicy.second"
        { status: "SMT_VALID", target: [target], policy_digest: "p" * 64,
          expected_keys: ["#{target}:ensures"], checked_keys: ["#{target}:ensures"],
          goal_digest: "g" * 64, proof_ref: [{ obligation_id: target, artifact_digest: "a" * 64 }],
          obligations: [], translation_checks: [], tcb: [],
          candidate_replay: { status: "CANDIDATE_REPLAYED", valid: true, errors: [] },
          translation_certificate_replay: { status: "CANDIDATE_REPLAYED" } }
      end

      receipt = with_core_check(fake_check) do
        RubyVowTrustedCandidateReplay.replay(candidate_root: candidate, trusted_root: trusted,
          source_relative_path: "first.rbv", trusted_commit: "a" * 40, candidate_commit: "b" * 40,
          trusted_inventory: trusted_inventory, trusted_inventory_digest: inventory_digest_for(trusted_inventory),
          candidate_inventory: candidate_inventory, candidate_inventory_digest: inventory_digest_for(candidate_inventory),
          expected_source_digest: candidate_inventory.find { |item| item.fetch("path") == "first.rbv" }.fetch("sha256"))
      end

      assert_equal %w[first.rbv second.rbv], checked.sort
      assert_equal "CANDIDATE_REPLAYED", receipt.fetch("status"), receipt.inspect
      assert_equal %w[first.rbv second.rbv], receipt.fetch("required_sources")
      assert_equal %w[FirstPolicy.first SecondPolicy.second], receipt.fetch("target")
      assert_equal 2, receipt.fetch("source_results").length
    end
  end

  def test_single_source_success_cannot_hide_another_target_source_failure
    Dir.mktmpdir("rubyvow-all-target-replay") do |workspace|
      trusted = File.join(workspace, "trusted")
      candidate = File.join(workspace, "candidate")
      FileUtils.mkdir_p([trusted, candidate])
      { "first.rbv" => verified_source("FirstPolicy", "first"),
        "second.rbv" => verified_source("SecondPolicy", "second") }.each do |name, source|
        File.write(File.join(trusted, name), source)
        File.write(File.join(candidate, name), source)
      end
      trusted_inventory = inventory_for(trusted)
      candidate_inventory = inventory_for(candidate)
      fake_check = lambda do |path, **options|
        relative = File.basename(path)
        target = relative == "first.rbv" ? "FirstPolicy.first" : "SecondPolicy.second"
        if relative == "first.rbv"
          { status: "SMT_VALID", target: [target], policy_digest: "p" * 64,
            expected_keys: [], checked_keys: [], goal_digest: "g" * 64, proof_ref: [], obligations: [],
            translation_checks: [], tcb: [], candidate_replay: { status: "CANDIDATE_REPLAYED", valid: true, errors: [] },
            translation_certificate_replay: { status: "CANDIDATE_REPLAYED" } }
        else
          { status: "UNKNOWN", target: [target], errors: [{ "code" => "FIXTURE_FAILURE" }],
            candidate_replay: { status: "CANDIDATE_REJECTED", valid: false, errors: ["FIXTURE_FAILURE"] },
            translation_certificate_replay: { status: "NOT_REPLAYED" } }
        end
      end

      receipt = with_core_check(fake_check) do
        RubyVowTrustedCandidateReplay.replay(candidate_root: candidate, trusted_root: trusted,
          source_relative_path: "first.rbv", trusted_commit: "a" * 40, candidate_commit: "b" * 40,
          trusted_inventory: trusted_inventory, trusted_inventory_digest: inventory_digest_for(trusted_inventory),
          candidate_inventory: candidate_inventory, candidate_inventory_digest: inventory_digest_for(candidate_inventory),
          expected_source_digest: candidate_inventory.find { |item| item.fetch("path") == "first.rbv" }.fetch("sha256"))
      end

      assert_equal "UNKNOWN", receipt.fetch("status")
      assert_includes receipt.fetch("reason_codes"), "ALL_TARGET_REPLAY_INCOMPLETE"
      assert_equal %w[first.rbv second.rbv], receipt.fetch("required_sources")
      assert_equal "second.rbv", receipt.fetch("source_results").last.fetch("path")
    end
  end

  private

  def inventory_for(root)
    Dir.glob(File.join(root, "**", "*"), File::FNM_DOTMATCH).select { |path| File.file?(path) }.map do |path|
      relative = path.delete_prefix(root + File::SEPARATOR).tr("\\", "/")
      { "path" => relative, "bytes" => File.size(path), "sha256" => Digest::SHA256.file(path).hexdigest }
    end.sort_by { |entry| entry.fetch("path") }
  end

  def inventory_digest_for(inventory)
    RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(inventory)
  end

  def verified_source(owner, method)
    <<~RBV
      # rubyvow: 1
      class #{owner}
        verified def self.#{method}(value: Integer) -> Integer
          ensures result >= 0
          value
        end
      end
    RBV
  end

  def with_core_check(fake_check)
    singleton = RubyVow::Core.singleton_class
    singleton.alias_method(:__trusted_replay_original_check, :check)
    singleton.define_method(:check, &fake_check)
    yield
  ensure
    singleton.alias_method(:check, :__trusted_replay_original_check)
    singleton.remove_method(:__trusted_replay_original_check)
  end
end
