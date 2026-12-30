# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require_relative "../../lib/rubyvow/verification/prism_bridge"

class PrismBridgeTest < Minitest::Test
  SOURCE = <<~RUBY
    class Account
      def self.add(n)
        n + 1
      end
    end
  RUBY

  ROWS = [
    { path: [], child_paths: [[0], [1]], ast_tag: "add", k_tag: "add", ir_tag: "add", output_tag: "add", payload: "+" },
    { path: [0], child_paths: [], ast_tag: "variable", k_tag: "variable", ir_tag: "variable", output_tag: "variable", payload: "n" },
    { path: [1], child_paths: [], ast_tag: "integer", k_tag: "integer", ir_tag: "integer", output_tag: "integer", payload: "1" }
  ].freeze

  def test_reparses_both_artifacts_and_kernel_checks_all_node_rows
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: ROWS)
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
    assert_equal 3, result.fetch(:row_count)
    assert_equal false, result.fetch(:promotion_eligible)
  end

  def test_emitted_target_metadata_and_exact_artifact_bytes_are_bound
    target = { class_name: "Account", method_name: "add", singleton: true, parameters: ["n"] }
    result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: target,
      translation_node_certificate: ROWS)
    assert_equal "KERNEL_CHECKED", result.fetch(:status), result.inspect
    assert_equal Digest::SHA256.hexdigest(SOURCE), result.fetch(:source_ruby_digest)
    assert_equal Digest::SHA256.hexdigest(SOURCE), result.fetch(:emitted_ruby_digest)

    wrong_signature = target.merge(parameters: ["other"])
    rejected = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, emitted_ruby: SOURCE, emitted_target: wrong_signature,
      translation_node_certificate: ROWS)
    assert_equal "REJECTED", rejected.fetch(:status)
    assert_equal "PRISM_TARGET_SIGNATURE_MISMATCH", rejected.dig(:errors, 0, :code)
  end

  def test_changed_payload_or_output_tag_is_rejected_before_lean
    changed_payload = Marshal.load(Marshal.dump(ROWS))
    changed_payload[2][:payload] = "2"
    payload_result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: changed_payload)
    assert_equal "REJECTED", payload_result.fetch(:status)
    assert_equal "PRISM_NODE_CERTIFICATE_MISMATCH", payload_result.dig(:errors, 0, :code)

    wrong_tag = Marshal.load(Marshal.dump(ROWS))
    wrong_tag[0][:output_tag] = "subtract"
    tag_result = RubyVow::Verification::PrismBridge.check_artifacts(
      source_ruby: SOURCE, generated_ruby: SOURCE, target: "Account.add", rows: wrong_tag)
    assert_equal "REJECTED", tag_result.fetch(:status)
  end

  def test_missing_parent_child_or_duplicate_path_is_rejected
    broken = Marshal.load(Marshal.dump(ROWS))
    broken[0][:child_paths] = [[0], [2]]
    result = RubyVow::Verification::PrismBridge.check_rows(broken)
    assert_equal "REJECTED", result.fetch(:status)
    assert_equal "PRISM_NODE_CERTIFICATE_INVALID", result.dig(:errors, 0, :code)

    duplicate = Marshal.load(Marshal.dump(ROWS))
    duplicate[2][:path] = [0]
    duplicate[2][:child_paths] = []
    result = RubyVow::Verification::PrismBridge.check_rows(duplicate)
    assert_equal "REJECTED", result.fetch(:status)
    assert_equal "PRISM_NODE_CERTIFICATE_INVALID", result.dig(:errors, 0, :code)
  end
end
