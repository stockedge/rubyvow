# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/verification/lean"

class T49IndependentLeanKernelTest < Minitest::Test
  def setup
    @lean = RubyVow::Verification::Lean.new
    @lean_source = File.expand_path("../../lean/RubyVow/Soundness.lean", __dir__)
    flunk "T49 requires a runnable Lean 4 kernel" unless lean_executable_available?
  end

  def test_minimal_integer_accept_soundness_file_replays_in_lean_kernel
    result = @lean.check(File.read(@lean_source))
    assert result[:valid], result[:output]
    assert_equal [], result[:used_axioms] - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys
    assert RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.values.all? { |type| result[:output].include?(type) }
    assert_includes result[:output], "RubyVow.Acceptance.accept_soundness"
    assert_includes result[:output], "RubyVow.Acceptance.normalize_preserves_evaluation"
    assert_includes result[:output], "RubyVow.Acceptance.equivalent_withdraw_body_is_valid"
    assert_includes result[:output], "RubyVow.Acceptance.accepted_domain_nonempty"
    assert_includes result[:output], "RubyVow.Acceptance.wrong_add_body_is_rejected"
    assert_includes result[:output], "RubyVow.Acceptance.scaled_withdraw_body_is_accepted"
    assert_includes result[:output], "RubyVow.Acceptance.scaled_withdraw_body_is_valid"

  end

  def test_always_true_or_false_acceptance_mutants_fail_the_kernel_positive_and_negative_controls
    source = File.read(@lean_source)
    accept_definition = "def accept (body : IntExpr) : Bool := decide (normalize body = expected)"
    assert_includes source, accept_definition

    always_true = source.sub(accept_definition, "def accept (_body : IntExpr) : Bool := true")
    refute_equal source, always_true, "always-true acceptance mutation did not reach the source"
    true_result = @lean.check(always_true)
    refute true_result[:valid], true_result[:output]
    assert_match(/rfl failed|type mismatch/i, true_result[:output])

    always_false = source.sub(accept_definition, "def accept (_body : IntExpr) : Bool := false")
    refute_equal source, always_false, "always-false acceptance mutation did not reach the source"
    false_result = @lean.check(always_false)
    refute false_result[:valid], false_result[:output]
    assert_match(/rfl failed|type mismatch/i, false_result[:output])
  end

  def test_type_invalid_proof_cannot_pass_kernel_recheck
    result = @lean.check("import Std\ntheorem false_is_true : False := by\n  exact True.intro\n")
    refute result[:valid]
    assert_match(/type mismatch|tactic 'exact' failed/i, result[:output])
  end

  def test_sorry_is_not_an_accepted_proof
    result = @lean.check("import Std\ntheorem false_is_true : False := by\n  sorry\n")
    refute result[:valid]
    assert_match(/sorry|declaration uses 'sorry'/i, result[:output])
  end

  private

  def lean_executable_available?
    configured = ENV["RUBYVOW_LEAN"]
    return File.file?(configured) if configured && !configured.empty?
    default = File.join(ENV.fetch("USERPROFILE", ""), ".elan", "toolchains", "leanprover--lean4---v4.37.1", "bin", "lean.exe")
    File.file?(default) || system("lean", "--version", out: File::NULL, err: File::NULL)
  end
end
