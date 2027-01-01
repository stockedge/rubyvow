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
