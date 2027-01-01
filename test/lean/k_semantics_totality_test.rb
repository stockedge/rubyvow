# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/verification/lean"

class KSemanticsTotalityTest < Minitest::Test
  LEAN_SOURCE = File.expand_path("../../lean/RubyVow/KSemantics.lean", __dir__)

  def test_finite_k_ir_ruby_observations_are_unique_and_correspond
    source = File.read(LEAN_SOURCE)
    checker = RubyVow::Verification::Lean.new
    result = checker.check(source, timeout_seconds: 180)

    assert result.fetch(:valid), result.fetch(:output)
    %w[RubyVow.Soundness.k_observations_total_unique RubyVow.Soundness.ir_observations_total_unique
      RubyVow.Soundness.ruby_observations_total_unique RubyVow.Soundness.k_ir_observations_correspond
      RubyVow.Soundness.k_ruby_observations_correspond RubyVow.Soundness.invalid_is_still_a_unique_observation
      RubyVow.Soundness.typed_k_ir_outcome_correspond
      RubyVow.Soundness.typed_bind_raised_propagates RubyVow.Soundness.typed_call_argument_raised_propagates
      RubyVow.Soundness.fullK_accept_three_way_observation_correspondence
      RubyVow.Soundness.typed_k_evaluation_is_normal RubyVow.Soundness.typed_integer_example_has_a_normal_observation
      RubyVow.Soundness.ill_typed_integer_add_has_no_derivation].each do |name|
      assert_match(/#{Regexp.escape(name)}['`]?(?: does not depend on any axioms| depends on axioms:)/i,
        result.fetch(:output), "missing Lean axiom audit for #{name}")
    end
    assert_empty result.fetch(:used_axioms) - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys
    refute_includes result.fetch(:output), "sorryAx"

    negative = checker.check(source + <<~LEAN, timeout_seconds: 180)
      theorem invalid_is_normal : Outcome.invalid = Outcome.normal (.integer 0) := by
        rfl
    LEAN
    refute negative.fetch(:valid), negative.fetch(:output)
    assert_match(/type mismatch|tactic .* failed|does not match/i, negative.fetch(:output))
  end
end
