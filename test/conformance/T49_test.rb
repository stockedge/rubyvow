# frozen_string_literal: true

require "minitest/autorun"
require "tempfile"
require_relative "../../lib/rubyvow/verification/lean"
require_relative "../../lib/rubyvow/verification/full_k_proof"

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

  def test_full_k_acceptance_composes_with_real_bridge_certificate_and_rejects_mismatch
    source = full_k_bridge_source
    result = @lean.check(source)

    assert result[:valid], result[:output]
    assert_includes result[:output], 'RubyVow.PrismBridge.fullK_accept_with_translation_sound'
    assert_includes result[:output], 'T49Bridge.positive_full_k_acceptance'
    assert_includes result[:output], 'T49Bridge.positive_full_k_soundness'
    assert_includes result[:output], 'T49Bridge.mismatched_translation_is_rejected'
    assert_equal [], result[:used_axioms] - RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.keys
  end

  def test_generated_withdraw_proof_composes_independent_translation_and_full_k_acceptance
    source_path = File.expand_path("../../examples/verified_withdraw.rbv", __dir__)
    proof = RubyVow::Verification::FullKProof.prove(source_path)

    assert_equal "PROVED", proof[:status], proof[:errors].inspect
    method = proof.fetch(:methods).fetch(0)
    assert_equal "PROVED", method[:status], method[:errors].inspect
    assert_equal "KERNEL_CHECKED", method[:bridge_status]
    assert_includes method.fetch(:proof), "def rubyvowBridgeSource : BridgeExpr"
    assert_includes method.fetch(:proof), "def rubyvowBridgeOutput : BridgeExpr"
    assert_includes method.fetch(:proof), "theorem rubyvowTranslationValid"
    assert_includes method.fetch(:proof), "theorem rubyvowFullKTranslationComposition"
    assert_includes method.fetch(:proof), "fullK_accept_with_translation_sound"
    refute_includes method.fetch(:used_axioms), "sorryAx"

    changed_source = File.read(source_path).sub("ensures result >= 0", "ensures result >= balance")
    refute_equal File.read(source_path), changed_source
    Tempfile.create(["t49-full-k-negative-", ".rbv"]) do |file|
      file.write(changed_source)
      file.flush
      rejected = RubyVow::Verification::FullKProof.prove(file.path)
      refute_equal "PROVED", rejected[:status]
      assert_includes rejected.fetch(:methods).fetch(0).fetch(:errors), "LEAN_KERNEL_REJECTED"
    end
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

  def full_k_bridge_source
    semantics = File.read(File.expand_path('../../lean/RubyVow/KSemantics.lean', __dir__))
    bridge = File.read(File.expand_path('../../lean/RubyVow/PrismBridge.lean', __dir__))
      .sub(/^import RubyVow\.KSemantics\s*/, '')
    generated_certificate = <<~LEAN
      namespace T49Bridge
      open RubyVow.Soundness RubyVow.PrismBridge

      def functions : StaticCall := fun _ _ => .invalid
      def contract : FullKContract := {
        preconditions := [], ensures := [.boolean true], fails := [], ensuresOn := []
      }
      def policy : FullKPolicy := {
        requiredTargets := ["Bridge.constant"], parameterShapes := [],
        admitted := fun environment => environment = [], requiresTotal := true
      }
      def translation : TranslationCertificate := {
        source := .integer 7, output := .integer 7,
        sourceK := .integer 7, outputIR := .integer 7,
        rows := flatten (.integer 7)
      }
      theorem translation_is_valid : certificateValid translation := by
        simp [certificateValid, translation, toK, lower, flatten, flattenAt, rowAt]
      def generatedCertificate : FullKCertificate functions policy translation.sourceK
          contract translation.outputIR where
        targetKeys := ["Bridge.constant"]
        admissionExact := by
          intro environment
          cases environment with
          | nil => simp [policy, bindingsMatchShapes]
          | cons binding rest => simp [policy, bindingsMatchShapes]
        contractAllowed := by
          intro environment _ _ outcome observed
          simp only [observationsIR, List.mem_singleton] at observed
          change outcome = .normal (.integer 7) at observed
          subst outcome
          simp [fullKAllowed, contractFormulas, contractFormula, contract, evalK]
        nonVacuous := by
          refine ⟨[], ?_, ?_⟩ <;> simp [policy, fullKPre, contractFormulas, contract]
        totality := by
          intro environment _ _
          exact ⟨.normal (.integer 7), rfl⟩
      theorem positive_full_k_acceptance :
          fullKAccept policy ["Bridge.constant"] translation.sourceK contract [] true
            translation.sourceK contract translation.outputIR generatedCertificate = true := by
        rfl
      theorem positive_full_k_soundness :
          fullKCovers policy generatedCertificate ∧
          (∃ environment, policy.admitted environment ∧ fullKPre functions contract environment) ∧
          (∀ environment, policy.admitted environment → fullKPre functions contract environment →
            observationsK functions environment translation.sourceK =
              observationsIR functions environment translation.outputIR ∧
            observationsIR functions environment translation.outputIR =
              observationsRuby functions environment (eraseIR translation.outputIR) ∧
            (∀ outcome, outcome ∈ observationsRuby functions environment (eraseIR translation.outputIR) →
              fullKAllowed functions contract environment outcome) ∧
            Outcome.invalid ∉ observationsRuby functions environment (eraseIR translation.outputIR) ∧
            (policy.requiresTotal = true → terminates functions environment translation.outputIR)) := by
        exact fullK_accept_with_translation_sound translation translation_is_valid functions policy
          contract ["Bridge.constant"] translation.sourceK contract [] true generatedCertificate
          positive_full_k_acceptance

      def mismatchedTranslation : TranslationCertificate := {
        source := .integer 7, output := .integer 8,
        sourceK := .integer 7, outputIR := .integer 8,
        rows := flatten (.integer 7)
      }
      theorem mismatched_translation_is_rejected :
          ¬ certificateValid mismatchedTranslation := by
        simp [certificateValid, mismatchedTranslation]
      end T49Bridge
    LEAN
    [semantics, bridge, generated_certificate].join("\n")
  end

  def lean_executable_available?
    configured = ENV["RUBYVOW_LEAN"]
    return File.file?(configured) if configured && !configured.empty?
    default = File.join(ENV.fetch("USERPROFILE", ""), ".elan", "toolchains", "leanprover--lean4---v4.37.1", "bin", "lean.exe")
    File.file?(default) || system("lean", "--version", out: File::NULL, err: File::NULL)
  end
end
