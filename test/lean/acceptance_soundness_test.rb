# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "open3"
require "tmpdir"

class AcceptanceSoundnessTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)
  LEAN_FILE = File.join(ROOT, "lean", "RubyVow", "AcceptanceSoundness.lean")

  def test_typed_acceptance_obligations_are_kernel_derived
    lean = ENV["RUBYVOW_LEAN"] || "lean"
    output = +""
    Dir.mktmpdir("rubyvow-acceptance-lean") do |build|
      module_dir = File.join(build, "RubyVow")
      FileUtils.mkdir_p(module_dir)
      k_module = File.join(ROOT, "lean", "RubyVow", "KSemantics.lean")
      k_olean = File.join(module_dir, "KSemantics.olean")
      stdout, stderr, status = Open3.capture3(lean, "-o", k_olean, k_module, chdir: ROOT)
      output << stdout << stderr
      assert status.success?, output

      env = { "LEAN_PATH" => build }
      bridge_module = File.join(ROOT, "lean", "RubyVow", "PrismBridge.lean")
      bridge_olean = File.join(module_dir, "PrismBridge.olean")
      stdout, stderr, status = Open3.capture3(env, lean, "-o", bridge_olean, bridge_module, chdir: ROOT)
      output << stdout << stderr
      assert status.success?, output

      stdout, stderr, status = Open3.capture3(env, lean, LEAN_FILE, chdir: ROOT)
      output << stdout << stderr
      assert status.success?, output

      value_contract_file = File.join(ROOT, "lean", "RubyVow", "ValueContractSoundness.lean")
      stdout, stderr, status = Open3.capture3(env, lean, value_contract_file, chdir: ROOT)
      output << stdout << stderr
      assert status.success?, output
    end

    %w[typed_accept_sound typed_accept_translation_sound typed_accept_sound_no_extra_axioms
      typed_accept_positive_example_is_accepted typed_accept_positive_example_is_sound
      withdraw_postcondition_from_semantics withdraw_accept_positive withdraw_accept_sound
      withdraw_rejects_wrong_value_of_right_type evalK_compileValueExpr_correspond
      value_accept_sound branch_example_is_accepted branch_example_acceptance_is_sound
      wrong_branch_expression_is_rejected wrong_value_fails_value_contract
      valueExpr_compiles_to_typedK typed_value_expr_has_normal_evaluation
      branch_example_is_statically_typed branch_example_environment_is_typed
      unbound_variable_has_no_static_derivation wrong_operand_type_has_no_static_derivation
      branch_example_semantic_derivation linear_normal_form_semantic_derivation
      branch_example_structure_gate_passes wrong_branch_structure_gate_passes
      wrong_branch_has_no_equivalence_derivation].each do |theorem|
      assert_match(/RubyVow\.Soundness\.#{theorem}.*(?:does not depend on any axioms|depends on axioms: \[[^\]]*\])/i,
        output)
    end
    refute_match(/sorryAx/, output)
    axioms = output.scan(/depends on axioms: \[([^\]]*)\]/).flatten.flat_map { |list| list.split(/,\s*/) }.uniq
    assert_empty axioms - %w[propext Classical.choice Quot.sound]

    source = File.read(LEAN_FILE)
    refute_match(/contractAllowed|nonVacuous|totality\s*:/, source)
    assert_includes source, "typed_call_or_raise_evaluation_total_unique"
    assert_includes source, "typed_k_ir_outcome_correspond"
    assert_includes source, "translation_certificate_source_generated_ast_observations"
    assert_includes source, "typedContractAllows contract environment outcome"
  end
end
