# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"

class TypedTotalityTest < Minitest::Test
  ROOT = File.expand_path("../..", __dir__)

  def test_contextual_totality_and_uniqueness_theorems_kernel_check
    source_path = File.join(ROOT, "lean", "RubyVow", "KSemantics.lean")
    source = File.read(source_path, encoding: "UTF-8")
    assert_includes source, "theorem typed_k_observation_total_unique"
    assert_includes source, "theorem typed_ir_observation_total_unique"
    assert_includes source, "theorem typed_variable_and_binding_example_is_total"
    assert_includes source, "theorem typed_echo_call_has_a_unique_typed_result"
    assert_includes source, "theorem typed_exceptional_call_has_a_unique_typed_exception"
    assert_includes source, "theorem explicit_raise_has_a_unique_typed_exception"
    assert_includes source, "theorem unbound_variable_has_no_contextual_typing"

    lean = ENV["RUBYVOW_LEAN"]
    lean ||= File.join(Dir.home, ".elan", "toolchains", "leanprover--lean4---v4.37.1", "bin", "lean.exe")
    skip "Lean 4.37.1 executable is unavailable" unless File.file?(lean)

    stdout, stderr, status = Open3.capture3(lean, source_path, chdir: ROOT)
    assert status.success?, "Lean kernel rejected KSemantics.lean:\n#{stdout}\n#{stderr}"
    refute_includes stdout + stderr, "sorryAx"
  end
end
