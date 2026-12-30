# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../../lib/rubyvow/core"
require_relative "../../lib/rubyvow/verification/lean"

class T52ClosedProofAndFeasibilityTest < Minitest::Test
  def setup
    flunk "T52 requires an explicitly configured Z3 executable" unless ENV["RUBYVOW_Z3"] && File.file?(ENV["RUBYVOW_Z3"])
    lean = ENV["RUBYVOW_LEAN"]
    default = File.join(ENV.fetch("USERPROFILE", ""), ".elan", "toolchains", "leanprover--lean4---v4.37.1", "bin", "lean.exe")
    flunk "T52 requires a runnable Lean 4 kernel" unless (lean && File.file?(lean)) || File.file?(default) || system("lean", "--version", out: File::NULL, err: File::NULL)
  end

  def test_closed_term_is_replayed_and_indirect_unapproved_axiom_is_refused
    checked = RubyVow::Verification::Lean.new.check("import Std\ntheorem closed_term : True := by trivial\n")
    assert checked[:valid], checked[:output]
    bad = RubyVow::Verification::Lean.new.check("import Std\naxiom hidden : False\ntheorem dependent_false : False := hidden\n")
    refute bad[:valid]
    assert_match(/unapproved theorem axioms/, bad[:output])
  end

  def test_native_decide_and_same_named_foreign_axiom_are_rejected
    native = RubyVow::Verification::Lean.new.check("import Std\ntheorem native_proof : 0 = 0 := by native_decide\n")
    refute native[:valid]
    assert native[:used_axioms].any? { |name| name.include?("native_decide") }
    foreign = RubyVow::Verification::Lean.new.check(<<~LEAN)
      import Std
      namespace Foreign
      axiom propext : False
      theorem false_from_foreign : False := propext
      end Foreign
    LEAN
    refute foreign[:valid]
    assert foreign[:used_axioms].include?("Foreign.propext")
  end

  def test_entry_witness_is_concrete_and_satisfies_all_requires
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52Entry
        verified def self.identity(n: Integer) -> Integer
          pure
          requires n >= 0
          requires n <= 10
          ensures result == n
          n
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      obligation = report[:obligations].fetch(0)
      assert_equal "SMT_VALID", obligation[:status]
      witness = obligation.dig(:evidence, :witness)
      refute_nil witness
      assert_operator witness.fetch("n"), :>=, 0
      assert_operator witness.fetch("n"), :<=, 10
    end
  end

  def test_contradictory_assumptions_are_rejected
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52Contradiction
        verified def self.identity(n: Integer) -> Integer
          pure
          requires n > 0
          requires n <= 0
          ensures result == 0
          0
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      assert_equal "ERROR", report[:status]
      assert_includes report[:reason_codes], "CONTRADICTORY_PRECONDITION"
    end
  end

  def test_exception_exit_has_a_real_entry_witness_and_checked_external_post
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52ExternalExit
        verified def self.fail_if_called(n: Integer) -> Integer
          pure
          requires n >= 0
          fails ArgumentError
          ensures_on ArgumentError, n >= 0
          raise ArgumentError
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      obligation = report[:obligations].find { |item| item[:id].include?("ensures_on") }
      refute_nil obligation
      assert_equal "SMT_VALID", obligation[:status]
      witness = obligation.dig(:evidence, :witness)
      refute_nil witness
      assert_operator witness.fetch("n"), :>=, 0
    end
  end

  private

  def with_source(source)
    Dir.mktmpdir("rubyvow-t52") do |dir|
      path = File.join(dir, "case.rbv")
      File.write(path, source)
      yield path
    end
  end
end
