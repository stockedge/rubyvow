# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../../lib/rubyvow/core"
require_relative "../../lib/rubyvow/evidence_checker"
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

  def test_fixed_init_import_is_allowed_and_other_imports_fail_closed
    init = RubyVow::Verification::Lean.new.check("import Init\ntheorem init_closed : True := by trivial\n")
    assert init[:valid], init[:output]
    external = RubyVow::Verification::Lean.new.check("import Lean\ntheorem external_closed : True := by trivial\n")
    refute external[:valid]
    assert_match(/only the fixed Init and Std imports/, external[:output])
  end

  def test_closed_audit_accepts_concatenated_shipped_k_semantics
    root = File.expand_path("../..", __dir__)
    semantics = File.read(File.join(root, "lean", "RubyVow", "KSemantics.lean"), encoding: "UTF-8")
    checked = RubyVow::Verification::Lean.new.check(semantics + "\ntheorem t52_appended_closed : True := by trivial\n")
    assert checked[:valid], checked[:output]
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

  def test_same_line_theorem_attributes_do_not_hide_axiom_dependencies
    source = <<~LEAN
      import Std
      axiom hidden : False
      @[simp] theorem dependent_false : False := hidden
      theorem unrelated : True := by trivial
    LEAN
    bytes = source.b.dup
    hidden = RubyVow::Verification::Lean.new.check(source)
    refute hidden[:valid], hidden[:output]
    assert_includes hidden[:used_axioms], "hidden", hidden.inspect
    assert_match(/unapproved theorem axioms/, hidden[:output])
    assert_equal bytes, source.b
  end

  def test_closed_proof_discovery_covers_namespaces_and_lemmas
    hidden = RubyVow::Verification::Lean.new.check(<<~LEAN)
      import Std
      namespace Hidden
      axiom hidden : False
      theorem dependent_false : False := hidden
      end Hidden
      theorem unrelated : True := by trivial
    LEAN
    refute hidden[:valid], hidden[:output]
    assert_includes hidden[:used_axioms], "Hidden.hidden", hidden.inspect
  end

  def test_escaped_theorem_name_is_audited
    escaped = RubyVow::Verification::Lean.new.check(<<~LEAN)
      import Std
      axiom hidden : False
      theorem «dependent false» : False := hidden
      theorem unrelated : True := by trivial
    LEAN
    refute escaped[:valid]
    assert_includes escaped[:used_axioms], "hidden", escaped.inspect
  end

  def test_newline_separated_theorem_modifiers_fail_closed
    malformed = RubyVow::Verification::Lean.new.check(<<~LEAN)
      import Std
      axiom hidden : False
      @[simp]
      theorem dependent_false : False := hidden
      theorem unrelated : True := by trivial
    LEAN
    refute malformed[:valid]
  end

  def test_lean_commands_that_can_generate_hidden_declarations_are_rejected
    generated = RubyVow::Verification::Lean.new.check(<<~LEAN)
      import Std
      axiom hidden : False
      macro "make_false" : command => `(theorem generated_false : False := hidden)
      make_false
      theorem unrelated : True := by trivial
    LEAN
    refute generated[:valid]
    assert_match(/can generate declarations/, generated[:output])
    same_line = RubyVow::Verification::Lean.new.check(
      'import Std\ntheorem unrelated : True := by trivial; macro "make_false" : command => `(theorem bad : False := by sorry)\n')
    refute same_line[:valid]
    assert_match(/can generate declarations/, same_line[:output])
  end

  def test_unchecked_anonymous_example_is_rejected
    example = RubyVow::Verification::Lean.new.check(<<~LEAN)
      import Std
      axiom hidden : False
      example : False := hidden
      theorem unrelated : True := by trivial
    LEAN
    refute example[:valid]
    assert_match(/can generate declarations/, example[:output])
  end

  def test_duplicate_theorem_names_are_rejected_before_lean_replay
    source = <<~LEAN
      import Std
      namespace Hidden
      axiom hidden : False
      private theorem duplicate : False := hidden
      theorem duplicate : True := by trivial
      end Hidden
      theorem unrelated : True := by trivial
    LEAN
    inventory = RubyVow::Verification::Lean.new.send(:theorem_inventory, source)
    assert_match(/duplicate theorem names/, inventory.fetch(:error))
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

  def test_zero_argument_large_integer_has_a_valid_nonvacuous_proof
    huge = 2**100
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52ZeroArgument
        verified def self.large_constant() -> Integer
          pure
          ensures result == #{huge}
          #{huge}
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      obligation = report[:obligations].fetch(0)
      assert_equal 'SMT_VALID', obligation[:status], obligation.inspect
      assert_equal true, obligation.dig(:evidence, :lean_valid)
      assert_equal({}, obligation.dig(:evidence, :witness))
      assert_includes obligation.dig(:evidence, :lean_source), 'theorem rubyvow_admissible : True'
      assert_equal huge, obligation.dig(:evidence, :entry_exit_witness, :value)
      isolated = RubyVow::EvidenceChecker.verify_isolated(path, RubyVow::EvidenceChecker.stringify(report))
      assert isolated[:valid], isolated.inspect
      assert_equal 'UNKNOWN', isolated[:decision]
    end
  end

  def test_zero_argument_false_large_post_has_a_concrete_refutation
    huge = 2**100
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52ZeroArgumentFalsePost
        verified def self.large_constant() -> Integer
          pure
          ensures result == #{huge + 1}
          #{huge}
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      obligation = report[:obligations].fetch(0)
      assert_equal 'REFUTED', obligation[:status], obligation.inspect
      assert_equal({ 'result' => huge }, obligation[:counterexample])
      isolated = RubyVow::EvidenceChecker.verify_isolated(path, RubyVow::EvidenceChecker.stringify(report))
      assert isolated[:valid], isolated.inspect
      assert_equal 'REFUTED', isolated[:decision]
    end
  end

  def test_parametric_closed_integer_post_replays_with_int_literals
    huge = 2**100
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52ParametricClosedInteger
        verified def self.large_constant(unused: Integer) -> Integer
          pure
          ensures result == #{huge}
          #{huge}
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      obligation = report[:obligations].fetch(0)
      assert_equal 'SMT_VALID', obligation[:status], obligation.inspect
      assert_includes obligation.dig(:evidence, :lean_source), "(#{huge} : Int)"
      isolated = RubyVow::EvidenceChecker.verify_isolated(path, RubyVow::EvidenceChecker.stringify(report))
      assert isolated[:valid], isolated.inspect
      assert_equal 'UNKNOWN', isolated[:decision]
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

  def test_self_referential_postcondition_is_reported_as_specification_vacuity
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52Vacuous
        verified def self.identity(n: Integer) -> Integer
          pure
          requires n >= 0
          ensures result == result
          n
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      assert_equal 'UNKNOWN', report[:status]
      obligation = report[:obligations].find { |item| item[:reason_codes]&.include?('SPECIFICATION_VACUOUS') }
      refute_nil obligation
      assert_equal 'UNKNOWN', obligation[:status]
      assert_includes obligation[:reason_codes], 'SPECIFICATION_VACUOUS'
    end
  end

  def test_vacuous_post_does_not_hide_a_refuted_meaningful_post
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52MixedVacuity
        verified def self.identity(n: Integer) -> Integer
          pure
          requires n >= 0
          ensures result == result
          ensures result > n
          n
        end
      end
    RBV
      report = RubyVow::Core.check(path)
      assert_equal 'REFUTED', report[:status]
      vacuous, meaningful = report[:obligations].select { |item| item[:id].include?(':ensures:') }
      assert_equal 'UNKNOWN', vacuous[:status]
      assert_includes vacuous[:reason_codes], 'SPECIFICATION_VACUOUS'
      assert_equal 'REFUTED', meaningful[:status]
      refute_nil meaningful[:counterexample]
    end
  end

  def test_exception_exit_has_a_real_entry_witness_and_checked_external_post
    with_source(<<~RBV) do |path|
      # rubyvow: 1
      class T52ExternalExit
        verified def self.fail_if_called(n: Integer) -> Integer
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
