# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow"

class RV18ArbitraryRelationModelTest < Minitest::Test
  MODEL = <<~LEAN.freeze
    import Std

    structure TenantRow where
      tenantId : Nat
      enabled : Bool

    def visibleRows (tenant : Nat) (rows : List TenantRow) : List TenantRow :=
      rows.filter (fun row => row.tenantId == tenant)

    theorem visibleRowsPreservesTenant {tenant : Nat} {rows : List TenantRow} {row : TenantRow}
        (member : row ∈ visibleRows tenant rows) : row.tenantId = tenant := by
      simp [visibleRows] at member
      exact member.2

    theorem removingTenantPredicateHasCounterexample :
        ∃ row : TenantRow,
          row ∈ ([{ tenantId := 2, enabled := true }] : List TenantRow).filter (fun item => item.enabled) ∧
          row.tenantId ≠ 1 := by
      exact ⟨{ tenantId := 2, enabled := true }, by simp, by decide⟩
  LEAN

  INVALID_CONTROL = <<~LEAN.freeze
    import Std

    theorem falseTenantClaim : (2 : Nat) = 1 := by decide
  LEAN

  def test_generic_tenant_filter_theorem_and_mutation_counterexample
    lean = RubyVow::Verification::Lean.new
    proof = lean.check(MODEL)
    assert proof[:valid], proof[:output]
    assert proof.fetch(:used_axioms).all? { |axiom| RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.key?(axiom) }

    invalid = lean.check(INVALID_CONTROL)
    refute invalid[:valid]
    assert_match(/sorryAx/, invalid.fetch(:output), "kernel audit must reject Lean's error placeholder")
  end
end
