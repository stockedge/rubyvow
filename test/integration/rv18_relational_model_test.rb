# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow"

class RV18ArbitraryRelationModelTest < Minitest::Test
  INVALID_CONTROL = <<~LEAN.freeze
    import Std

    theorem falseTenantClaim : (2 : Nat) = 1 := by decide
  LEAN

  def test_generic_tenant_filter_theorem_and_mutation_counterexample
    lean = RubyVow::Verification::Lean.new
    schema = RubyVow::IR::Relational::Schema.new(name: "accounts", columns: {
      "id" => { type: "Integer", nullable: false },
      "tenant_id" => { type: "Integer", nullable: false },
      "enabled" => { type: "Bool", nullable: true }
    }, primary_key: "id")
    rows = RubyVow::IR::Relational::Table.new(schema, [
      { id: 1, tenant_id: 1, enabled: true },
      { id: 2, tenant_id: 2, enabled: true },
      { id: 3, tenant_id: 1, enabled: nil }
    ])
    relation = rows.relation.where_param("tenant_id", name: "tenant").where("enabled" => true)
    assert_equal [1], relation.pluck("id", parameters: { tenant: 1 })
    model = RubyVow::IR::Relational::LeanModel.new(relation: relation,
      claim_column: "tenant_id", parameter_name: "tenant")
    proof_source = model.source
    assert_includes proof_source, "row.columnTenantId = param_tenant"
    assert_includes proof_source, "row.columnEnabled == (some true : Option Bool)"
    proof = lean.check(proof_source)
    assert proof[:valid], proof[:output]
    assert proof.fetch(:used_axioms).all? { |axiom| RubyVow::Verification::Lean::APPROVED_AXIOM_TYPES.key?(axiom) }

    %w[row rows by].each do |parameter_name|
      keyword_named_parameter = rows.relation.where_param("tenant_id", name: parameter_name).where("enabled" => true)
      keyword_model = RubyVow::IR::Relational::LeanModel.new(relation: keyword_named_parameter,
        claim_column: "tenant_id", parameter_name: parameter_name)
      assert_includes keyword_model.source, "(param_#{parameter_name} : Int)"
      keyword_proof = lean.check(keyword_model.source)
      assert keyword_proof[:valid], keyword_proof[:output]
    end

    invalid_control = lean.check(INVALID_CONTROL)
    refute invalid_control[:valid]
    assert_match(/sorryAx/, invalid_control.fetch(:output), "kernel audit must reject Lean's error placeholder")

    without_tenant = rows.relation.where("enabled" => true)
    mutant_model = RubyVow::IR::Relational::LeanModel.new(relation: without_tenant,
      claim_column: "tenant_id", parameter_name: "tenant")
    invalid = lean.check(mutant_model.source)
    refute invalid[:valid]
    witness_source = mutant_model.deletion_witness_source(parameters: { tenant: 1 },
      row: { id: 2, tenant_id: 2, enabled: true })
    witness = lean.check(witness_source)
    assert witness[:valid], witness[:output]
    assert_match(/row ∈ rv18Select/, witness_source)
    assert_match(/columnTenantId ≠ 1/, witness_source)

    label = "quoted \"slash\\ newline\n"
    string_schema = RubyVow::IR::Relational::Schema.new(name: "documents", columns: {
      "id" => { type: "Integer", nullable: false },
      "tenant_id" => { type: "Integer", nullable: false },
      "label" => { type: "String", nullable: false }
    })
    string_rows = RubyVow::IR::Relational::Table.new(string_schema, [
      { id: 2, tenant_id: 2, label: label }
    ])
    string_model = RubyVow::IR::Relational::LeanModel.new(
      relation: string_rows.relation.where("label" => label), claim_column: "tenant_id", parameter_name: "tenant")
    escaped_witness = string_model.deletion_witness_source(parameters: { tenant: 1 },
      row: { id: 2, tenant_id: 2, label: label })
    assert_includes escaped_witness, "String.ofList [Char.ofNat"
    escaped_proof = lean.check(escaped_witness)
    assert escaped_proof[:valid], escaped_proof[:output]
  end
end
