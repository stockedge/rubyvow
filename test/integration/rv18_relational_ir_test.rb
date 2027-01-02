# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/ir/relational"

class RV18TypedRelationalIRTest < Minitest::Test
  IR = RubyVow::IR::Relational

  class SpoofedType
    def initialize(type)
      @type = type
    end

    def is_a?(type) = type == @type
    def ==(_other) = true
    def nil? = true
  end

  class HostileString < String
    def is_a?(_type) = false
    def ==(_other) = true
    def nil? = true
    def codepoints = [0x10ffff]
  end

  def setup
    @accounts_schema = IR::Schema.new(name: "accounts", columns: {
      "id" => { type: "Integer", nullable: false },
      "tenant_id" => { type: "Integer", nullable: false },
      "active" => { type: "Bool", nullable: true },
      "code" => { type: "String", nullable: true, unique: true }
    }, primary_key: "id")
    @accounts = IR::Table.new(@accounts_schema, [
      { id: 1, tenant_id: 7, active: true, code: "a" },
      { id: 2, tenant_id: 7, active: nil, code: "b" },
      { id: 3, tenant_id: 8, active: false, code: "c" }
    ])
    @membership_schema = IR::Schema.new(name: "memberships", columns: {
      "id" => { type: "Integer", nullable: false },
      "account_id" => { type: "Integer", nullable: false },
      "kind" => { type: "String", nullable: false }
    }, primary_key: "id", unique_keys: [["account_id", "kind"]], foreign_keys: { "account_id" => "accounts" })
    @memberships = IR::Table.new(@membership_schema, [
      { id: 1, account_id: 1, kind: "reader" },
      { id: 2, account_id: 1, kind: "writer" },
      { id: 3, account_id: 2, kind: "reader" }
    ], references: { "accounts" => @accounts })
  end

  def test_typed_where_null_range_join_merge_and_unordered_find_by
    scoped = @accounts.relation.where(tenant_id: 7)
    assert_equal [1, 2], scoped.pluck(:id)
    assert_equal [2], @accounts.relation.where(active: nil).pluck(:id)
    assert_equal [1], scoped.merge(@accounts.relation.where(active: true)).pluck(:id)
    assert_equal [1, 1, 2], scoped.joins(@memberships, left: :id, right: :account_id).pluck("accounts", :id)
    assert_equal 2, scoped.count
    assert scoped.exists?
    assert_equal [1, 2], scoped.possible_find_by(tenant_id: 7).map { |row| row.fetch("id") }
    assert_includes [1, 2], scoped.find_by(tenant_id: 7).fetch("id")
    assert_nil @accounts.relation.find_by(code: "missing")
  end

  def test_constraints_type_failures_and_constant_update_all
    assert_raises(TypeError) { @accounts.relation.where(tenant_id: true) }
    assert_raises(TypeError) { @accounts.relation.where(active: "yes") }
    assert_raises(ArgumentError) { @accounts.relation.where(tenant_id: 7).merge(@accounts.relation.where(tenant_id: 8)) }
    assert_raises(ArgumentError) do
      IR::Table.new(@accounts_schema, [
        { id: 4, tenant_id: 1, active: true, code: "dup" },
        { id: 5, tenant_id: 1, active: false, code: "dup" }
      ])
    end
    assert_raises(ArgumentError) do
      IR::Table.new(@membership_schema, [{ id: 4, account_id: 99, kind: "reader" }], references: { "accounts" => @accounts })
    end
    relation = @accounts.relation.where(id: 2)
    assert_equal 1, relation.update_all(active: false)
    assert_equal [false], @accounts.relation.where(id: 2).pluck(:active)
  end

  def test_parameterized_where_uses_schema_types_and_requires_bound_values
    relation = @accounts.relation.where_param("tenant_id", name: "tenant").where("active" => true)
    assert_equal [1], relation.pluck("id", parameters: { tenant: 7 })
    assert_equal [1], relation.pluck("id", parameters: { "tenant" => 7 })
    assert_raises(ArgumentError) { relation.pluck("id") }
    assert_raises(TypeError) { relation.pluck("id", parameters: { tenant: true }) }
    assert_raises(TypeError) do
      @accounts.relation.where_param("tenant_id", name: "tenant").where_param("active", name: "tenant")
    end
    nullable = @accounts.relation.where_param("active", name: "active_value")
    assert_equal [2], nullable.pluck("id", parameters: { active_value: nil })
    assert_equal [1], nullable.pluck("id", parameters: { active_value: true })
  end

  def test_parameter_bindings_validate_before_rows_and_reject_ambiguous_or_conflicting_values
    empty = IR::Table.new(@accounts_schema, []).relation.where_param("tenant_id", name: "tenant")
    assert_raises(TypeError) { empty.pluck("id", parameters: { tenant: true }) }

    false_first = @accounts.relation.where("active" => false).where_param("tenant_id", name: "tenant")
    assert_raises(TypeError) { false_first.pluck("id", parameters: { tenant: true }) }
    assert_raises(ArgumentError) do
      false_first.pluck("id", parameters: { tenant: 7, "tenant" => 7 })
    end
    assert_raises(ArgumentError) { false_first.pluck("id", parameters: { tenant: 7, unrelated: 3 }) }

    tenant = @accounts.relation.where_param("tenant_id", name: "value")
    active = @accounts.relation.where_param("active", name: "value")
    assert_raises(TypeError) { tenant.merge(active) }
  end

  def test_primitive_validation_ignores_overridden_type_equality_and_nil_checks
    integer_schema = IR::Schema.new(name: "integers", columns: {
      "id" => { type: "Integer", nullable: false }
    })
    bool_schema = IR::Schema.new(name: "booleans", columns: {
      "flag" => { type: "Bool", nullable: true }
    }, primary_key: nil)
    string_schema = IR::Schema.new(name: "strings", columns: {
      "label" => { type: "String", nullable: true }
    }, primary_key: nil)

    assert_raises(TypeError) { integer_schema.validate_row!(id: SpoofedType.new(Integer)) }
    assert_raises(TypeError) { bool_schema.validate_row!(flag: SpoofedType.new(TrueClass)) }
    assert_raises(TypeError) { string_schema.validate_row!(label: SpoofedType.new(String)) }

    integer_table = IR::Table.new(integer_schema, [{ id: 7 }])
    assert_equal 7, integer_table.rows.first.fetch("id")
    assert_predicate integer_table.rows, :frozen?
    integer_relation = integer_table.relation.where_param("id", name: "id")
    assert_raises(TypeError) { integer_relation.to_a(parameters: { id: SpoofedType.new(Integer) }) }
    assert_raises(TypeError) do
      IR::Relation.new(integer_table, [[:eq, "id", SpoofedType.new(Integer)]])
    end
    assert_raises(TypeError) do
      IR::Relation.new(integer_table, [[:range, "id", SpoofedType.new(Integer), nil, false]])
    end

    bool_table = IR::Table.new(bool_schema, [{ flag: true }, { flag: nil }])
    assert_equal [true, nil], bool_table.rows.map { |row| row.fetch("flag") }
    assert_equal [true], bool_table.relation.where(flag: true).pluck("flag")
    assert_raises(TypeError) { bool_table.relation.where(flag: SpoofedType.new(TrueClass)) }
    bool_parameter = bool_table.relation.where_param("flag", name: "flag")
    assert_raises(TypeError) { bool_parameter.to_a(parameters: { flag: SpoofedType.new(TrueClass) }) }

    string_table = IR::Table.new(string_schema, [{ label: "safe" }, { label: nil }])
    assert_equal ["safe", nil], string_table.rows.map { |row| row.fetch("label") }
    string_parameter = string_table.relation.where_param("label", name: "label")
    assert_raises(TypeError) do
      string_parameter.to_a(parameters: { label: SpoofedType.new(String) })
    end
    assert_raises(TypeError) { string_table.relation.where(label: SpoofedType.new(String)) }
  end

  def test_hostile_string_subclasses_are_canonicalized_before_queries_and_lean_emission
    schema = IR::Schema.new(name: "documents", columns: {
      "id" => { type: "Integer", nullable: false },
      "tenant_id" => { type: "Integer", nullable: false },
      "label" => { type: "String", nullable: true }
    })
    hostile = HostileString.new("abc")
    table = IR::Table.new(schema, [{ id: 1, tenant_id: 9, label: hostile }])
    stored = table.rows.first.fetch("label")
    assert_equal String, stored.class
    assert_equal "abc", stored
    assert stored.frozen?
    assert_raises(FrozenError) { stored.replace("forged") }
    assert_equal [1], table.relation.where(label: hostile).pluck("id")

    relation = table.relation.where_param("label", name: "label")
    assert_equal [1], relation.pluck("id", parameters: { label: hostile })
    model = IR::LeanModel.new(relation: relation, claim_column: "tenant_id", parameter_name: "tenant")
    witness = model.deletion_witness_source(parameters: { label: hostile, tenant: 9 },
      row: { id: 2, tenant_id: 8, label: hostile })
    assert_includes witness, "String.ofList [Char.ofNat 97, Char.ofNat 98, Char.ofNat 99]"
    refute_includes witness, "Char.ofNat 1114111"

    # A valid String subclass remains in the domain even if its own `is_a?`
    # implementation lies; its bytes are copied into a base String first.
    assert_equal "abc", String.new(hostile)
  end
end
