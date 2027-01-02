# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/ir/relational"

class RV18TypedRelationalIRTest < Minitest::Test
  IR = RubyVow::IR::Relational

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
end
