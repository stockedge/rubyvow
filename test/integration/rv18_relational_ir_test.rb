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
end
