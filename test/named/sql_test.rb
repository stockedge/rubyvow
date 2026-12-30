# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/ir/relational"
require_relative "suite_support"

class NamedSqlTest < Minitest::Test
  include NamedSuiteSupport

  def test_real_sqlite_postgresql_and_typed_relation_conformance
    assert ENV["RUBYVOW_PG_URL"], "sql named suite requires the isolated PostgreSQL scratch URL"
    assert ENV["GEM_HOME"] && ENV["GEM_PATH"], "sql named suite requires workspace-local pg gems"
    run_conformance("T30_test.rb")
  end

  def test_tenant_filter_removal_has_an_outsider_counterexample_and_joins_keep_duplicates
    r = RubyVow::IR::Relational
    schema = r::Schema.new(name: "Orders", columns: {
      id: { type: "Integer", nullable: false }, tenant_id: { type: "Integer", nullable: false },
      customer_id: { type: "Integer", nullable: false }, state: { type: "String", nullable: false }
    })
    orders = r::Table.new(schema, [
      { id: 1, tenant_id: 7, customer_id: 3, state: "open" },
      { id: 2, tenant_id: 8, customer_id: 3, state: "open" }
    ])
    customer_schema = r::Schema.new(name: "Customers", primary_key: nil, columns: {
      id: { type: "Integer", nullable: false }, label: { type: "String", nullable: false }
    })
    customers = r::Table.new(customer_schema, [{ id: 3, label: "a" }, { id: 3, label: "b" }])
    scoped = orders.relation.where(tenant_id: 7).where(state: "open")
    assert_equal [1], scoped.pluck(:id)
    mutant = orders.relation.where(state: "open")
    assert_equal [1, 2], mutant.pluck(:id), "removed tenant predicate exposes an outsider"
    assert_includes mutant.to_a.map { |row| row.fetch("tenant_id") }, 8
    assert_equal 2, scoped.joins(customers, left: :customer_id, right: :id).to_a.length
  end
end
