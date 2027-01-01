# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "pathname"
require "tmpdir"
require "fileutils"
require "securerandom"

class T30RailsRelationsTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")
  HARNESS = <<~'RUBY'
    app_root, postgres_url, project_root, schema_name = ARGV
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "active_support/notifications"
    require File.join(project_root, "lib/rubyvow/ir/relational")
    require File.join(project_root, "lib/rubyvow/rails/active_record")
    if postgres_url && !postgres_url.empty?
      ActiveRecord::Base.establish_connection(postgres_url)
      connection = ActiveRecord::Base.connection
      connection.create_schema(schema_name)
      at_exit do
        begin
          cleanup = ActiveRecord::Base.connection
          cleanup.execute("DROP SCHEMA #{cleanup.quote_table_name(schema_name)} CASCADE")
        rescue StandardError => error
          warn "T30 temporary schema cleanup failed: #{error.class}: #{error.message}"
        end
      end
      db_config = ActiveRecord::Base.connection_db_config.configuration_hash.merge("schema_search_path" => schema_name)
      ActiveRecord::Base.establish_connection(db_config)
    end
    ActiveRecord::MigrationContext.new(File.join(app_root, "db/migrate")).migrate
    ActiveRecord::Schema.define do
      create_table(:accounts) do |t|
        t.integer :tenant_id, null: false
        t.string :code
        t.boolean :active
        t.integer :score, null: false
      end
      create_table(:memberships) do |t|
        t.integer :account_id, null: false
        t.string :kind, null: false
      end
      add_index :accounts, :code, unique: true, where: "code IS NOT NULL"
      add_index :memberships, [:account_id, :kind], unique: true
      add_foreign_key :memberships, :accounts
    end
    class Account < ActiveRecord::Base
      has_many :memberships
    end
    class Membership < ActiveRecord::Base
      belongs_to :account
    end
    one = Account.create!(tenant_id: 7, code: "a", active: true, score: 10)
    two = Account.create!(tenant_id: 7, code: "b", active: nil, score: 20)
    outsider = Account.create!(tenant_id: 8, code: "c", active: false, score: 30)
    Membership.create!(account: one, kind: "reader")
    Membership.create!(account: one, kind: "writer")
    Membership.create!(account: two, kind: "reader")

    account_schema = RubyVow::IR::Relational::Schema.new(name: "accounts", columns: {
      "id" => { type: "Integer", nullable: false }, "tenant_id" => { type: "Integer", nullable: false },
      "code" => { type: "String", nullable: true, unique: true }, "active" => { type: "Bool", nullable: true },
      "score" => { type: "Integer", nullable: false }
    }, primary_key: "id")
    account_rows = Account.order(:id).map { |row| { id: row.id, tenant_id: row.tenant_id, code: row.code, active: row.active, score: row.score } }
    account_ir = RubyVow::IR::Relational::Table.new(account_schema, account_rows)
    membership_schema = RubyVow::IR::Relational::Schema.new(name: "memberships", columns: {
      "id" => { type: "Integer", nullable: false }, "account_id" => { type: "Integer", nullable: false },
      "kind" => { type: "String", nullable: false }
    }, primary_key: "id", unique_keys: [["account_id", "kind"]], foreign_keys: { "account_id" => "accounts" })
    membership_rows = Membership.order(:id).map { |row| { id: row.id, account_id: row.account_id, kind: row.kind } }
    membership_ir = RubyVow::IR::Relational::Table.new(membership_schema, membership_rows, references: { "accounts" => account_ir })

    selects = []
    subscription = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
      selects << payload[:sql] if payload[:sql].lstrip.match?(/\ASELECT/i)
    end
    lazy = Account.where(tenant_id: 7)
    before = selects.length
    ids, query_observation = RubyVow::Rails::ActiveRecordTrace.capture(include_bind_values: true) do
      lazy.to_a.map(&:id)
    end
    after = selects.length
    ActiveSupport::Notifications.unsubscribe(subscription)
    tenant_query = query_observation.to_h.fetch("queries").find do |event|
      event.fetch("kind") == "read" && event.fetch("sql").include?("tenant_id")
    end
    tenant_bind = tenant_query && tenant_query.fetch("binds").find { |bind| bind.fetch("name") == "tenant_id" }
    injected_ids, injected_observation = RubyVow::Rails::ActiveRecordTrace.capture(include_bind_values: true) do
      Account.where(code: "a' OR 1=1 --").pluck(:id)
    end
    injection_query = injected_observation.to_h.fetch("queries").find do |event|
      event.fetch("kind") == "read" && event.fetch("sql").include?("code")
    end
    injection_bind = injection_query && injection_query.fetch("binds").find { |bind| bind.fetch("name") == "code" }

    joined = Account.joins(:memberships).where(tenant_id: 7).to_a.map(&:id)
    merged = Account.where(tenant_id: 7).merge(Account.where(active: true)).pluck(:id)
    null_ids = Account.where(active: nil).pluck(:id)
    true_ids = Account.where(active: true).pluck(:id)
    tenant_safe_ids = Account.where(tenant_id: 7).pluck(:id)
    tenant_filter_removed_ids = Account.all.pluck(:id)
    first = Account.find_by(tenant_id: 7)
    no_match = Account.find_by(code: "missing")
    ir_scoped = account_ir.relation.where(tenant_id: 7)
    ir_joined = ir_scoped.joins(membership_ir, left: "id", right: "account_id").pluck("accounts", "id")
    ir_merged = ir_scoped.merge(account_ir.relation.where(active: true)).pluck("id")
    abort "find_by mismatch" unless [one.id, two.id].include?(first&.id) && no_match.nil?
    abort "typed IR/ActiveRecord relation mismatch" unless ids.sort == ir_scoped.pluck("id").sort &&
      joined.sort == ir_joined.sort && merged == ir_merged &&
      null_ids == account_ir.relation.where(active: nil).pluck("id") &&
      true_ids == account_ir.relation.where(active: true).pluck("id") &&
      Account.where(score: 15..30).pluck(:id).sort == account_ir.relation.where_range("score", minimum: 15, maximum: 30).pluck("id").sort &&
      ids.sort == [one.id, two.id] && joined.sort == [one.id, one.id, two.id] &&
      merged == [one.id] && null_ids == [two.id] && true_ids == [one.id] &&
      tenant_safe_ids.sort == [one.id, two.id] && tenant_filter_removed_ids.sort.include?(outsider.id) &&
      Account.where(tenant_id: 7).exists? && Account.where(tenant_id: 7).count == 2 &&
      query_observation.complete? && query_observation.to_h.fetch("database_adapter").to_s.downcase.include?(postgres_url && !postgres_url.empty? ? "postgres" : "sqlite") &&
      tenant_bind && tenant_bind.fetch("type") == "integer" && tenant_bind.fetch("value") == 7 &&
      injected_ids.empty? && injection_bind && injection_bind.fetch("type") == "string" && injection_bind.fetch("value") == "a' OR 1=1 --" &&
      before == 0 && after == 1
    abort "find_by returned a row excluded by unordered IR semantics" unless
      ir_scoped.possible_find_by(tenant_id: 7).any? { |row| row.fetch("id") == first.id }
    failures = 0
    begin
      Account.create!(tenant_id: 7, code: "a", active: true, score: 40)
    rescue ActiveRecord::RecordNotUnique
      failures += 1
    end
    begin
      Account.create!(id: one.id, tenant_id: 7, code: "duplicate-primary-key", active: true, score: 40)
    rescue ActiveRecord::RecordNotUnique
      failures += 1
    end
    begin
      Membership.insert_all!([{ account_id: one.id, kind: "reader" }])
    rescue ActiveRecord::RecordNotUnique
      failures += 1
    end
    begin
      Membership.insert_all!([{ account_id: 99_999, kind: "orphan" }])
    rescue ActiveRecord::InvalidForeignKey
      failures += 1
    end
    begin
      Account.create!(tenant_id: nil, code: "null-tenant", active: true, score: 40)
    rescue ActiveRecord::NotNullViolation
      failures += 1
    end
    abort "adapter constraint controls failed: #{failures}" unless failures == 5
    update_count = Account.where(id: two.id).update_all(active: false)
    ir_update_count = account_ir.relation.where(id: two.id).update_all(active: false)
    abort "constant update_all disagrees with typed IR" unless update_count == ir_update_count && Account.find(two.id).active == false
    adapter = postgres_url && !postgres_url.empty? ? "POSTGRESQL" : "SQLITE"
    puts "#{adapter}_RELATIONS=PASS NULL=PASS DUPLICATE_JOIN=PASS UNORDERED_FIND_BY=PASS RANGE=PASS FK_NOTNULL_UNIQUE=PASS UPDATE_ALL=PASS LAZY_READS=#{before}->#{after} TYPED_BINDS=PASS INJECTION_BIND=COUNTEREXAMPLE TENANT_FILTER_MUTANT=COUNTEREXAMPLE"
  RUBY

  def test_real_sqlite_active_record_relation_semantics_and_lazy_evaluation
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/sqlite3" unless ruby && File.file?(ruby)
    probe, _err, status = Open3.capture3(ruby, "-e", "require 'rails'; require 'sqlite3'")
    skip "configured Ruby lacks Rails/sqlite3: #{probe}" unless status.success?

    out, err, run = run_harness(ruby, nil)
    assert run.success?, "real Rails relation harness failed: #{err}\n#{out}"
    assert_includes out, "SQLITE_RELATIONS=PASS NULL=PASS DUPLICATE_JOIN=PASS UNORDERED_FIND_BY=PASS RANGE=PASS FK_NOTNULL_UNIQUE=PASS UPDATE_ALL=PASS LAZY_READS=0->1 TYPED_BINDS=PASS INJECTION_BIND=COUNTEREXAMPLE TENANT_FILTER_MUTANT=COUNTEREXAMPLE"
    puts out.strip
  end

  if ENV["RUBYVOW_PG_URL"] && !ENV["RUBYVOW_PG_URL"].empty?
    def test_real_postgresql_active_record_relation_semantics_when_isolated_cluster_is_configured
    ruby = ENV["RUBYVOW_RUBY"]
    pg_url = ENV["RUBYVOW_PG_URL"]
    skip "set RUBYVOW_PG_URL to an isolated temporary PostgreSQL database" unless pg_url && !pg_url.empty?
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/pg" unless ruby && File.file?(ruby)
    probe, _err, status = Open3.capture3({ "GEM_HOME" => ENV["GEM_HOME"], "GEM_PATH" => ENV["GEM_PATH"], "PATH" => ENV["PATH"] }, ruby, "-e", "require 'rails'; require 'pg'")
    skip "configured Ruby lacks Rails/pg: #{probe}" unless status.success?
    out, err, run = run_harness(ruby, pg_url)
    assert run.success?, "real Rails PostgreSQL relation harness failed: #{err}\n#{out}"
    assert_includes out, "POSTGRESQL_RELATIONS=PASS NULL=PASS DUPLICATE_JOIN=PASS UNORDERED_FIND_BY=PASS RANGE=PASS FK_NOTNULL_UNIQUE=PASS UPDATE_ALL=PASS LAZY_READS=0->1 TYPED_BINDS=PASS INJECTION_BIND=COUNTEREXAMPLE TENANT_FILTER_MUTANT=COUNTEREXAMPLE"
    puts out.strip
    end
  end

  private

  def run_harness(ruby, postgres_url)
    Dir.mktmpdir("rubyvow-rv18-rails") do |root|
      app = File.join(root, "app")
      FileUtils.cp_r(FIXTURE.to_s, app)
      schema = postgres_url && !postgres_url.empty? ? "rubyvow_t30_#{SecureRandom.hex(6)}" : ""
      Open3.capture3(ruby, "-e", HARNESS, app, postgres_url.to_s, ROOT.to_s, schema)
    end
  end
end
