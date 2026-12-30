# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "pathname"
require "tmpdir"
require "fileutils"

class T30RailsRelationsTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")
  HARNESS = <<~'RUBY'
    app_root, postgres_url = ARGV
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "active_support/notifications"
    ActiveRecord::Base.establish_connection(postgres_url) if postgres_url && !postgres_url.empty?
    ActiveRecord::MigrationContext.new(File.join(app_root, "db/migrate")).migrate
    ActiveRecord::Schema.define do
      create_table(:accounts) do |t|
        t.integer :tenant_id, null: false
        t.string :code
        t.boolean :active
      end
      create_table(:memberships) do |t|
        t.integer :account_id, null: false
        t.string :kind, null: false
      end
    end
    class Account < ActiveRecord::Base
      has_many :memberships
    end
    class Membership < ActiveRecord::Base
      belongs_to :account
    end
    one = Account.create!(tenant_id: 7, code: "a", active: true)
    two = Account.create!(tenant_id: 7, code: "b", active: nil)
    outsider = Account.create!(tenant_id: 8, code: "c", active: false)
    Membership.create!(account: one, kind: "reader")
    Membership.create!(account: one, kind: "writer")
    Membership.create!(account: two, kind: "reader")

    selects = []
    subscription = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
      selects << payload[:sql] if payload[:sql].lstrip.match?(/\ASELECT/i)
    end
    lazy = Account.where(tenant_id: 7)
    before = selects.length
    ids = lazy.to_a.map(&:id)
    after = selects.length
    ActiveSupport::Notifications.unsubscribe(subscription)

    joined = Account.joins(:memberships).where(tenant_id: 7).to_a.map(&:id)
    merged = Account.where(tenant_id: 7).merge(Account.where(active: true)).pluck(:id)
    null_ids = Account.where(active: nil).pluck(:id)
    true_ids = Account.where(active: true).pluck(:id)
    tenant_safe_ids = Account.where(tenant_id: 7).pluck(:id)
    tenant_filter_removed_ids = Account.all.pluck(:id)
    first = Account.find_by(tenant_id: 7)
    no_match = Account.find_by(code: "missing")
    abort "find_by mismatch" unless [one.id, two.id].include?(first&.id) && no_match.nil?
    abort "relation oracle mismatch" unless ids.sort == [one.id, two.id] && joined.sort == [one.id, one.id, two.id] &&
      merged == [one.id] && null_ids == [two.id] && true_ids == [one.id] &&
      tenant_safe_ids.sort == [one.id, two.id] && tenant_filter_removed_ids.sort.include?(outsider.id) &&
      Account.where(tenant_id: 7).exists? && Account.where(tenant_id: 7).count == 2 &&
      before == 0 && after == 1
    adapter = postgres_url && !postgres_url.empty? ? "POSTGRESQL" : "SQLITE"
    puts "#{adapter}_RELATIONS=PASS NULL=PASS DUPLICATE_JOIN=PASS UNORDERED_FIND_BY=PASS LAZY_READS=#{before}->#{after} TENANT_FILTER_MUTANT=COUNTEREXAMPLE"
  RUBY

  def test_real_sqlite_active_record_relation_semantics_and_lazy_evaluation
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/sqlite3" unless ruby && File.file?(ruby)
    probe, _err, status = Open3.capture3(ruby, "-e", "require 'rails'; require 'sqlite3'")
    skip "configured Ruby lacks Rails/sqlite3: #{probe}" unless status.success?

    out, err, run = run_harness(ruby, nil)
    assert run.success?, "real Rails relation harness failed: #{err}\n#{out}"
    assert_includes out, "SQLITE_RELATIONS=PASS NULL=PASS DUPLICATE_JOIN=PASS UNORDERED_FIND_BY=PASS LAZY_READS=0->1 TENANT_FILTER_MUTANT=COUNTEREXAMPLE"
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
    assert_includes out, "POSTGRESQL_RELATIONS=PASS NULL=PASS DUPLICATE_JOIN=PASS UNORDERED_FIND_BY=PASS LAZY_READS=0->1 TENANT_FILTER_MUTANT=COUNTEREXAMPLE"
    end
  end

  private

  def run_harness(ruby, postgres_url)
    Dir.mktmpdir("rubyvow-rv18-rails") do |root|
      app = File.join(root, "app")
      FileUtils.cp_r(FIXTURE.to_s, app)
      Open3.capture3(ruby, "-e", HARNESS, app, postgres_url.to_s)
    end
  end
end
