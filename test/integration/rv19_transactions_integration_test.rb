# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "pathname"
require "tmpdir"
require "fileutils"

class T31RailsTransactionsTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")
  HARNESS = <<~'RUBY'
    app_root, postgres_url = ARGV
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow"
    ActiveRecord::Base.establish_connection(postgres_url) if postgres_url && !postgres_url.empty?
    ActiveRecord::MigrationContext.new(File.join(app_root, "db/migrate")).migrate
    ActiveRecord::Schema.define do
      create_table(:ledger_entries) { |t| t.string :name, null: false }
    end
    $t31_events = []
    $t31_io = []
    class LedgerEntry < ActiveRecord::Base
      after_commit { $t31_events << ["after_commit", name] }
    end

    LedgerEntry.transaction do
      LedgerEntry.create!(name: "committed")
      $t31_io << "sent-before-commit"
    end
    abort "commit callback order mismatch" unless $t31_events == [["after_commit", "committed"]]

    begin
      LedgerEntry.transaction do
        LedgerEntry.create!(name: "exception-rollback")
        raise "ordinary failure"
      end
    rescue RuntimeError => error
      abort "wrong ordinary exception" unless error.message == "ordinary failure"
    end
    LedgerEntry.transaction do
      LedgerEntry.create!(name: "explicit-rollback")
      raise ActiveRecord::Rollback
    end
    abort "rolled back rows persisted" unless LedgerEntry.where(name: ["exception-rollback", "explicit-rollback"]).count == 0
    abort "after_commit fired for rollback" unless $t31_events == [["after_commit", "committed"]]
    abort "external IO was magically rolled back" unless $t31_io == ["sent-before-commit"]

    observed, observation = RubyVow::Rails::ActiveRecordTrace.capture do
      LedgerEntry.where(name: "committed").update_all(name: "updated")
      LedgerEntry.where(name: "updated").pluck(:name)
    end
    abort "update_all or read result mismatch" unless observed == ["updated"] && LedgerEntry.find_by(name: "updated")
    abort "write SQL was not observed" if observation.writes.empty?
    abort "read SQL was not observed" if observation.reads.empty?
    adapter = postgres_url && !postgres_url.empty? ? "POSTGRESQL" : "SQLITE"
    puts "#{adapter}_COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT=1 IO_PERSISTS=1 UPDATE_ALL=1 TRACE=#{observation.to_h.fetch('status')}"
  RUBY

  def test_real_sqlite_commit_rollback_callbacks_io_and_sql_trace
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/sqlite3" unless ruby && File.file?(ruby)
    probe, _err, status = Open3.capture3(ruby, "-e", "require 'rails'; require 'sqlite3'")
    skip "configured Ruby lacks Rails/sqlite3: #{probe}" unless status.success?

    out, err, run = run_harness(ruby, nil)
    assert run.success?, "real Rails transaction harness failed: #{err}\n#{out}"
    assert_includes out, "SQLITE_COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT=1 IO_PERSISTS=1 UPDATE_ALL=1 TRACE=observed"
  end

  if ENV["RUBYVOW_PG_URL"] && !ENV["RUBYVOW_PG_URL"].empty?
    def test_real_postgresql_commit_rollback_callbacks_and_sql_trace_when_configured
    ruby = ENV["RUBYVOW_RUBY"]
    pg_url = ENV["RUBYVOW_PG_URL"]
    skip "set RUBYVOW_PG_URL to an isolated temporary PostgreSQL database" unless pg_url && !pg_url.empty?
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/pg" unless ruby && File.file?(ruby)
    probe, _err, status = Open3.capture3({ "GEM_HOME" => ENV["GEM_HOME"], "GEM_PATH" => ENV["GEM_PATH"], "PATH" => ENV["PATH"] }, ruby, "-e", "require 'rails'; require 'pg'")
    skip "configured Ruby lacks Rails/pg: #{probe}" unless status.success?
    out, err, run = run_harness(ruby, pg_url)
    assert run.success?, "real Rails PostgreSQL transaction harness failed: #{err}\n#{out}"
    assert_includes out, "POSTGRESQL_COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT=1 IO_PERSISTS=1 UPDATE_ALL=1 TRACE=observed"
    end
  end

  private

  def run_harness(ruby, postgres_url)
    Dir.mktmpdir("rubyvow-rv19-rails") do |root|
      app = File.join(root, "app")
      FileUtils.cp_r(FIXTURE.to_s, app)
      Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, "-e", HARNESS, app, postgres_url.to_s)
    end
  end
end
