# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "pathname"
require "tmpdir"
require "fileutils"
require "securerandom"

class T31RailsTransactionsTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = ROOT.join("test/fixtures/t12_rails_policy")
  HARNESS = <<~'RUBY'
    app_root, postgres_url, schema_name = ARGV
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow"
    if postgres_url && !postgres_url.empty?
      ActiveRecord::Base.establish_connection(postgres_url)
      connection = ActiveRecord::Base.connection
      connection.create_schema(schema_name)
      at_exit do
        begin
          cleanup = ActiveRecord::Base.connection
          cleanup.execute("DROP SCHEMA #{cleanup.quote_table_name(schema_name)} CASCADE")
        rescue StandardError => error
          warn "T31 temporary schema cleanup failed: #{error.class}: #{error.message}"
        end
      end
      db_config = ActiveRecord::Base.connection_db_config.configuration_hash.merge("schema_search_path" => schema_name)
      ActiveRecord::Base.establish_connection(db_config)
    end
    ActiveRecord::MigrationContext.new(File.join(app_root, "db/migrate")).migrate
    ActiveRecord::Schema.define do
      create_table(:ledger_entries) { |t| t.string :name, null: false }
    end
    $t31_events = []
    $t31_history = []
    $t31_io = []
    class LedgerEntry < ActiveRecord::Base
      after_commit do
        $t31_events << ["after_commit", name]
        $t31_history << "after_commit:#{name}"
      end
    end

    LedgerEntry.transaction do
      $t31_history << "transaction:begin"
      LedgerEntry.create!(name: "committed")
      $t31_io << "sent-before-commit"
      $t31_history << "transaction:body_end"
    end
    abort "commit callback order mismatch" unless $t31_events == [["after_commit", "committed"]] &&
      $t31_history == ["transaction:begin", "transaction:body_end", "after_commit:committed"]

    exception_observation = nil
    begin
      RubyVow::Rails::ActiveRecordTrace.capture do
        LedgerEntry.create!(name: "exception-rollback")
        $t31_io << "sent-before-exception-rollback"
        raise "ordinary failure"
      end
    rescue RuntimeError => error
      abort "wrong ordinary exception" unless error.message == "ordinary failure"
      exception_observation = error.instance_variable_get(:@rubyvow_transaction_observation)
    end
    abort "exception rollback observation missing" unless exception_observation
    abort "attempted write disappeared from exception rollback trace" if exception_observation.writes.empty?
    abort "exception rollback was not observed" unless exception_observation.transactions.any? { |sql| sql.include?("ROLLBACK") }
    _, explicit_observation = RubyVow::Rails::ActiveRecordTrace.capture do
      LedgerEntry.create!(name: "explicit-rollback")
      raise ActiveRecord::Rollback
    end
    abort "attempted write disappeared from explicit rollback trace" if explicit_observation.writes.empty?
    abort "explicit rollback was not observed" unless explicit_observation.transactions.any? { |sql| sql.include?("ROLLBACK") }
    abort "rolled back rows persisted" unless LedgerEntry.where(name: ["exception-rollback", "explicit-rollback"]).count == 0
    abort "after_commit fired for rollback" unless $t31_events == [["after_commit", "committed"]]
    abort "external IO was magically rolled back" unless $t31_io == ["sent-before-commit", "sent-before-exception-rollback"]

    connection = ActiveRecord::Base.connection
    observed, observation = RubyVow::Rails::ActiveRecordTrace.capture do
      abort "transaction changed connection" unless ActiveRecord::Base.connection.equal?(connection)
      LedgerEntry.where(name: "committed").update_all(name: "updated")
      LedgerEntry.where(name: "updated").pluck(:name)
    end
    abort "transaction changed connection after capture" unless ActiveRecord::Base.connection.equal?(connection)
    abort "update_all or read result mismatch" unless observed == ["updated"] && LedgerEntry.find_by(name: "updated")
    abort "write SQL was not observed" if observation.writes.empty?
    abort "read SQL was not observed" if observation.reads.empty?
    adapter = postgres_url && !postgres_url.empty? ? "POSTGRESQL" : "SQLITE"
    isolation = adapter == "POSTGRESQL" ? connection.select_value("SHOW transaction_isolation") : "serializable"
    isolation = isolation.to_s.downcase.gsub(/\s+/, "_")
    connection_count = ActiveRecord::Base.connection_pool.connections.length
    abort "unexpected active connection count: #{connection_count}" unless connection_count == 1
    puts "#{adapter}_COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT_ORDER=PASS IO_PERSISTS=1 UPDATE_ALL=1 CONNECTIONS=#{connection_count} ISOLATION=#{isolation} TRACE=#{observation.to_h.fetch('status')}"
  RUBY

  def test_real_sqlite_commit_rollback_callbacks_io_and_sql_trace
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/sqlite3" unless ruby && File.file?(ruby)
    probe, _err, status = Open3.capture3(ruby, "-e", "require 'rails'; require 'sqlite3'")
    skip "configured Ruby lacks Rails/sqlite3: #{probe}" unless status.success?

    out, err, run = run_harness(ruby, nil)
    assert run.success?, "real Rails transaction harness failed: #{err}\n#{out}"
    assert_match(/SQLITE_COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT_ORDER=PASS IO_PERSISTS=1 UPDATE_ALL=1 CONNECTIONS=1 ISOLATION=[^ ]+ TRACE=observed/, out)
    puts out.strip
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
    assert_match(/POSTGRESQL_COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT_ORDER=PASS IO_PERSISTS=1 UPDATE_ALL=1 CONNECTIONS=1 ISOLATION=[^ ]+ TRACE=observed/, out)
    puts out.strip
    end
  end

  private

  def run_harness(ruby, postgres_url)
    Dir.mktmpdir("rubyvow-rv19-rails") do |root|
      app = File.join(root, "app")
      FileUtils.cp_r(FIXTURE.to_s, app)
      schema = postgres_url && !postgres_url.empty? ? "rubyvow_t31_#{SecureRandom.hex(6)}" : ""
      Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, "-e", HARNESS, app, postgres_url.to_s, schema)
    end
  end
end
