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
    app_root = ARGV.fetch(0)
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    require File.join(app_root, "config/environment")
    require "rubyvow"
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
    puts "COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT=1 IO_PERSISTS=1 UPDATE_ALL=1 TRACE=#{observation.to_h.fetch('status')}"
  RUBY

  def test_real_sqlite_commit_rollback_callbacks_io_and_sql_trace
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/sqlite3" unless ruby && File.file?(ruby)
    probe, _err, status = Open3.capture3(ruby, "-e", "require 'rails'; require 'sqlite3'")
    skip "configured Ruby lacks Rails/sqlite3: #{probe}" unless status.success?

    Dir.mktmpdir("rubyvow-t31-rails") do |root|
      app = File.join(root, "app")
      FileUtils.cp_r(FIXTURE.to_s, app)
      out, err, run = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, "-e", HARNESS, app)
      assert run.success?, "real Rails transaction harness failed: #{err}\n#{out}"
      assert_includes out, "COMMIT=1 EXCEPTION_ROLLBACK=1 EXPLICIT_ROLLBACK=1 AFTER_COMMIT=1 IO_PERSISTS=1 UPDATE_ALL=1 TRACE=observed"
    end
  end
end
