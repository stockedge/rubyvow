# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "uri"
require "pathname"

class T31TransactionDualAdapterGateTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  SUITE = "test/integration/rv19_transactions_integration_test.rb"

  def test_commit_rollback_callback_and_external_io_controls_on_both_adapters
    ruby = ENV["RUBYVOW_RUBY"]
    pg_url = ENV["RUBYVOW_PG_URL"]
    assert ruby && File.file?(ruby), "T31 requires RUBYVOW_RUBY pointing to Ruby with Rails/sqlite3/pg dependencies"
    assert pg_url && !pg_url.empty?, "T31 requires an explicit RUBYVOW_PG_URL; PostgreSQL coverage is mandatory"
    uri = URI.parse(pg_url)
    assert_includes %w[127.0.0.1 localhost ::1], uri.host, "T31 only runs against a local isolated PostgreSQL server"
    assert_match(/\Arubyvow_[a-z0-9_]+\z/i, uri.path.to_s.delete_prefix("/"), "T31 needs a dedicated scratch database name")
    assert ENV["GEM_HOME"] && ENV["GEM_PATH"], "T31 requires workspace-local GEM_HOME and GEM_PATH for the precompiled pg gem"

    stdout, stderr, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, ROOT.join(SUITE).to_s)
    assert status.success?, "#{SUITE} failed:\n#{stderr}\n#{stdout}"
    assert_match(/SQLITE_COMMIT=1 .*AFTER_COMMIT_ORDER=PASS IO_PERSISTS=1 UPDATE_ALL=1 CONNECTIONS=1 ISOLATION=[^ ]+ TRACE=observed/, stdout + stderr)
    assert_match(/POSTGRESQL_COMMIT=1 .*AFTER_COMMIT_ORDER=PASS IO_PERSISTS=1 UPDATE_ALL=1 CONNECTIONS=1 ISOLATION=[^ ]+ TRACE=observed/, stdout + stderr)
    assert_match(/2 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, stdout + stderr)
  end
end
