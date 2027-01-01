# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "uri"
require "pathname"

class T34ConcurrencyGateTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  SUITE = "test/integration/rv22_concurrency_integration_test.rb"

  def test_thread_fiber_ractor_and_two_connection_postgresql_controls
    ruby = ENV["RUBYVOW_RUBY"]
    pg_url = ENV["RUBYVOW_PG_URL"]
    assert ruby && File.file?(ruby), "T34 requires RUBYVOW_RUBY pointing to isolated Ruby with Rails/sqlite3/pg"
    assert pg_url && !pg_url.empty?, "T34 requires explicit RUBYVOW_PG_URL; the two-connection race is mandatory"
    uri = URI.parse(pg_url)
    assert_includes %w[127.0.0.1 localhost ::1], uri.host, "T34 runs only against a dedicated local PostgreSQL server"
    assert_match(/\Arubyvow_[a-z0-9_]+\z/i, uri.path.to_s.delete_prefix("/"), "T34 needs a dedicated scratch database")
    assert ENV["GEM_HOME"] && ENV["GEM_PATH"], "T34 requires workspace-local GEM_HOME and GEM_PATH"
    out, err, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, ROOT.join(SUITE).to_s)
    assert status.success?, "#{SUITE} failed:\n#{err}\n#{out}"
    assert_match(/THREAD_MUTEX=PASS FIBER=PASS FIBER_SCHEDULE=REPLAYED RACTOR_IMMUTABLE=PASS RACTOR_MOVE=PASS DB_LOST_UPDATE=1 DB_CONNECTIONS=2 DB_ATOMIC=2 DB_SCHEDULE_REPLAYS=6 THREAD_LOST_UPDATE=1 THREAD_COUNTEREXAMPLE=REPLAYED SYNCHRONIZATION=PASS LOCK_CYCLE=REFUTED SCHEDULES=20 RMW_SCHEDULES=6 LOST_UPDATE_SCHEDULES=4 SEARCH=UNKNOWN:SEARCH_TRUNCATED/, out)
    assert_match(/1 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, out)
  end
end
