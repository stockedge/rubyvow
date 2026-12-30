# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "uri"
require "pathname"

class T30TypedRelationDualAdapterGateTest < Minitest::Test
  ROOT = Pathname(__dir__).join("../..").realpath
  SUITES = %w[
    test/integration/rv18_relations_integration_test.rb
    test/integration/rv18_relational_ir_test.rb
    test/integration/rv18_relational_model_test.rb
  ].freeze

  def test_typed_relation_ir_matches_sqlite_and_postgresql_controls
    ruby = ENV["RUBYVOW_RUBY"]
    pg_url = ENV["RUBYVOW_PG_URL"]
    assert ruby && File.file?(ruby), "T30 requires RUBYVOW_RUBY pointing to Ruby with Rails/sqlite3/pg/Lean dependencies"
    assert pg_url && !pg_url.empty?, "T30 requires an explicit RUBYVOW_PG_URL; PostgreSQL coverage is mandatory"
    uri = URI.parse(pg_url)
    assert_includes %w[127.0.0.1 localhost ::1], uri.host, "T30 only runs against a local isolated PostgreSQL server"
    assert_match(/\Arubyvow_[a-z0-9_]+\z/i, uri.path.to_s.delete_prefix("/"), "T30 needs a dedicated scratch database name")
    assert ENV["GEM_HOME"] && ENV["GEM_PATH"], "T30 requires workspace-local GEM_HOME and GEM_PATH for the precompiled pg gem"

    outputs = SUITES.map do |relative|
      stdout, stderr, status = Open3.capture3(ruby, "-I", ROOT.join("lib").to_s, ROOT.join(relative).to_s)
      assert status.success?, "#{relative} failed:\n#{stderr}\n#{stdout}"
      stdout + stderr
    end
    combined = outputs.join("\n")
    assert_equal SUITES.length, outputs.length
    outputs.each do |output|
      assert_match(/\d+ runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, output,
                   "each T30 child suite must run with no skips")
    end
    assert_match(/SQLITE_RELATIONS=PASS/, combined)
    assert_match(/POSTGRESQL_RELATIONS=PASS/, combined)
    assert_match(/2 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, combined)
  end
end
