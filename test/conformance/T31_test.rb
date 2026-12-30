# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "uri"
require "pathname"
require "digest"
require_relative "../../lib/rubyvow/core"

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

class T31TransactionContractSourceTest < Minitest::Test
  def test_commit_and_rollback_contracts_are_distinct_source_bound_obligations
    source = <<~RBV
      # rubyvow: 1
      class T31Contract
        verified def self.write(value: Integer) -> Integer
          ensures result == value
          ensures_commit result == value
          ensures_rollback result == value
          Model.transaction { Model.create!(value: value) }
        end
      end
    RBV
    method, digest = method_from(source)
    check = RubyVow::Verification::Checker.new(method, digest, 'transaction.rbv').run
    obligations = check[:obligations].select { |item| item[:id].include?(':ensures_') }

    assert_equal %w[ensures_commit ensures_rollback], obligations.map { |item| item.dig(:evidence, :clause_kind) }
    assert_equal %w[commit_exit rollback_exit], obligations.map { |item| item[:scope] }
    assert_equal %w[UNKNOWN UNKNOWN], obligations.map { |item| item[:status] }
    assert_equal 'DATABASE_STATE_MODEL_MISSING', obligations[0][:reason_codes].first
    assert_equal 'TRANSACTION_EXIT_UNREACHABLE', obligations[1][:reason_codes].first
    assert_equal [true, true], obligations.map { |item| item.dig(:evidence, :syntactic_exit_candidates, 'commit') }
    assert_equal [false, false], obligations.map { |item| item.dig(:evidence, :syntactic_exit_candidates, 'rollback') }
    assert_equal digest, obligations.first[:source_digest]
    assert_equal Digest::SHA256.hexdigest(method[:body]), obligations.first.dig(:evidence, :source_body_digest)
  end

  def test_rollback_contract_records_attempted_database_write_and_external_io
    source = <<~RBV
      # rubyvow: 1
      class T31RollbackContract
        verified def self.write(value: Integer) -> Integer
          ensures result == value
          ensures_commit result == value
          ensures_rollback result == value
          Model.transaction { Model.create!(value: value); Mailer.deliver_now(value); raise ActiveRecord::Rollback }
        end
      end
    RBV
    method, = method_from(source)
    check = RubyVow::Verification::Checker.new(method, 'fixed-test-source-digest', 'transaction.rbv').run
    obligation = check[:obligations].find { |item| item[:id].include?(':ensures_rollback:') }
    commit_obligation = check[:obligations].find { |item| item[:id].include?(':ensures_commit:') }
    events = obligation.dig(:evidence, :source_events)

    assert_equal 'rollback_exit', obligation[:scope]
    assert_equal 'UNKNOWN', obligation[:status]
    assert_equal 'DATABASE_STATE_MODEL_MISSING', obligation[:reason_codes].first
    assert_equal 'TRANSACTION_EXIT_UNREACHABLE', commit_obligation[:reason_codes].first
    assert_equal({ 'commit' => false, 'rollback' => true }, commit_obligation.dig(:evidence, :syntactic_exit_candidates))
    assert_equal %w[transaction_enter database_call external_io rollback_raise], events.map { |event| event[:event] }
    assert_equal({ 'commit' => false, 'rollback' => true }, obligation.dig(:evidence, :syntactic_exit_candidates))
    assert_equal 'not_available', obligation.dig(:evidence, :database_state_proof)
  end

  private

  def method_from(source)
    result = RubyVow::Frontend::Source.new('transaction.rbv', source).parse
    assert_empty result.errors
    assert_equal 1, result.methods.length
    [result.methods.fetch(0), Digest::SHA256.hexdigest(source)]
  end
end
