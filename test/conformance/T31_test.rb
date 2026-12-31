# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "uri"
require "pathname"
require "digest"
require "tmpdir"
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
      # rubyvow: 1.2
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
      # rubyvow: 1.2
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

class T31TransactionDatabaseModelTest < Minitest::Test
  def test_commit_postcondition_is_replayed_against_declared_single_connection_schema
    method, digest = method_from(<<~RBV)
      # rubyvow: 1.2
      class T31CommitModel
        verified def self.write(value: Integer) -> Integer
          requires value >= 0
          ensures result == value
          ensures_commit result == value
          Ledger.transaction { Ledger.new(value: value).save!; value }
        end
      end
    RBV
    model = database_model
    obligation = RubyVow::Verification::TransactionContract.new(method, digest)
      .run(database_model: model, input: { 'value' => 7 }).fetch(0)

    assert_equal 'TESTED', obligation[:status]
    assert_equal 'commit_exit', obligation[:scope]
    assert_equal 'DATABASE_MODEL_WITNESS_ONLY', obligation[:reason_codes].first
    assert_equal 7, obligation.dig(:evidence, :result)
    assert_equal [{ 'value' => 7 }], obligation.dig(:evidence, :writes_attempted)
    assert_equal 'save!', obligation.dig(:evidence, :source_replay_events, 0, 'call')
    assert_equal [{ 'value' => 7 }], obligation.dig(:evidence, :rows_after_exit)
    assert_equal model.schema_digest, obligation.dig(:evidence, :schema_digest)
    assert_equal 1, obligation.dig(:evidence, :connection_count)
    assert_equal false, obligation.dig(:evidence, :runtime_execution)
    invalid_entry = RubyVow::Verification::TransactionContract.new(method, digest)
      .run(database_model: model, input: { 'value' => -1 }).fetch(0)
    assert_equal 'UNKNOWN', invalid_entry[:status]
    assert_equal 'TRANSACTION_ENTRY_WITNESS_INVALID', invalid_entry[:reason_codes].first
  end

  def test_commit_counterexample_and_rollback_controls_preserve_external_io
    commit_method, commit_digest = method_from(<<~RBV)
      # rubyvow: 1.2
      class T31CommitCounterexample
        verified def self.write(value: Integer) -> Integer
          requires value >= 0
          ensures result == value
          ensures_commit result == value + 1
          Ledger.transaction { Ledger.create!(value: value); value }
        end
      end
    RBV
    bad_commit = RubyVow::Verification::TransactionContract.new(commit_method, commit_digest)
      .run(database_model: database_model, input: { 'value' => 7 }).fetch(0)
    assert_equal 'REFUTED', bad_commit[:status]
    assert_equal({ 'value' => 7 }, bad_commit.dig(:counterexample, :input))
    assert_equal 7, bad_commit.dig(:counterexample, :result)
    assert_equal 'DATABASE_MODEL_COUNTEREXAMPLE', bad_commit[:reason_codes].first

    rollback_method, rollback_digest = method_from(<<~RBV)
      # rubyvow: 1.2
      class T31RollbackModel
        verified def self.write(value: Integer) -> Integer?
          requires value >= 0
          ensures result == nil
          ensures_rollback result == nil
          Ledger.transaction { Ledger.create!(value: value); Mailer.deliver_now(value); raise ActiveRecord::Rollback }
        end
      end
    RBV
    rollback = RubyVow::Verification::TransactionContract.new(rollback_method, rollback_digest)
      .run(database_model: database_model, input: { 'value' => 7 }).fetch(0)
    assert_equal 'TESTED', rollback[:status]
    assert_equal 'rollback', rollback.dig(:evidence, :exit)
    assert_equal [{ 'value' => 7 }], rollback.dig(:evidence, :writes_attempted)
    assert_empty rollback.dig(:evidence, :rows_after_exit)
    assert_equal [{ 'event' => 'external_io', 'call' => 'deliver_now', 'arguments' => [7] }], rollback.dig(:evidence, :external_io_events)

    bad_rollback_method, bad_rollback_digest = method_from(<<~RBV)
      # rubyvow: 1.2
      class T31RollbackModel
        verified def self.write(value: Integer) -> Integer?
          requires value >= 0
          ensures result == nil
          ensures_rollback result == 7
          Ledger.transaction { Ledger.create!(value: value); Mailer.deliver_now(value); raise ActiveRecord::Rollback }
        end
      end
    RBV
    bad_rollback = RubyVow::Verification::TransactionContract.new(bad_rollback_method, bad_rollback_digest)
      .run(database_model: database_model, input: { 'value' => 7 }).fetch(0)
    assert_equal 'REFUTED', bad_rollback[:status]
    assert_equal 'rollback', bad_rollback.dig(:counterexample, :exit)
    assert_empty bad_rollback.dig(:counterexample, :rows_after_exit)
    assert_equal [{ 'event' => 'external_io', 'call' => 'deliver_now', 'arguments' => [7] }], bad_rollback.dig(:counterexample, :external_io_events)
  end

  def test_model_rejects_schema_mismatch_multiple_connections_and_missing_entry_witness
    method, digest = method_from(<<~RBV)
      # rubyvow: 1.2
      class T31ModelBoundary
        verified def self.write(value: Integer) -> Integer
          ensures result == value
          ensures_commit result == value
          Ledger.transaction { Ledger.create!(value: value); value }
        end
      end
    RBV
    valid_model = database_model
    unknown = RubyVow::Verification::TransactionContract.new(method, digest)
      .run(database_model: valid_model, input: nil).fetch(0)
    assert_equal 'UNKNOWN', unknown[:status]
    assert_equal 'TRANSACTION_ENTRY_WITNESS_REQUIRED', unknown[:reason_codes].first

    other_schema = RubyVow::IR::Relational::Schema.new(name: 'Ledger', columns: {
      'value' => { type: 'Integer', nullable: false }, 'label' => { type: 'String', nullable: false }
    }, primary_key: nil)
    mismatch = RubyVow::Verification::TransactionDatabaseModel.new(
      adapter: 'sqlite3', isolation: 'serializable', model_class: 'Ledger', schema: other_schema
    )
    schema_result = RubyVow::Verification::TransactionContract.new(method, digest)
      .run(database_model: mismatch, input: { 'value' => 7 }).fetch(0)
    assert_equal 'UNKNOWN', schema_result[:status]
    assert_equal 'TRANSACTION_SCHEMA_VIOLATION', schema_result[:reason_codes].first

    assert_raises(ArgumentError) do
      RubyVow::Verification::TransactionDatabaseModel.new(
        adapter: 'sqlite3', isolation: 'serializable', model_class: 'Ledger', schema: valid_model.schema,
        connection_count: 2
      )
    end
  end

  def test_core_binds_model_and_input_but_keeps_tested_transaction_out_of_promotion
    source = <<~RBV
      # rubyvow: 1.2
      class T31CoreModel
        verified def self.write(value: Integer) -> Integer
          ensures result == value
          ensures_commit result == value
          Ledger.transaction { Ledger.create!(value: value); value }
        end
      end
    RBV
    model = database_model
    input = { 'value' => 7 }
    reports = Dir.mktmpdir('rubyvow-t31-core') do |directory|
      path = File.join(directory, 'transaction.rbv')
      File.write(path, source)
      [input, { 'value' => 8 }].map do |transaction_input|
        RubyVow::Core.check(path, transaction_model: model, transaction_input: transaction_input)
      end
    end
    report, changed_input_report = reports
    obligation = report[:obligations].find { |item| item[:id] == 'T31CoreModel.write:ensures_commit:1' }

    refute_nil obligation, report.inspect
    assert_equal 'TESTED', obligation[:status]
    assert_includes report[:input_manifest].map { |item| item[:path] }, 'rubyvow:transaction-model'
    assert_includes report[:input_manifest].map { |item| item[:path] }, 'rubyvow:transaction-input'
    refute_equal 'PROVED', report[:status]
    assert_equal false, report[:complete]
    refute_equal report[:run_id], changed_input_report[:run_id]
    refute_equal report[:input_manifest].last[:digest], changed_input_report[:input_manifest].last[:digest]
  end

  private

  def database_model
    schema = RubyVow::IR::Relational::Schema.new(name: 'Ledger', columns: {
      'value' => { type: 'Integer', nullable: false }
    }, primary_key: nil)
    RubyVow::Verification::TransactionDatabaseModel.new(
      adapter: 'sqlite3', isolation: 'serializable', model_class: 'Ledger', schema: schema
    )
  end

  def method_from(source)
    result = RubyVow::Frontend::Source.new('transaction-model.rbv', source).parse
    assert_empty result.errors
    [result.methods.fetch(0), Digest::SHA256.hexdigest(source)]
  end
end
