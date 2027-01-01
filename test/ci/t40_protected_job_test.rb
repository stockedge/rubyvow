# frozen_string_literal: true

require 'minitest/autorun'
require 'digest'
require 'open3'
require 'tmpdir'
require 'fileutils'
require 'rubygems/package'
require 'json'
require_relative '../../tools/t40_protected_job'
require_relative '../support/t40_repaired_policy_proof'
require_relative '../../lib/rubyvow/analysis/offline_synthesis'

class T40ProtectedJobTest < Minitest::Test
  include T40RepairedPolicyProof

  def test_generated_universal_proof_and_fixture_discriminating_query_are_accepted
    fixture_path = File.expand_path('../fixtures/document_policy_conformance.json', __dir__)
    fixture = JSON.parse(File.read(fixture_path))
    examples = [
      { input: { 'same_tenant' => true, 'admin' => false, 'owner' => false }, expected: false },
      { input: { 'same_tenant' => true, 'admin' => true, 'owner' => false }, expected: true }
    ]
    synthesis = RubyVow::Analysis::OfflineSynthesis.new
    before = synthesis.synthesize(examples: examples).fetch(:candidates)
    row = fixture.fetch('truth_table').find do |candidate_row|
      input = candidate_row.slice('same_tenant', 'admin', 'owner')
      examples.none? { |example| example.fetch(:input) == input } &&
        before.map { |candidate| RubyVow::IR::Expression.new(candidate).evaluate(input) }.uniq.length > 1
    end
    refute_nil row
    input = row.slice('same_tenant', 'admin', 'owner')
    response = row.fetch('allowed')
    after = synthesis.synthesize(examples: examples + [{ input: input, expected: response }]).fetch(:candidates)
    narrowing = {
      'response_source' => 'trusted_fixed_fixture', 'fixture_sha256' => Digest::SHA256.file(fixture_path).hexdigest,
      'query_input' => input, 'fixture_response' => response,
      'candidates_before' => before, 'candidates_after' => after,
      'candidates_before_count' => before.length, 'candidates_after_count' => after.length
    }
    Dir.mktmpdir('t40-generated-proof-') do |root|
      source_path = File.join(root, 'document_policy.rb')
      File.write(source_path, <<~RUBY)
        class DocumentPolicy
          def self.allowed?(actor, document)
            same_tenant = actor.tenant_id == document.tenant_id
            admin = actor.admin
            owner = actor.id == document.owner_id
            same_tenant && (admin || owner)
          end
        end
      RUBY
      proof = prove_repaired_policy_source(source_path: source_path, fixture_path: fixture_path)
      assert_equal 'PROVED', proof.fetch('status')
      assert proof.fetch('universal_theorem_checked')
      scenario = {
        'finite_semantics_status' => 'TESTED', 'proof_status' => 'PROVED',
        'approval_status' => 'NOT_APPROVED', 'truth_table_rows' => 8,
        'source_bound_universal_semantic_proof' => proof, 'proof_scope' => proof.fetch('scope'),
        'approved' => false, 'candidate_narrowing' => narrowing
      }
      assert RubyVowT40ProtectedJob.validate_permission!(scenario)
      assert_raises(ArgumentError) do
        RubyVowT40ProtectedJob.validate_permission!(scenario.merge(
          'source_bound_finite_bool_proof' => scenario.fetch('source_bound_universal_semantic_proof')).tap do |copy|
          copy.delete('source_bound_universal_semantic_proof')
        end)
      end
      assert RubyVowT40ProtectedJob.validate_permission_source_binding!(scenario,
        { 'second_environment_replay' => { 'repair_replay' => { 'repaired_source_sha256' => proof.fetch('source_sha256') } } })
      assert_raises(ArgumentError) do
        RubyVowT40ProtectedJob.validate_permission_source_binding!(scenario,
          { 'second_environment_replay' => { 'repair_replay' => { 'repaired_source_sha256' => '0' * 64 } } })
      end
      tampered = narrowing.merge('fixture_response' => !response)
      assert_raises(ArgumentError) { RubyVowT40ProtectedJob.validate_candidate_narrowing!(tampered) }
    end
  end

  def test_order_validator_recomputes_the_full_720_schedule_space
    evidence = valid_order_evidence
    scenario = { 'quint_rails_child' => { 'status' => 'TESTED' }, 'two_order_schedule' => evidence }
    assert RubyVowT40ProtectedJob.validate_orders!(scenario)
    stale = Marshal.load(Marshal.dump(evidence))
    stale['legal_schedules'] = 6
    stale['permutations_examined'] = 24
    assert_raises(ArgumentError) do
      RubyVowT40ProtectedJob.validate_orders!('quint_rails_child' => { 'status' => 'TESTED' }, 'two_order_schedule' => stale)
    end
    missing_failure = Marshal.load(Marshal.dump(evidence))
    missing_failure.fetch('schedule_results').first.fetch('notification_failures').pop
    assert_raises(ArgumentError) do
      RubyVowT40ProtectedJob.validate_orders!('quint_rails_child' => { 'status' => 'TESTED' }, 'two_order_schedule' => missing_failure)
    end
  end

  def test_concurrency_validator_requires_executed_installed_gem_suite_evidence
    output = <<~OUTPUT
      RUBYVOW_LOAD_AUDIT=PASS GEM_ROOT=/isolated/rubyvow FEATURES=12
      THREAD_MUTEX=PASS FIBER=PASS FIBER_SCHEDULE=REPLAYED RACTOR_IMMUTABLE=PASS RACTOR_MOVE=PASS DB_LOST_UPDATE=1 DB_CONNECTIONS=2 DB_ATOMIC=2 THREAD_LOST_UPDATE=1 THREAD_COUNTEREXAMPLE=REPLAYED SYNCHRONIZATION=PASS LOCK_CYCLE=REFUTED SCHEDULES=20 RMW_SCHEDULES=6 LOST_UPDATE_SCHEDULES=4 SEARCH=UNKNOWN:SEARCH_TRUNCATED
    OUTPUT
    child = { 'test' => 'test/integration/rv22_concurrency_integration_test.rb',
      'status' => 'TESTED', 'missing' => [], 'executed' => true, 'exit_code' => 0, 'output' => output,
      'load_provenance' => { 'verified' => true, 'in_tree_rubyvow_lib_added' => false,
        'suite_process_marker' => 'RUBYVOW_LOAD_AUDIT=PASS GEM_ROOT=/isolated/rubyvow FEATURES=12' } }
    scenario = { 'concurrency_child' => child }
    assert RubyVowT40ProtectedJob.validate_concurrency!(scenario)

    [child.merge('executed' => false), child.merge('exit_code' => 1),
      child.merge('output' => output.lines.first),
      child.merge('load_provenance' => child.fetch('load_provenance').merge('verified' => false)),
      child.merge('test' => 'test/integration/other_test.rb')].each do |invalid_child|
      assert_raises(ArgumentError) do
        RubyVowT40ProtectedJob.validate_concurrency!('concurrency_child' => invalid_child)
      end
    end
    assert_raises(ArgumentError) do
      RubyVowT40ProtectedJob.validate_concurrency!('concurrency_child' => { 'status' => 'TESTED' })
    end
  end

  def test_install_remove_requires_the_exact_t12_service_observation_marker
    package_sha = 'a' * 64
    observation = { 'service_start_counts' => { 'baseline' => 0, 'installed' => 0, 'removed' => 0 },
      'process_start_counts' => { 'baseline' => 0, 'installed' => 0, 'removed' => 0 },
      'outbound_attempt_counts' => { 'baseline' => 0, 'installed' => 0, 'removed' => 0 },
      'verifier_process_starts' => [{ 'kind' => 'checker' }], 'scope' => 'T12 observed Ruby service/process/network hooks',
      'limitations' => ['Native extension syscalls are outside the hook scope'] }
    scenario = {
      'gem_update_invalidation' => { 'status' => 'INVALIDATED', 'second_gem_built' => true,
        'gem_manager_update_performed' => true, 'prior_core_digest' => 'b' * 64, 'updated_core_digest' => 'c' * 64,
        'initial_install_receipt' => { 'package_digest' => package_sha } },
      'ordinary_check_exit' => 1,
      'second_environment_replay' => { 'verified' => true, 'second_install_is_distinct' => true,
        'package_digest_matches_first_environment' => true, 'ordinary_output_matches_first_environment' => true,
        'package_sha256' => package_sha, 'repair_replay' => { 'verified' => true, 'rows' => 8,
          'mismatches' => 0, 'mutation_mismatches' => 1, 'repaired_source_sha256' => 'd' * 64,
          'policy_fixture_sha256' => 'e' * 64 } },
      'service_observation' => observation,
      'service_observation_marker' => "SCENARIO_C_OBSERVATION=#{JSON.generate(observation)}"
    }
    scenario['service_observation_child_output'] = "#{scenario.fetch('service_observation_marker')}\n"
    assert RubyVowT40ProtectedJob.validate_install_remove!(scenario, candidate_package_sha256: package_sha,
      trusted_policy_fixture_sha256: 'e' * 64)
    bad = scenario.merge('service_observation_marker' => "SCENARIO_C_OBSERVATION=#{JSON.generate(observation.merge('service_start_counts' => { 'baseline' => 1, 'installed' => 0, 'removed' => 0 }))}")
    assert_raises(ArgumentError) do
      RubyVowT40ProtectedJob.validate_install_remove!(bad, candidate_package_sha256: package_sha,
        trusted_policy_fixture_sha256: 'e' * 64)
    end
  end

  def test_task_validator_binds_join_and_release_indexes_to_the_event_trace
    events = %w[store_acquired sibling_started failing_child]
    events += ['failure_observed:controlled child failure', 'sibling_cancelled',
      'scope_joined_after_cancellation', 'store_released']
    resources = %w[store_acquired store_released]
    replay = { 'replay_status' => 'TESTED', 'tamper_status' => 'REFUTED',
      'extra_event_status' => 'REFUTED', 'changed_program_status' => 'UNKNOWN' }
    scenario = { 'task_status' => 'TESTED', 'replay_process_status' => 'TESTED', 'replay_status' => 'TESTED',
      'tamper_status' => 'REFUTED', 'extra_event_status' => 'REFUTED', 'changed_program_status' => 'UNKNOWN',
      'cancel_index' => 4, 'failure_index' => 2, 'join_index' => 5, 'release_index' => 6, 'release_count' => 1,
      'events' => events, 'resource_events' => resources,
      'task_stdout' => JSON.generate('events' => events, 'resource_events' => resources, 'release_count' => 1),
      'replay_stdout' => JSON.generate(replay),
      'verified_build' => { 'status' => 'VERIFIED_BUILD_STAGED', 'production_approval' => false,
        'release_promotion' => false, 'approval_scope' => 'EXTERNALLY_APPROVED', 'external_approval_sha256' => 'f' * 64,
        'artifact_mappings' => [{ 'digest_matches' => true }],
        'ordinary_ruby_exclusion' => { 'excluded' => true, 'did_not_execute' => true } } }
    assert_nil RubyVowT40ProtectedJob.validate_tasks!(scenario)
    assert_raises(ArgumentError) { RubyVowT40ProtectedJob.validate_tasks!(scenario.merge('release_index' => 5)) }
  end

  def valid_order_evidence
    names = %w[A_pay A_ship A_notification B_pay B_ship B_notification]
    dependencies = { 'A_ship' => 'A_pay', 'A_notification' => 'A_ship', 'B_ship' => 'B_pay', 'B_notification' => 'B_ship' }
    all = names.permutation.to_a
    legal = all.select do |events|
      positions = events.each_with_index.to_h
      dependencies.all? { |after, before| positions.fetch(before) < positions.fetch(after) }
    end
    reasons = Hash.new(0)
    pruned = []
    all.each do |events|
      positions = events.each_with_index.to_h
      violations = dependencies.filter_map { |after, before| "#{after}_before_#{before}" if positions.fetch(after) < positions.fetch(before) }.sort
      if violations.any?
        reasons[violations.join('+')] += 1
        pruned << { 'events' => events, 'reason' => violations.join('+') }
      end
    end
    schedules = legal.each_with_index.map do |events, schedule_index|
      remaining = names.dup
      choices = events.first(names.length - 1).map do |event|
        choice = remaining.index(event)
        remaining.delete_at(choice)
        choice
      end
      states = { 'A' => 'pending', 'B' => 'pending' }
      history = []
      notifications = []
      events.each do |event|
        order, action = event.split('_', 2)
        before = states.fetch(order)
        states[order] = action == 'pay' ? 'paid' : 'shipped' if %w[pay ship].include?(action)
        notifications << { 'order' => order, 'exception' => 'T40NotificationFailure', 'persisted_state' => before } if action == 'notification'
        history << { 'event' => event, 'before' => before, 'persisted_state' => states.fetch(order), 'ever_paid' => %w[paid shipped].include?(states.fetch(order)) }
      end
      { 'events' => events, 'scheduler_status' => 'TESTED', 'seed' => 40 + schedule_index, 'choices' => choices,
        'replay_status' => 'TESTED',
        'history' => history, 'notification_failures' => notifications, 'final_states' => states, 'valid' => true }
    end
    { 'status' => 'TESTED', 'permutations_examined' => 720, 'legal_schedules' => 20, 'pruned_schedules' => 700,
      'pruning_policy' => dependencies, 'pruning_reasons' => reasons,
      'pruned_schedule_digest' => Digest::SHA256.hexdigest(JSON.generate(pruned)), 'schedule_results' => schedules }
  end

  def test_incomplete_local_candidate_evidence_cannot_create_payload
    evidence = { 'schema' => 1, 'kind' => 'rubyvow_t40_candidate_evidence',
      'overall_status' => 'INCOMPLETE', 'complete' => false,
      'all_required_child_results_tested' => false, 'required_child_results' => {}, 'scenarios' => {} }

    error = assert_raises(ArgumentError) do
      RubyVowT40ProtectedJob.build_payload(evidence: evidence, suite_runs: [],
        trusted_commit: 'a' * 40, candidate_commit: 'b' * 40,
        source_inventory_sha256: 'c' * 64, candidate_inventory_sha256: 'd' * 64,
        toolchain_sha256: 'e' * 64, candidate_core_sha256: 'f' * 64)
    end
    assert_equal 'T40 evidence is not from the trusted scenario harness', error.message
  end

  def test_suite_run_validation_rejects_partial_skipped_duplicate_and_wrong_test_names
    expected = RubyVow::Acceptance::T40_TEST_NAMES.map do |path, names|
      { 'path' => path, 'test_names' => names, 'runs' => names.length, 'assertions' => names.length,
        'exit_code' => 0, 'failures' => 0, 'errors' => 0, 'skips' => 0 }
    end
    assert_same expected, RubyVowT40ProtectedJob.validate_suite_runs!(expected)

    [
      expected[0...-1],
      expected.map { |row| row.merge('skips' => row.equal?(expected.first) ? 1 : row['skips']) },
      expected + [expected.first],
      expected.map { |row| row.merge('test_names' => []) }
    ].each do |runs|
      assert_raises(ArgumentError) { RubyVowT40ProtectedJob.validate_suite_runs!(runs) }
    end
  end

  def test_candidate_core_digest_must_match_installed_gem_claim
    evidence = { 'installed_gem' => { 'core_source_digest' => '0' * 64 } }
    error = assert_raises(ArgumentError) do
      RubyVowT40ProtectedJob.validate_installed_core!(evidence, 'f' * 64)
    end
    assert_equal 'installed gem Core does not match candidate source', error.message
  end

  def test_test_only_build_and_missing_task_cancellation_do_not_pass_d
    scenario = {
      'task_status' => 'TESTED', 'replay_process_status' => 'TESTED', 'replay_status' => 'TESTED',
      'tamper_status' => 'REFUTED', 'extra_event_status' => 'REFUTED', 'changed_program_status' => 'UNKNOWN',
      'cancel_index' => 4, 'release_index' => 8, 'release_count' => 1,
      'events' => ['scope_joined_after_cancellation'], 'resource_events' => ['store_released'],
      'verified_build' => { 'status' => 'VERIFIED_BUILD_STAGED', 'production_approval' => false,
        'release_promotion' => false, 'approval_scope' => 'TEST_ONLY_APPROVED', 'test_only' => true,
        'approval_key_ephemeral' => true, 'external_approval_sha256' => '0' * 64,
        'artifact_mappings' => [{ 'digest_matches' => true }],
        'ordinary_ruby_exclusion' => { 'excluded' => true, 'did_not_execute' => true } }
    }
    assert_raises(ArgumentError) { RubyVowT40ProtectedJob.validate_tasks!(scenario) }
    scenario['verified_build']['approval_scope'] = 'EXTERNALLY_APPROVED'
    scenario['verified_build']['test_only'] = false
    scenario['verified_build']['approval_key_ephemeral'] = false
    scenario.delete('events')
    assert_raises(ArgumentError) { RubyVowT40ProtectedJob.validate_tasks!(scenario) }
  end

  def test_unsafe_candidate_archive_paths_are_rejected
    ['../outside.rb', '/rooted.rb', 'C:/outside.rb', 'lib/../../outside.rb', ''].each do |path|
      assert_raises(ArgumentError) { RubyVowT40ProtectedJob.safe_relative_gem_path(path) }
    end
    assert_equal 'lib/rubyvow/core.rb', RubyVowT40ProtectedJob.safe_relative_gem_path('lib/rubyvow/core.rb')
  end

  def test_candidate_execution_refuses_to_run_without_separately_pinned_sandbox
    old_path = ENV.delete('RUBYVOW_T40_SANDBOX_RUNNER')
    old_digest = ENV.delete('RUBYVOW_T40_SANDBOX_RUNNER_SHA256')
    assert_raises(KeyError) { RubyVowT40ProtectedJob.sandbox_runner_identity }
  ensure
    ENV['RUBYVOW_T40_SANDBOX_RUNNER'] = old_path if old_path
    ENV['RUBYVOW_T40_SANDBOX_RUNNER_SHA256'] = old_digest if old_digest
  end

  def test_candidate_gem_payload_is_bound_to_tracked_source_bytes
    Dir.mktmpdir('t40-package-binding-') do |root|
      source = File.join(root, 'lib', 'rubyvow', 'core.rb')
      executable = File.join(root, 'exe', 'rubyvow')
      FileUtils.mkdir_p(File.dirname(source))
      File.binwrite(source, "module RubyVow; end\n")
      FileUtils.mkdir_p(File.dirname(executable))
      File.binwrite(executable, "#!/usr/bin/env ruby\nputs 'rubyvow'\n")
      _out, error, status = Open3.capture3('git', '-C', root, 'init', '--quiet')
      assert status.success?, error
      _out, error, status = Open3.capture3('git', '-C', root, 'add', '--', 'lib/rubyvow/core.rb')
      assert status.success?, error
      _out, error, status = Open3.capture3('git', '-C', root, 'add', '--', 'exe/rubyvow')
      assert status.success?, error

      spec = Gem::Specification.new do |item|
        item.name = 'rubyvow'
        item.version = '0'
        item.summary = 'T40 isolated package fixture'
        item.authors = ['test fixture']
        item.files = ['lib/rubyvow/core.rb', 'exe/rubyvow']
        item.require_paths = ['lib']
        item.bindir = 'exe'
        item.executables = ['rubyvow']
        item.required_ruby_version = Gem::Requirement.new('>= 3.3')
      end
      package_path = File.join(root, 'candidate.gem')
      Dir.chdir(root) { Gem::Package.build(spec, true, false, package_path) }
      package_digest = Digest::SHA256.file(package_path).hexdigest
      manifest = RubyVowT40ProtectedJob.verify_candidate_gem!(candidate_root: root,
        gem_path: package_path, expected_sha256: package_digest)
      assert_equal 2, manifest.fetch('package_file_count')
      assert_equal Digest::SHA256.file(source).hexdigest, manifest.fetch('source_core_sha256')

      File.binwrite(source, "module RubyVow; def self.changed; end; end\n")
      assert_raises(ArgumentError) do
        RubyVowT40ProtectedJob.verify_candidate_gem!(candidate_root: root, gem_path: package_path)
      end
    end
  end
end
