# frozen_string_literal: true

require 'digest'
require 'json'
require 'open3'
require 'optparse'
require 'pathname'
require 'rubygems/package'
require 'stringio'
require 'securerandom'
require 'zlib'
require_relative '../lib/rubyvow/acceptance'
require_relative '../lib/rubyvow/ir/expression'
require_relative 'trusted_checker_job'

# Builds the unsigned payload shape consumed by Acceptance's T40 protected
# receipt verifier. It deliberately does not sign or approve a receipt.
module RubyVowT40ProtectedJob
  module_function

  SCENARIOS = %w[A_permission B_orders B_concurrency C_install_remove D_tasks_replay].freeze
  REQUIRED_PINS = %w[trusted_commit candidate_commit source_inventory_sha256 candidate_inventory_sha256 toolchain_sha256].freeze
  MAX_GEM_BYTES = 256 * 1024 * 1024
  MAX_GEM_FILES = 10_000
  MAX_EXPANDED_GEM_BYTES = 512 * 1024 * 1024
  GEM_FILE_PATTERNS = %w[lib/**/*.rb exe/* schemas/* lean/**/* docs/**/* README.md WORK_LEDGER.md upstream.lock.json].freeze
  T40_BUILD_APPROVAL_ENV = %w[RUBYVOW_T40_BUILD_APPROVAL_FILE RUBYVOW_T40_BUILD_APPROVAL_SHA256
    RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256
    RUBYVOW_T40_TRUSTED_CHECKER_DIGEST].freeze
  T40_SANDBOX_RUNTIME_ENV = %w[RUBYVOW_T40_BWRAP RUBYVOW_T40_BWRAP_SHA256 RUBYVOW_T40_POSTGRES_BIN_DIR
    RUBYVOW_T40_INITDB_SHA256 RUBYVOW_T40_PG_CTL_SHA256 RUBYVOW_T40_POSTGRES_SHA256].freeze

  def build_payload(evidence:, suite_runs:, trusted_commit:, candidate_commit:, source_inventory_sha256:,
                    candidate_inventory_sha256:, toolchain_sha256:, candidate_core_sha256:)
    validate_pin!(trusted_commit, RubyVow::Soundness::ProtectedReceipt::COMMIT, 'trusted commit')
    validate_pin!(candidate_commit, RubyVow::Soundness::ProtectedReceipt::COMMIT, 'candidate commit')
    [source_inventory_sha256, candidate_inventory_sha256, toolchain_sha256].each do |digest|
      validate_pin!(digest, RubyVow::Soundness::ProtectedReceipt::DIGEST, 'inventory/toolchain digest')
    end
    validate_pin!(candidate_core_sha256, RubyVow::Soundness::ProtectedReceipt::DIGEST, 'candidate Core digest')
    validate_evidence!(evidence)
    validate_installed_core!(evidence, candidate_core_sha256)
    validate_suite_runs!(suite_runs)

    receipts = SCENARIOS.to_h do |name|
      [name, { 'status' => 'PASSED',
        'evidence_sha256' => Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(
          'candidate_gem_sha256' => evidence.fetch('candidate_package_sha256'),
          'external_build_approval_sha256' => evidence.fetch('external_build_approval_sha256'),
          'external_build_public_key_sha256' => evidence.fetch('external_build_public_key_sha256'),
          'scenario' => evidence.fetch('scenarios').fetch(name),
          'sandbox_runner_sha256' => evidence.fetch('sandbox_runner_sha256'),
          'trusted_policy_fixture_sha256' => evidence.fetch('trusted_policy_fixture_sha256'),
          'trusted_checker_digest' => evidence.fetch('trusted_checker_digest'))),
        'release_promotion' => false }]
    end
    {
      'schema' => 1, 'kind' => 'rubyvow.t40.protected-installed-gem', 'status' => 'T40_CHECKS_PASSED',
      'trusted_commit' => trusted_commit, 'candidate_commit' => candidate_commit,
      'source_inventory_sha256' => source_inventory_sha256,
      'candidate_inventory_sha256' => candidate_inventory_sha256,
      'toolchain_sha256' => toolchain_sha256,
      'suite_runs' => suite_runs, 'scenario_receipts' => receipts
    }
  end

  def validate_evidence!(evidence)
    raise ArgumentError, 'T40 evidence must be an object' unless evidence.is_a?(Hash)
    raise ArgumentError, 'T40 evidence is not from the trusted scenario harness' unless evidence['schema'] == 1 &&
      evidence['kind'] == 'rubyvow_t40_candidate_evidence' && evidence['origin'] == 'trusted_t40_harness' &&
      digest?(evidence['candidate_package_sha256']) && digest?(evidence['candidate_package_files_sha256']) &&
      digest?(evidence['sandbox_runner_sha256']) && digest?(evidence['external_build_approval_sha256']) &&
      digest?(evidence['external_build_public_key_sha256']) && digest?(evidence['trusted_checker_digest']) &&
      digest?(evidence['trusted_policy_fixture_sha256'])
    scenarios = evidence['scenarios']
    raise ArgumentError, 'T40 scenario set is missing or unexpected' unless scenarios.is_a?(Hash) && scenarios.keys.sort == SCENARIOS.sort
    validate_installed_gem!(evidence['installed_gem'])
    raise ArgumentError, 'installed gem receipt does not match exact candidate package' unless
      evidence.dig('installed_gem', 'initial_install_receipt', 'package_digest') == evidence['candidate_package_sha256'] &&
      evidence.dig('installed_gem', 'initial_install_receipt', 'candidate_package_manifest_sha256') == evidence['candidate_package_files_sha256']
    raise ArgumentError, 'verified build approval differs from protected approval pin' unless
      evidence.dig('scenarios', 'D_tasks_replay', 'verified_build', 'external_approval_sha256') == evidence['external_build_approval_sha256']
    scenarios.each do |name, scenario|
      raise ArgumentError, "#{name} scenario is incomplete" unless scenario.is_a?(Hash) && scenario['status'] == 'TESTED'
    end
    validate_permission!(scenarios.fetch('A_permission'))
    validate_orders!(scenarios.fetch('B_orders'))
    validate_concurrency!(scenarios.fetch('B_concurrency'))
    validate_install_remove!(scenarios.fetch('C_install_remove'),
      candidate_package_sha256: evidence.fetch('candidate_package_sha256'),
      trusted_policy_fixture_sha256: evidence.fetch('trusted_policy_fixture_sha256'))
    validate_permission_source_binding!(scenarios.fetch('A_permission'), scenarios.fetch('C_install_remove'))
    validate_tasks!(scenarios.fetch('D_tasks_replay'))
    true
  end

  def validate_installed_gem!(installed)
    raise ArgumentError, 'installed gem identity is incomplete' unless installed.is_a?(Hash) &&
      installed['name'] == 'rubyvow' && installed['version_is_public_product_version'] == false &&
      installed['internal_package_version'].is_a?(String) && !installed['internal_package_version'].empty? &&
      digest?(installed['core_source_digest']) && digest?(installed['initial_tree_digest']) &&
      installed['initial_tree_digest'] == installed['installed_tree_digest'] &&
      installed.dig('initial_install_receipt', 'package_version') == installed['internal_package_version'] &&
      digest?(installed.dig('initial_install_receipt', 'package_digest')) &&
      installed.dig('initial_install_receipt', 'candidate_package_manifest_sha256').nil? == false
    true
  end

  def validate_installed_core!(evidence, candidate_core_sha256)
    raise ArgumentError, 'installed gem Core does not match candidate source' unless
      digest?(candidate_core_sha256) && evidence.dig('installed_gem', 'core_source_digest') == candidate_core_sha256
    true
  end

  def validate_permission!(scenario)
    proof = scenario['source_bound_universal_semantic_proof']
    raise ArgumentError, 'A permission proof is incomplete' unless scenario['finite_semantics_status'] == 'TESTED' &&
      scenario['proof_status'] == 'PROVED' && scenario['approval_status'] == 'NOT_APPROVED' &&
      scenario['truth_table_rows'] == 8 && proof.is_a?(Hash) && proof['status'] == 'PROVED' &&
      proof['domain_rows'] == 8 && proof['lean_checked'] == true && proof['universal_theorem_checked'] == true &&
      proof['scope'].is_a?(String) && scenario['proof_scope'] == proof['scope'] &&
      proof['external_approval'] == 'NOT_PROVIDED' && digest?(proof['source_sha256']) &&
      scenario['approved'] == false && !scenario.key?('test_only_contract_approval')
    validate_candidate_narrowing!(scenario.fetch('candidate_narrowing'))
    true
  end

  def validate_candidate_narrowing!(evidence)
    fixture_path = File.expand_path('../test/fixtures/document_policy_conformance.json', __dir__)
    fixture_bytes = File.binread(fixture_path)
    fixture_digest = Digest::SHA256.hexdigest(fixture_bytes)
    fixture = JSON.parse(fixture_bytes)
    before = evidence.is_a?(Hash) ? evidence['candidates_before'] : nil
    after = evidence.is_a?(Hash) ? evidence['candidates_after'] : nil
    input = evidence.is_a?(Hash) ? evidence['query_input'] : nil
    response = evidence.is_a?(Hash) ? evidence['fixture_response'] : nil
    raise ArgumentError, 'A candidate narrowing evidence is incomplete' unless
      evidence['response_source'] == 'trusted_fixed_fixture' && evidence['fixture_sha256'] == fixture_digest &&
      input.is_a?(Hash) && input.keys.sort == %w[admin owner same_tenant] &&
      input.values.all? { |value| value == true || value == false } &&
      [true, false].include?(response) && before.is_a?(Array) && after.is_a?(Array) &&
      !before.empty? && before.all? { |candidate| candidate.is_a?(String) } &&
      before.uniq == before && after.uniq == after &&
      evidence['candidates_before_count'] == before.length && evidence['candidates_after_count'] == after.length
    row = fixture.fetch('truth_table').find do |candidate_row|
      candidate_row.slice('same_tenant', 'admin', 'owner') == input
    end
    raise ArgumentError, 'A candidate query response is not from the trusted fixture' unless row && row['allowed'] == response
    predicted = before.select do |candidate|
      value = RubyVow::IR::Expression.new(candidate).evaluate(input)
      raise ArgumentError, 'A candidate query did not produce a Boolean' unless [true, false].include?(value)
      value == response
    end
    raise ArgumentError, 'A candidate query did not narrow the candidate set' unless
      predicted.length < before.length && after == predicted
    true
  rescue JSON::ParserError, RubyVow::IR::ParseError, KeyError, TypeError, NoMethodError => error
    raise ArgumentError, "A candidate narrowing evidence is invalid: #{error.message}"
  end

  def validate_permission_source_binding!(permission, install_remove)
    raise ArgumentError, 'A proof source differs from the second-environment repaired source' unless
      permission.dig('source_bound_universal_semantic_proof', 'source_sha256') ==
        install_remove.dig('second_environment_replay', 'repair_replay', 'repaired_source_sha256')
    true
  end

  def validate_orders!(scenario)
    orders = scenario['two_order_schedule']
    names = %w[A_pay A_ship A_notification B_pay B_ship B_notification]
    dependencies = { 'A_ship' => 'A_pay', 'A_notification' => 'A_ship',
      'B_ship' => 'B_pay', 'B_notification' => 'B_ship' }
    all = names.permutation.to_a
    legal = all.select do |sequence|
      positions = sequence.each_with_index.to_h
      dependencies.all? { |after, before| positions.fetch(before) < positions.fetch(after) }
    end
    reasons = Hash.new(0)
    pruned = []
    all.each do |sequence|
      positions = sequence.each_with_index.to_h
      violations = dependencies.filter_map do |after, before|
        "#{after}_before_#{before}" if positions.fetch(after) < positions.fetch(before)
      end.sort
      if violations.any?
        reasons[violations.join('+')] += 1
        pruned << { 'events' => sequence, 'reason' => violations.join('+') }
      end
    end
    schedules = orders.is_a?(Hash) ? orders['schedule_results'] : nil
    complete = scenario.dig('quint_rails_child', 'status') == 'TESTED' &&
      orders.is_a?(Hash) && orders['status'] == 'TESTED' && orders['legal_schedules'] == 20 &&
      orders['permutations_examined'] == 720 && orders['pruned_schedules'] == 700 &&
      orders['pruning_policy'] == dependencies && orders['pruning_reasons'] == reasons &&
      orders['pruned_schedule_digest'] == Digest::SHA256.hexdigest(JSON.generate(pruned)) &&
      schedules.is_a?(Array) && schedules.length == legal.length &&
      schedules.map { |item| item.is_a?(Hash) ? item['events'] : nil } == legal
    raise ArgumentError, 'B orders evidence is incomplete' unless complete
    schedules.each_with_index do |item, schedule_index|
      events = item.fetch('events')
      remaining = names.dup
      expected_choices = events.first(names.length - 1).map do |event_name|
        choice = remaining.index(event_name)
        remaining.delete_at(choice)
        choice
      end
      states = { 'A' => 'pending', 'B' => 'pending' }
      expected_history = []
      expected_failures = []
      events.each do |event|
        order, action = event.split('_', 2)
        prior = states.fetch(order)
        case action
        when 'pay'
          raise ArgumentError, 'B schedule has an invalid payment transition' unless prior == 'pending'
          states[order] = 'paid'
        when 'ship'
          raise ArgumentError, 'B schedule has an invalid shipping transition' unless prior == 'paid'
          states[order] = 'shipped'
        when 'notification'
          raise ArgumentError, 'B schedule notification ran before shipping' unless prior == 'shipped'
          expected_failures << { 'order' => order, 'exception' => 'T40NotificationFailure', 'persisted_state' => prior }
        else
          raise ArgumentError, 'B schedule contains an unknown event'
        end
        expected_history << { 'event' => event, 'before' => prior, 'persisted_state' => states.fetch(order),
          'ever_paid' => %w[paid shipped].include?(states.fetch(order)) }
      end
      raise ArgumentError, 'B schedule replay evidence is incomplete' unless
        item['scheduler_status'] == 'TESTED' && item['replay_status'] == 'TESTED' && item['valid'] == true &&
        item['seed'] == 40 + schedule_index && item['choices'] == expected_choices &&
        item['final_states'] == states && states.values.all? { |value| value == 'shipped' } &&
        item['history'] == expected_history && item['notification_failures'] == expected_failures &&
        expected_failures.length == 2
    end
    raise ArgumentError, 'B schedule notification evidence is incomplete' unless
      schedules.sum { |item| item.fetch('notification_failures').length } == 40
    true
  end

  def validate_concurrency!(scenario)
    child = scenario.is_a?(Hash) ? scenario['concurrency_child'] : nil
    expected_output = 'THREAD_MUTEX=PASS FIBER=PASS FIBER_SCHEDULE=REPLAYED RACTOR_IMMUTABLE=PASS ' \
      'RACTOR_MOVE=PASS DB_LOST_UPDATE=1 DB_CONNECTIONS=2 DB_ATOMIC=2 THREAD_LOST_UPDATE=1 ' \
      'THREAD_COUNTEREXAMPLE=REPLAYED SYNCHRONIZATION=PASS LOCK_CYCLE=REFUTED SCHEDULES=20 ' \
      'RMW_SCHEDULES=6 LOST_UPDATE_SCHEDULES=4 SEARCH=UNKNOWN:SEARCH_TRUNCATED'
    provenance = child.is_a?(Hash) ? child['load_provenance'] : nil
    output = child.is_a?(Hash) ? child['output'] : nil
    raise ArgumentError, 'B concurrency evidence is incomplete' unless
      child.is_a?(Hash) && child['test'] == 'test/integration/rv22_concurrency_integration_test.rb' &&
      child['status'] == 'TESTED' && child['executed'] == true && child['exit_code'] == 0 &&
      child['missing'] == [] && output.is_a?(String) && output.bytesize <= 16 * 1024 * 1024 &&
      output.include?('RUBYVOW_LOAD_AUDIT=PASS') && output.include?(expected_output) &&
      provenance.is_a?(Hash) && provenance['verified'] == true &&
      provenance['in_tree_rubyvow_lib_added'] == false &&
      provenance['suite_process_marker'].to_s.start_with?('RUBYVOW_LOAD_AUDIT=PASS ')
    true
  end

  def validate_install_remove!(scenario, candidate_package_sha256:, trusted_policy_fixture_sha256:)
    replay = scenario['second_environment_replay']
    repair = replay.is_a?(Hash) ? replay['repair_replay'] : nil
    update = scenario['gem_update_invalidation']
    raise ArgumentError, 'C install/remove evidence is incomplete' unless
      update.is_a?(Hash) && update['status'] == 'INVALIDATED' && update['second_gem_built'] == true &&
      update['gem_manager_update_performed'] == true && digest?(update['prior_core_digest']) &&
      digest?(update['updated_core_digest']) && update['prior_core_digest'] != update['updated_core_digest'] &&
      update.dig('initial_install_receipt', 'package_digest') == candidate_package_sha256 &&
      scenario['ordinary_check_exit'].is_a?(Integer) && scenario['ordinary_check_exit'] != 0 &&
      replay.is_a?(Hash) && replay['verified'] == true && replay['second_install_is_distinct'] == true &&
      replay['package_digest_matches_first_environment'] == true &&
      replay['ordinary_output_matches_first_environment'] == true &&
      replay['package_sha256'] == candidate_package_sha256 &&
      repair.is_a?(Hash) && repair['verified'] == true && repair['rows'] == 8 && repair['mismatches'] == 0 &&
      repair['mutation_mismatches'].is_a?(Integer) && repair['mutation_mismatches'].positive? &&
      digest?(repair['repaired_source_sha256']) && repair['policy_fixture_sha256'] == trusted_policy_fixture_sha256
    marker = scenario['service_observation_marker']
    child_output = scenario['service_observation_child_output']
    observation = scenario['service_observation']
    valid_counts = observation.is_a?(Hash) && %w[service_start_counts process_start_counts outbound_attempt_counts].all? do |field|
      counts = observation[field]
      counts.is_a?(Hash) && %w[baseline installed removed].all? { |phase| counts[phase] == 0 }
    end
    raise ArgumentError, 'C service observation is missing or not tied to T12 stdout' unless
      marker.is_a?(String) && marker.start_with?('SCENARIO_C_OBSERVATION=') &&
      child_output.is_a?(String) && child_output.bytesize <= 16 * 1024 * 1024 &&
      child_output.lines.count { |line| line.start_with?('SCENARIO_C_OBSERVATION=') } == 1 &&
      child_output.lines.find { |line| line.start_with?('SCENARIO_C_OBSERVATION=') }&.strip == marker &&
      JSON.parse(marker.delete_prefix('SCENARIO_C_OBSERVATION='), allow_duplicate_key: false) == observation &&
      valid_counts && observation['scope'].is_a?(String) && !observation['scope'].empty? &&
      observation['limitations'].is_a?(Array) && observation['limitations'].all? { |item| item.is_a?(String) && !item.empty? } &&
      observation['verifier_process_starts'].is_a?(Array) &&
      observation['verifier_process_starts'].all? { |event| event.is_a?(Hash) && event['kind'] == 'checker' }
    true
  rescue JSON::ParserError
    raise ArgumentError, 'C service observation is not valid JSON'
  end

  def validate_tasks!(scenario)
    build = scenario['verified_build']
    mappings = build.is_a?(Hash) ? build['artifact_mappings'] : nil
    exclusion = build.is_a?(Hash) ? build['ordinary_ruby_exclusion'] : nil
    events = scenario['events']
    resources = scenario['resource_events']
    task_receipt = parse_receipt(scenario['task_stdout'])
    replay_receipt = parse_receipt(scenario['replay_stdout'])
    failure_observed_index = events.is_a?(Array) ? events.index('failure_observed:controlled child failure') : nil
    raise ArgumentError, 'D task/replay evidence is incomplete' unless
      scenario['task_status'] == 'TESTED' && scenario['replay_process_status'] == 'TESTED' &&
      scenario['replay_status'] == 'TESTED' && scenario['tamper_status'] == 'REFUTED' &&
      scenario['extra_event_status'] == 'REFUTED' && scenario['changed_program_status'] == 'UNKNOWN' &&
      build.is_a?(Hash) && build['status'] == 'VERIFIED_BUILD_STAGED' &&
      build['production_approval'] == false && build['release_promotion'] == false &&
      build['approval_scope'] == 'EXTERNALLY_APPROVED' && build['test_only'] != true &&
      build['approval_key_ephemeral'] != true &&
      digest?(build['external_approval_sha256']) &&
      scenario['cancel_index'].is_a?(Integer) && scenario['release_index'].is_a?(Integer) &&
      scenario['failure_index'].is_a?(Integer) && scenario['join_index'].is_a?(Integer) &&
      scenario['cancel_index'] >= 0 && scenario['cancel_index'] < scenario['release_index'] &&
      scenario['failure_index'] >= 0 && scenario['failure_index'] < scenario['cancel_index'] &&
      failure_observed_index && scenario['failure_index'] < failure_observed_index && failure_observed_index < scenario['cancel_index'] &&
      scenario['cancel_index'] < scenario['join_index'] && scenario['join_index'] < scenario['release_index'] &&
      scenario['release_count'] == 1 && events.is_a?(Array) &&
      events[scenario['failure_index']] == 'failing_child' &&
      events[scenario['cancel_index']] == 'sibling_cancelled' &&
      events[scenario['join_index']] == 'scope_joined_after_cancellation' &&
      events[scenario['release_index']] == 'store_released' &&
      events.include?('sibling_started') && events.include?('sibling_cancelled') &&
      events.include?('failure_observed:controlled child failure') && events.include?('scope_joined_after_cancellation') &&
      events.count('failure_observed:controlled child failure') == 1 && events.count('sibling_cancelled') == 1 &&
      events.count('scope_joined_after_cancellation') == 1 &&
      resources.is_a?(Array) && resources.count('store_acquired') == 1 && resources.count('store_released') == 1 &&
      task_receipt.is_a?(Hash) && task_receipt['events'] == events && task_receipt['resource_events'] == resources &&
      task_receipt['release_count'] == 1 &&
      replay_receipt.is_a?(Hash) && replay_receipt['replay_status'] == 'TESTED' &&
      replay_receipt['tamper_status'] == 'REFUTED' && replay_receipt['extra_event_status'] == 'REFUTED' &&
      replay_receipt['changed_program_status'] == 'UNKNOWN' &&
      mappings.is_a?(Array) && !mappings.empty? && mappings.all? { |mapping| mapping['digest_matches'] == true } &&
      exclusion.is_a?(Hash) && exclusion['excluded'] == true && exclusion['did_not_execute'] == true
  end

  def parse_receipt(value)
    return nil unless value.is_a?(String) && value.bytesize <= 4 * 1024 * 1024
    JSON.parse(value, allow_duplicate_key: false)
  rescue JSON::ParserError
    nil
  end

  # Candidate package bytes are data until this routine has checked the gem
  # metadata and every archived file against the pinned candidate checkout.
  # It rejects gem extensions and all non-regular archive entries.
  def verify_candidate_gem!(candidate_root:, gem_path:, expected_sha256: nil)
    root = File.realpath(candidate_root)
    raise ArgumentError, 'candidate gem must not be a symlink' if File.symlink?(gem_path)
    package_path = File.realpath(gem_path)
    package_stat = File.lstat(package_path)
    raise ArgumentError, 'candidate gem must be a bounded regular file' unless package_stat.file? && !package_stat.symlink? && package_stat.size <= MAX_GEM_BYTES
    bytes = RubyVow::Acceptance.read_bounded_regular_file(package_path, MAX_GEM_BYTES)
    package_digest = Digest::SHA256.hexdigest(bytes)
    raise ArgumentError, 'candidate gem digest mismatch' if expected_sha256 && package_digest != expected_sha256
    package = Gem::Package.new(package_path)
    spec = package.spec
    raise ArgumentError, 'candidate gem metadata is outside the supported packaging contract' unless
      spec.name == 'rubyvow' && spec.version.to_s == '0' && spec.extensions.empty? &&
      spec.require_paths == ['lib'] && spec.bindir == 'exe' && spec.executables == ['rubyvow'] &&
      spec.required_ruby_version.to_s == '>= 3.3'
    source_files = candidate_source_files(root)
    archive = read_gem_data(bytes)
    declared = spec.files.map { |path| safe_relative_gem_path(path) }
    raise ArgumentError, 'candidate gem file list is duplicated or excessive' unless declared.uniq == declared && declared.length <= MAX_GEM_FILES
    expected_files = expected_gem_files(root, source_files)
    raise ArgumentError, 'candidate gem metadata file set differs from pinned packaging rules' unless declared.sort == expected_files.sort
    raise ArgumentError, 'candidate gem archive differs from metadata file list' unless archive.keys.sort == declared.sort
    declared.each do |relative|
      source_path = File.join(root, relative)
      raise ArgumentError, "candidate gem file is absent from source checkout: #{relative}" unless source_files.include?(relative)
      raise ArgumentError, "candidate gem payload differs from pinned source: #{relative}" unless
        Digest::SHA256.hexdigest(archive.fetch(relative)) == Digest::SHA256.file(source_path).hexdigest &&
        archive.fetch(relative).bytesize == File.size(source_path)
    end
    raise ArgumentError, 'candidate gem changed while being inspected' unless Digest::SHA256.file(package_path).hexdigest == package_digest
    { 'package_sha256' => package_digest, 'package_bytes' => bytes.bytesize,
      'package_file_count' => archive.length, 'package_files_sha256' => Digest::SHA256.hexdigest(
        RubyVow::Soundness::ProtectedReceipt.canonical_json(archive.keys.sort.map do |relative|
          { 'path' => relative, 'bytes' => archive.fetch(relative).bytesize,
            'sha256' => Digest::SHA256.hexdigest(archive.fetch(relative)) }
        end)), 'package_version' => spec.version.to_s, 'source_core_sha256' => Digest::SHA256.file(File.join(root, 'lib', 'rubyvow', 'core.rb')).hexdigest }
  end

  def candidate_source_files(root)
    output, error, status = Open3.capture3('git', '-C', root, 'ls-files', '-z')
    raise ArgumentError, "cannot enumerate candidate source: #{error.strip}" unless status.success?
    output.split("\0").reject(&:empty?).map do |relative|
      path = File.join(root, relative)
      stat = File.lstat(path)
      raise ArgumentError, 'candidate tracked source contains a symlink or non-file' unless stat.file? && !stat.symlink?
      relative.tr('\\', '/')
    end
  end

  def expected_gem_files(root, source_files)
    matches = Dir.chdir(root) { GEM_FILE_PATTERNS.flat_map { |pattern| Dir.glob(pattern) }.select { |path| File.file?(path) } }
    expected = matches.map { |path| path.tr('\\', '/') }.uniq.sort
    raise ArgumentError, 'gem packaging rule selected untracked source' unless (expected - source_files).empty?
    expected
  end

  def read_gem_data(bytes)
    data = nil
    outer_names = []
    Gem::Package::TarReader.new(StringIO.new(bytes)).each do |entry|
      name = safe_relative_gem_path(entry.full_name)
      raise ArgumentError, 'candidate gem outer archive has a non-regular entry' unless entry.file? &&
        ['0', "\0", ''].include?(entry.header.typeflag)
      raise ArgumentError, 'candidate gem outer archive has unexpected entries' unless
        %w[data.tar.gz metadata.gz checksums.yaml.gz].include?(name)
      raise ArgumentError, 'candidate gem outer archive has duplicate entries' if outer_names.include?(name)
      outer_names << name
      if name == 'data.tar.gz'
        raise ArgumentError, 'candidate gem data archive exceeds limit' if entry.header.size > MAX_GEM_BYTES
        data = entry.read
      end
    end
    raise ArgumentError, 'candidate gem outer archive is incomplete' unless data && outer_names.include?('metadata.gz')
    files = {}
    total_bytes = 0
    Zlib::GzipReader.wrap(StringIO.new(data)) do |gzip|
      Gem::Package::TarReader.new(gzip).each do |entry|
        typeflag = entry.header.typeflag
        if entry.directory?
          safe_relative_gem_path(entry.full_name.sub(%r{/+\z}, ''))
          next
        end
        name = safe_relative_gem_path(entry.full_name)
        raise ArgumentError, 'candidate gem has non-regular archive entry' unless entry.file? && ['0', "\0", ''].include?(typeflag)
        raise ArgumentError, 'candidate gem archive contains duplicate files' if files.key?(name)
        raise ArgumentError, 'candidate gem archive exceeds file limit' if files.length >= MAX_GEM_FILES
        total_bytes += entry.header.size
        raise ArgumentError, 'candidate gem expanded payload exceeds limit' if total_bytes > MAX_EXPANDED_GEM_BYTES
        content = entry.read
        raise ArgumentError, 'candidate gem archive entry size mismatch' unless content.bytesize == entry.header.size
        files[name] = content
      end
    end
    files
  rescue Zlib::GzipFile::Error, Gem::Package::TarInvalidError => error
    raise ArgumentError, "candidate gem archive is malformed: #{error.class}"
  end

  def safe_relative_gem_path(path)
    value = path.to_s.tr('\\', '/')
    parts = value.split('/')
    raise ArgumentError, 'candidate gem path is unsafe' if value.empty? || value.start_with?('/') || value.match?(/\A[A-Za-z]:/) || parts.any? { |part| part.empty? || part == '.' || part == '..' }
    value
  end

  # Delegates actual candidate test execution to a separately provisioned,
  # hash-pinned unprivileged runner. The runner's protocol is data-only and
  # never receives signing or approval material.
  def run_sandbox_suite(trusted_root:, candidate_root:, candidate_gem:, suite_path:, evidence_path:, approval_inputs:)
    runner = sandbox_runner_identity
    actual_runner_digest = runner.fetch('sha256')
    expected_names = RubyVow::Acceptance::T40_TEST_NAMES.fetch(suite_path)
    ruby_path = File.realpath(RbConfig.ruby)
    safe_tool_env = { 'RUBYVOW_RUBY' => ruby_path }
    %w[RUBYVOW_LEAN RUBYVOW_Z3 RUBYVOW_QUINT].each do |name|
      value = ENV[name]
      safe_tool_env[name] = value if value && !value.empty?
    end
    payload = {
      'protocol' => 'rubyvow.t40.unprivileged.v1',
      'program' => ruby_path,
      'argv' => ["-I#{File.join(trusted_root, 'lib')}", File.join(trusted_root, suite_path), '--verbose'],
      'trusted_root' => trusted_root,
      'candidate_root' => candidate_root,
      'candidate_gem' => candidate_gem,
      'candidate_gem_sha256' => Digest::SHA256.file(candidate_gem).hexdigest,
      'evidence_path' => evidence_path,
      'expected_test_names' => expected_names,
      'environment' => { 'RUBYVOW_T40_CANDIDATE_ROOT' => candidate_root,
        'RUBYVOW_T40_CANDIDATE_GEM' => candidate_gem,
        'RUBYVOW_T40_CANDIDATE_GEM_SHA256' => Digest::SHA256.file(candidate_gem).hexdigest,
        'RUBYVOW_T40_EVIDENCE_FILE' => evidence_path }.merge(safe_tool_env).merge(approval_inputs),
      'constraints' => { 'unprivileged_identity' => true, 'network_access' => false,
        'secrets_unavailable' => true, 'trusted_and_candidate_inputs_read_only' => true,
        'fresh_work_directory' => true, 'wall_timeout_seconds' => 900, 'max_output_bytes' => 32 * 1024 * 1024,
        'postgresql' => { 'enabled' => suite_path == 'test/named/end_to_end_test.rb',
          'storage' => 'fresh-temporary-data-directory', 'binding' => 'private-unix-socket',
          'auth' => 'sandbox-local-trust', 'external_network' => false, 'external_secrets' => false } },
      'public_build_approval' => approval_inputs
    }
    payload['sandbox_runtime'] = sandbox_runtime_manifest
    output = nil
    status = nil
    Dir.mktmpdir('rubyvow-t40-runner-') do |runner_scratch|
      File.chmod(0o700, runner_scratch)
      runner_env = { 'PATH' => ENV.fetch('PATH', ''), 'HOME' => runner_scratch,
        'TMPDIR' => runner_scratch }.merge(T40_SANDBOX_RUNTIME_ENV.to_h do |name|
          [name, ENV.fetch(name)]
        end)
      output, _error, status = Open3.capture3(runner_env, RbConfig.ruby, runner.fetch('path'),
        '--protocol', 'rubyvow.t40.unprivileged.v1',
        stdin_data: JSON.generate(payload), unsetenv_others: true)
    end
    raise ArgumentError, 'sandbox runner output exceeds limit' if output.bytesize > 32 * 1024 * 1024
    raise ArgumentError, 'sandbox runner process failed' unless status.success?
    result = JSON.parse(output, allow_duplicate_key: false)
    required = %w[exit_code stdout stderr evidence_json unprivileged_identity network_disabled secrets_unavailable inputs_read_only postgresql_started postgresql_isolated postgresql_stopped]
    raise ArgumentError, 'sandbox runner response schema is invalid' unless result.is_a?(Hash) && result.keys.sort == required.sort
    raise ArgumentError, 'sandbox runner did not confirm required isolation properties' unless
      result['unprivileged_identity'] == true && result['network_disabled'] == true &&
      result['secrets_unavailable'] == true && result['inputs_read_only'] == true &&
      result['postgresql_started'] == (suite_path == 'test/integration/rv22_concurrency_integration_test.rb') &&
      result['postgresql_isolated'] == true && result['postgresql_stopped'] == true
    summary = result.fetch('stdout').scan(/(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/).last
    raise ArgumentError, 'sandbox suite did not emit a complete test summary' unless summary
    test_names = result.fetch('stdout').lines.filter_map { |line| line[/\b(test_[A-Za-z0-9_]+)\s*=/, 1] }
    runs = Integer(summary[0])
    raise ArgumentError, 'sandbox suite test names differ from pinned suite' unless test_names.sort == expected_names.sort && test_names.length == runs
    suite_record = { 'path' => suite_path, 'test_names' => test_names, 'runs' => runs, 'assertions' => Integer(summary[1]),
      'exit_code' => result.fetch('exit_code'), 'failures' => Integer(summary[2]),
      'errors' => Integer(summary[3]), 'skips' => Integer(summary[4]) }
    evidence_json = result.fetch('evidence_json')
    raise ArgumentError, 'sandbox evidence output is malformed' unless evidence_json.nil? ||
      (evidence_json.is_a?(String) && evidence_json.bytesize <= 16 * 1024 * 1024)
    [suite_record, evidence_json]
  rescue JSON::ParserError, KeyError, TypeError, NoMethodError
    raise ArgumentError, 'sandbox runner returned malformed data'
  end

  def validate_suite_runs!(runs)
    expected = RubyVow::Acceptance::T40_TEST_NAMES
    raise ArgumentError, 'T40 suite runs must cover the exact protected suite set' unless runs.is_a?(Array) && runs.length == expected.length
    by_path = runs.to_h { |item| [item.fetch('path'), item] }
    raise ArgumentError, 'T40 suite paths are duplicated or unexpected' unless by_path.length == runs.length && by_path.keys.sort == expected.keys.sort
    raise ArgumentError, 'T40 suite run failed or has incomplete test coverage' unless RubyVow::Acceptance.valid_t40_suite_runs?(runs)
    runs
  rescue KeyError, NoMethodError
    raise ArgumentError, 'malformed T40 suite run record'
  end

  def validate_pin!(value, pattern, label)
    raise ArgumentError, "invalid #{label}" unless value.is_a?(String) && pattern.match?(value)
  end

  def digest?(value)
    value.is_a?(String) && RubyVow::Soundness::ProtectedReceipt::DIGEST.match?(value)
  end

  # This check is suitable for a protected runner after it has checked out the
  # requested revisions. It refuses dirty/untracked source and compares the
  # exact inventories to caller-provided protected pins.
  def checkout_bindings(trusted_root:, candidate_root:, pins:)
    raise ArgumentError, 'all T40 pins are required' unless pins.is_a?(Hash) && REQUIRED_PINS.all? { |name| pins[name].is_a?(String) }
    raise ArgumentError, 'checkout roots must not be symlinks' if File.symlink?(trusted_root) || File.symlink?(candidate_root)
    trusted_root = File.realpath(trusted_root)
    candidate_root = File.realpath(candidate_root)
    raise ArgumentError, 'candidate and trusted roots must be separate siblings' if candidate_root == trusted_root ||
      candidate_root.start_with?(trusted_root + File::SEPARATOR) || trusted_root.start_with?(candidate_root + File::SEPARATOR)
    trusted_commit = RubyVowTrustedCheckerJob.checkout_revision(trusted_root)
    candidate_commit = RubyVowTrustedCheckerJob.checkout_revision(candidate_root)
    raise ArgumentError, 'trusted checkout commit mismatch' unless trusted_commit == pins.fetch('trusted_commit')
    raise ArgumentError, 'candidate checkout commit mismatch' unless candidate_commit == pins.fetch('candidate_commit')
    [trusted_root, candidate_root].each do |root|
      output, error, status = Open3.capture3('git', '-C', root, 'status', '--porcelain=v1', '--untracked-files=all')
      raise ArgumentError, "cannot check checkout status: #{error.strip}" unless status.success? && output.empty?
    end
    trusted_files = RubyVow::Acceptance.protected_candidate_inventory(trusted_root, expected_commit: trusted_commit)
    candidate_files = RubyVow::Acceptance.protected_candidate_inventory(candidate_root, expected_commit: candidate_commit)
    trusted_digest = Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(trusted_files))
    candidate_digest = Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(candidate_files))
    raise ArgumentError, 'trusted source inventory mismatch' unless trusted_digest == pins.fetch('source_inventory_sha256')
    raise ArgumentError, 'candidate inventory mismatch' unless candidate_digest == pins.fetch('candidate_inventory_sha256')
    sandbox = sandbox_runner_identity
    [trusted_root, candidate_root].each do |root|
      raise ArgumentError, 'sandbox runner must be outside both checkouts' if sandbox.fetch('path').start_with?(root + File::SEPARATOR)
    end
    toolchain_digest = t40_toolchain_digest(sandbox_digest: sandbox.fetch('sha256'))
    raise ArgumentError, 'toolchain mismatch' unless toolchain_digest == pins.fetch('toolchain_sha256')
    core_path = File.join(candidate_root, 'lib', 'rubyvow', 'core.rb')
    core_digest = Digest::SHA256.file(core_path).hexdigest
    { 'trusted_commit' => trusted_commit, 'candidate_commit' => candidate_commit,
      'source_inventory_sha256' => trusted_digest, 'candidate_inventory_sha256' => candidate_digest,
      'toolchain_sha256' => toolchain_digest, 'candidate_core_sha256' => core_digest }
  end

  def external_build_approval_inputs!(trusted_root:, candidate_root:)
    values = T40_BUILD_APPROVAL_ENV.to_h { |name| [name, ENV.fetch(name)] }
    approval_path = validate_external_readonly_file!(values.fetch('RUBYVOW_T40_BUILD_APPROVAL_FILE'),
      trusted_root: trusted_root, candidate_root: candidate_root, limit: 256 * 1024)
    key_path = validate_external_readonly_file!(values.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE'),
      trusted_root: trusted_root, candidate_root: candidate_root, limit: 64 * 1024)
    raise ArgumentError, 'external approval digest pin mismatch' unless Digest::SHA256.file(approval_path).hexdigest == values.fetch('RUBYVOW_T40_BUILD_APPROVAL_SHA256')
    raise ArgumentError, 'external approval public-key pin mismatch' unless Digest::SHA256.file(key_path).hexdigest == values.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256')
    validate_pin!(values.fetch('RUBYVOW_T40_TRUSTED_CHECKER_DIGEST'), RubyVow::Soundness::ProtectedReceipt::DIGEST, 'trusted checker digest')
    approval = JSON.parse(File.binread(approval_path), allow_duplicate_key: false)
    public_key = OpenSSL::PKey.read(File.binread(key_path))
    raise ArgumentError, 'external approval must use a pinned Ed25519 key' unless public_key.oid == 'ED25519'
    raise ArgumentError, 'test-only or malformed build approval is forbidden' unless approval.is_a?(Hash) &&
      approval['schema'] == 1 && approval['status'] == 'APPROVED' && approval['scope'] == 'release_source' &&
      approval['test_only'] != true && approval['approval_id'].is_a?(String) &&
      !approval['approval_id'].downcase.include?('test') && approval['signature'].is_a?(String)
    values.merge('RUBYVOW_T40_BUILD_APPROVAL_FILE' => approval_path,
      'RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE' => key_path)
  rescue JSON::ParserError, OpenSSL::PKey::PKeyError
    raise ArgumentError, 'external build approval inputs are malformed'
  end

  def validate_external_readonly_file!(path, trusted_root:, candidate_root:, limit:)
    raise ArgumentError, 'external approval inputs must not be symlinks' if File.symlink?(path)
    real = File.realpath(path)
    roots = [trusted_root, candidate_root].map { |root| File.realpath(root) }
    raise ArgumentError, 'external approval inputs must be outside checkouts' if roots.any? { |root| real.start_with?(root + File::SEPARATOR) }
    stat = File.lstat(real)
    raise ArgumentError, 'external approval input must be a bounded regular file' unless stat.file? && !stat.symlink? && stat.size <= limit
    real
  end

  def sandbox_runner_identity
    path = ENV.fetch('RUBYVOW_T40_SANDBOX_RUNNER')
    expected = ENV.fetch('RUBYVOW_T40_SANDBOX_RUNNER_SHA256')
    raise ArgumentError, 'sandbox runner cannot be a symlink' if File.symlink?(path)
    real = File.realpath(path)
    raise ArgumentError, 'sandbox runner must be a regular executable' unless File.file?(real) && !File.symlink?(real)
    actual = Digest::SHA256.file(real).hexdigest
    raise ArgumentError, 'sandbox runner pin mismatch' unless digest?(expected) && actual == expected
    { 'path' => real, 'sha256' => actual }
  end

  def t40_toolchain_digest(sandbox_digest: sandbox_runner_identity.fetch('sha256'))
    toolchain = RubyVowTrustedCheckerJob.protected_toolchain_manifest
    sandbox_runtime = sandbox_runtime_manifest
    Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(
      'tools' => toolchain, 't40_unprivileged_runner_sha256' => sandbox_digest,
      't40_sandbox_runtime' => sandbox_runtime))
  end

  def sandbox_runtime_manifest
    values = T40_SANDBOX_RUNTIME_ENV.to_h { |name| [name, ENV.fetch(name)] }
    bwrap = pinned_runtime_file(values.fetch('RUBYVOW_T40_BWRAP'), values.fetch('RUBYVOW_T40_BWRAP_SHA256'))
    pg_dir = File.realpath(values.fetch('RUBYVOW_T40_POSTGRES_BIN_DIR'))
    raise ArgumentError, 'PostgreSQL binary directory must be a real directory' unless File.directory?(pg_dir) &&
      !path_has_symlink_component?(values.fetch('RUBYVOW_T40_POSTGRES_BIN_DIR'))
    digest_env = { 'initdb' => 'RUBYVOW_T40_INITDB_SHA256', 'pg_ctl' => 'RUBYVOW_T40_PG_CTL_SHA256',
      'postgres' => 'RUBYVOW_T40_POSTGRES_SHA256' }
    pg = %w[initdb pg_ctl postgres].to_h do |name|
      path = File.join(pg_dir, name)
      [name, pinned_runtime_file(path, values.fetch(digest_env.fetch(name)))]
    end
    { 'bwrap' => bwrap, 'postgresql' => pg }
  end

  def pinned_runtime_file(path, expected_sha256)
    raise ArgumentError, 'sandbox runtime executable must not be a symlink' if path_has_symlink_component?(path)
    real = File.realpath(path)
    stat = File.lstat(real)
    raise ArgumentError, 'sandbox runtime executable must be a regular file' unless stat.file? && !stat.symlink?
    digest = Digest::SHA256.file(real).hexdigest
    raise ArgumentError, 'sandbox runtime executable pin mismatch' unless digest?(expected_sha256) && digest == expected_sha256
    { 'path' => real, 'sha256' => digest, 'bytes' => stat.size }
  end

  def path_has_symlink_component?(path)
    absolute = File.expand_path(path)
    cursor = File::SEPARATOR
    absolute.split(File::SEPARATOR).reject(&:empty?).any? do |part|
      cursor = File.join(cursor, part)
      File.symlink?(cursor)
    end
  end

  def run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.banner = 'Usage: ruby tools/t40_protected_job.rb --candidate-root DIR --candidate-gem REL --output FILE'
      parser.on('--candidate-root DIR') { |value| options[:candidate_root] = value }
      parser.on('--candidate-gem REL') { |value| options[:candidate_gem] = value }
      parser.on('--output FILE') { |value| options[:output] = value }
    end.parse!(argv)
    raise ArgumentError, 'candidate root, candidate gem, and output are required' unless
      %i[candidate_root candidate_gem output].all? { |key| options[key] }
    trusted_root = File.realpath(File.expand_path('..', __dir__))
    raise ArgumentError, 'candidate root must not be a symlink' if File.symlink?(options.fetch(:candidate_root))
    candidate_root = File.realpath(options.fetch(:candidate_root))
    if ENV['GITHUB_WORKSPACE']
      expected_root = File.join(File.realpath(ENV.fetch('GITHUB_WORKSPACE')), 'candidate')
      raise ArgumentError, 'candidate root must be the protected workspace candidate checkout' unless candidate_root == expected_root
    end
    candidate_gem = candidate_relative_file(candidate_root, options.fetch(:candidate_gem))
    gem_receipt = verify_candidate_gem!(candidate_root: candidate_root, gem_path: candidate_gem,
      expected_sha256: ENV.fetch('RUBYVOW_T40_CANDIDATE_GEM_SHA256'))
    approval_inputs = external_build_approval_inputs!(trusted_root: trusted_root, candidate_root: candidate_root)
    pins = REQUIRED_PINS.to_h { |name| [name, ENV.fetch("RUBYVOW_T40_#{name.upcase}")] }
    bindings = checkout_bindings(trusted_root: trusted_root, candidate_root: candidate_root, pins: pins)
    suite_runs = []
    evidence_json = nil
    evidence_path = 'runner-output/t40-e2e-evidence.json'
    T40_TEST_PATHS.each do |suite_path|
      suite_run, suite_evidence = run_sandbox_suite(trusted_root: trusted_root, candidate_root: candidate_root,
        candidate_gem: candidate_gem, suite_path: suite_path, evidence_path: evidence_path,
        approval_inputs: approval_inputs)
      suite_runs << suite_run
      evidence_json = suite_evidence if suite_path == 'test/named/end_to_end_test.rb'
    end
    raise ArgumentError, 'trusted end-to-end suite did not return scenario evidence' unless evidence_json
    evidence = JSON.parse(evidence_json, allow_duplicate_key: false)
    if evidence.is_a?(Hash) && evidence['scenarios'].is_a?(Hash) && !evidence['scenarios'].key?('B_concurrency')
      concurrency_child = evidence.dig('scenarios', 'B_orders', 'concurrency_child')
      evidence['scenarios']['B_concurrency'] = { 'status' => concurrency_child.is_a?(Hash) ? concurrency_child['status'] : 'UNSUPPORTED',
        'concurrency_child' => concurrency_child }
    end
    evidence['candidate_package_sha256'] = gem_receipt.fetch('package_sha256')
    evidence['candidate_package_files_sha256'] = gem_receipt.fetch('package_files_sha256')
    evidence['sandbox_runner_sha256'] = sandbox_runner_identity.fetch('sha256')
    evidence['external_build_approval_sha256'] = approval_inputs.fetch('RUBYVOW_T40_BUILD_APPROVAL_SHA256')
    evidence['external_build_public_key_sha256'] = approval_inputs.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256')
    evidence['trusted_checker_digest'] = approval_inputs.fetch('RUBYVOW_T40_TRUSTED_CHECKER_DIGEST')
    evidence['trusted_policy_fixture_sha256'] = Digest::SHA256.file(
      File.join(trusted_root, 'test', 'fixtures', 'document_policy_conformance.json')).hexdigest
    raise ArgumentError, 'candidate gem changed during sandbox execution' unless
      Digest::SHA256.file(candidate_gem).hexdigest == gem_receipt.fetch('package_sha256')
    raise ArgumentError, 'external build approval changed during sandbox execution' unless
      external_build_approval_inputs!(trusted_root: trusted_root, candidate_root: candidate_root) == approval_inputs
    raise ArgumentError, 'checkout or toolchain changed during sandbox execution' unless
      checkout_bindings(trusted_root: trusted_root, candidate_root: candidate_root, pins: pins) == bindings
    payload = build_payload(evidence: evidence, suite_runs: suite_runs,
      **bindings.transform_keys(&:to_sym))
    output_path = File.expand_path(options.fetch(:output))
    raise ArgumentError, 'output path must not be a symlink' if File.symlink?(output_path)
    temporary = "#{output_path}.tmp-#{Process.pid}-#{SecureRandom.hex(6)}"
    File.binwrite(temporary, JSON.pretty_generate(payload) + "\n")
    File.rename(temporary, output_path)
    puts JSON.generate('status' => 'UNSIGNED_T40_PAYLOAD_CANDIDATE', 'release_promotion' => false,
      'payload_sha256' => Digest::SHA256.file(options.fetch(:output)).hexdigest)
    0
  rescue StandardError => error
    warn "T40 payload candidate rejected: #{error.class}"
    1
  ensure
    File.delete(temporary) if temporary && File.file?(temporary)
  end

  T40_TEST_PATHS = RubyVow::Acceptance::T40_TEST_NAMES.keys.freeze

  def read_json(path)
    raise ArgumentError, 'JSON input must be a regular non-symlink file' unless File.file?(path) && !File.symlink?(path)
    raise ArgumentError, 'JSON input exceeds limit' if File.size(path) > 16 * 1024 * 1024
    JSON.parse(File.binread(path), allow_duplicate_key: false)
  end

  def candidate_relative_file(root, relative)
    path = Pathname(relative)
    raise ArgumentError, 'evidence path must be candidate-relative' if path.absolute? || path.each_filename.any? { |part| part == '..' }
    file = File.realpath(File.join(root, relative))
    raise ArgumentError, 'evidence path escapes candidate checkout' unless file.start_with?(root + File::SEPARATOR)
    raise ArgumentError, 'evidence must be a regular non-symlink file' unless File.file?(file) && !File.symlink?(file)
    file
  end
end

exit RubyVowT40ProtectedJob.run(ARGV) if $PROGRAM_NAME == __FILE__
