# frozen_string_literal: true

require 'minitest/autorun'
require 'digest'
require 'open3'
require 'tmpdir'
require 'fileutils'
require 'rubygems/package'
require 'json'
require_relative '../../tools/t40_protected_job'

class T40ProtectedJobTest < Minitest::Test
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
