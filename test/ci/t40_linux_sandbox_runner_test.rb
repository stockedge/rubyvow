# frozen_string_literal: true

require 'minitest/autorun'
require_relative '../../tools/t40_linux_sandbox_runner'

class T40LinuxSandboxRunnerTest < Minitest::Test
  def test_isolation_contract_requires_private_local_postgres_only_for_rv22
    base = { 'unprivileged_identity' => true, 'network_access' => false,
      'secrets_unavailable' => true, 'trusted_and_candidate_inputs_read_only' => true,
      'fresh_work_directory' => true, 'wall_timeout_seconds' => 900,
      'max_output_bytes' => 32 * 1024 * 1024 }
    pg = { 'enabled' => true, 'storage' => 'fresh-temporary-data-directory',
      'binding' => 'private-unix-socket', 'auth' => 'sandbox-local-trust',
      'external_network' => false, 'external_secrets' => false }
    assert RubyVowT40LinuxSandboxRunner.validate_constraints!(base.merge('postgresql' => pg),
      'test/named/end_to_end_test.rb')

    no_pg = pg.merge('enabled' => false)
    assert RubyVowT40LinuxSandboxRunner.validate_constraints!(base.merge('postgresql' => no_pg),
      'test/named/t40_repaired_policy_proof_test.rb')
    assert_raises(ArgumentError) do
      RubyVowT40LinuxSandboxRunner.validate_constraints!(base.merge('network_access' => true, 'postgresql' => no_pg),
        'test/named/end_to_end_test.rb')
    end
    assert_raises(ArgumentError) do
      RubyVowT40LinuxSandboxRunner.validate_constraints!(base.merge('postgresql' => pg),
        'test/named/t40_second_environment_test.rb')
    end
    assert_raises(ArgumentError) do
      RubyVowT40LinuxSandboxRunner.validate_constraints!(base.merge('postgresql' => no_pg),
        'test/named/end_to_end_test.rb')
    end
    assert_raises(ArgumentError) do
      RubyVowT40LinuxSandboxRunner.validate_constraints!(base.merge('candidate_controls_network' => true,
        'postgresql' => no_pg), 'test/named/t40_second_environment_test.rb')
    end
  end

  def test_request_and_environment_reject_candidate_supplied_execution_or_secrets
    assert_raises(ArgumentError) { RubyVowT40LinuxSandboxRunner.validate_request!({}) }
    assert_raises(ArgumentError) do
      RubyVowT40LinuxSandboxRunner.validate_environment!({ 'AWS_SECRET_ACCESS_KEY' => 'nope' }, '/trusted', '/candidate', '/candidate/app.gem')
    end
    assert_raises(ArgumentError) { RubyVowT40LinuxSandboxRunner.safe_relative_path!('../evidence.json') }
    assert_raises(ArgumentError) { RubyVowT40LinuxSandboxRunner.safe_relative_path!('/tmp/evidence.json') }
    assert_equal 'runner-output/evidence.json', RubyVowT40LinuxSandboxRunner.safe_relative_path!('runner-output/evidence.json')
  end

  def test_non_system_runtime_tools_are_rejected
    refute RubyVowT40LinuxSandboxRunner.under_system_runtime?('/home/build/.local/bin/lean')
    refute RubyVowT40LinuxSandboxRunner.under_system_runtime?('/root/.elan/bin/lean')
  end

  def test_bubblewrap_plan_clears_host_environment_and_enters_trusted_wrapper
    runtime = { 'bwrap' => { 'path' => '/usr/bin/bwrap' },
      'postgresql' => { 'initdb' => { 'path' => '/usr/bin/initdb' },
        'pg_ctl' => { 'path' => '/usr/bin/pg_ctl' }, 'postgres' => { 'path' => '/usr/bin/postgres' } } }
    approval = { 'RUBYVOW_T40_BUILD_APPROVAL_FILE' => '/srv/approval.json',
      'RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE' => '/srv/public.pem' }
    request = { 'trusted_root' => '/srv/trusted', 'candidate_root' => '/srv/candidate',
      'candidate_gem' => '/srv/candidate/rubyvow.gem', 'public_build_approval' => approval,
      'program' => '/usr/bin/ruby' }
    command = RubyVowT40LinuxSandboxRunner.bubblewrap_command(request, runtime,
      '/scratch/request.json', '/scratch/sandbox-entry.rb', 'test/named/end_to_end_test.rb',
      candidate_gem_snapshot: '/scratch/candidate.gem', approval_snapshot: '/scratch/approval.json',
      key_snapshot: '/scratch/public-key.pem', empty_git_file: '/scratch/git-file', empty_git_dir: '/scratch/git-dir')
    assert_includes command, '--clearenv'
    assert_includes command, '--unshare-net'
    assert_includes command, '1073741824'
    assert_equal ['/usr/bin/ruby', '/t40/sandbox-entry.rb'], command.last(2)
    assert_includes command, '/scratch/candidate.gem'
    assert_includes command, '/candidate/rubyvow.gem'
    entry = RubyVowT40LinuxSandboxRunner.sandbox_entry_source
    assert_includes entry, "env['RUBYVOW_T40_BUILD_APPROVAL_FILE'] ="
    assert_includes entry, "env['RUBYVOW_PG_URL'] ="
    assert_includes entry, "readonly_inputs = ['/trusted', '/candidate'"
    assert_includes entry, "network_isolated = File.stat('/proc/self/ns/net').ino != request.fetch('host_net_namespace_inode')"
  end

  def test_sandbox_request_hides_host_checkout_and_approval_paths
    Dir.mktmpdir('t40-request-test-') do |root|
      trusted = File.join(root, 'private-trusted-checkout')
      candidate = File.join(root, 'private-candidate-checkout')
      Dir.mkdir(trusted)
      Dir.mkdir(candidate)
      gem_path = File.join(candidate, 'pkg', 'rubyvow.gem')
      FileUtils.mkdir_p(File.dirname(gem_path))
      File.binwrite(gem_path, 'package')
      approval = { 'RUBYVOW_T40_BUILD_APPROVAL_FILE' => File.join(root, 'private-approval.json'),
        'RUBYVOW_T40_BUILD_APPROVAL_SHA256' => 'a' * 64,
        'RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE' => File.join(root, 'private-key.pem'),
        'RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256' => 'b' * 64,
        'RUBYVOW_T40_TRUSTED_CHECKER_DIGEST' => 'c' * 64 }
      request = { 'trusted_root' => trusted, 'candidate_root' => candidate, 'candidate_gem' => gem_path,
        'argv' => ["-I#{File.join(trusted, 'lib')}", File.join(trusted, 'test/named/end_to_end_test.rb'), '--verbose'],
        'environment' => { 'RUBYVOW_T40_CANDIDATE_ROOT' => candidate,
          'RUBYVOW_T40_CANDIDATE_GEM' => gem_path,
          'RUBYVOW_T40_BUILD_APPROVAL_FILE' => approval.fetch('RUBYVOW_T40_BUILD_APPROVAL_FILE'),
          'RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE' => approval.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE') },
        'public_build_approval' => approval }
      visible = RubyVowT40LinuxSandboxRunner.sandbox_visible_request(request, 'test/named/end_to_end_test.rb')
      serialized = JSON.generate(visible)
      refute_includes serialized, root
      assert_equal 0, visible.fetch('host_net_namespace_inode')
      assert_equal '/trusted', visible.fetch('trusted_root')
      assert_equal '/candidate/pkg/rubyvow.gem', visible.fetch('candidate_gem')
      assert_equal '/t40/public/approval.json', visible.dig('public_build_approval', 'RUBYVOW_T40_BUILD_APPROVAL_FILE')
    end
  end

  def test_pinned_inputs_are_copied_by_digest_and_reject_mismatch
    Dir.mktmpdir('t40-snapshot-test-') do |root|
      source = File.join(root, 'input')
      snapshot = File.join(root, 'snapshot')
      File.binwrite(source, 'pinned bytes')
      digest = Digest::SHA256.hexdigest('pinned bytes')
      assert_equal snapshot, RubyVowT40LinuxSandboxRunner.snapshot_file!(source, digest, snapshot, 100)
      assert_equal 'pinned bytes', File.binread(snapshot)
      assert_raises(ArgumentError) do
        RubyVowT40LinuxSandboxRunner.snapshot_file!(source, '0' * 64, File.join(root, 'bad'), 100)
      end
    end
  end

  def test_git_metadata_and_ignored_host_outputs_are_not_visible_in_sandbox
    Dir.mktmpdir('t40-mask-test-') do |root|
      trusted = File.join(root, 'trusted')
      candidate = File.join(root, 'candidate')
      [trusted, candidate].each do |checkout|
        Dir.mkdir(checkout)
        File.write(File.join(checkout, '.git'), 'gitdir: /private/metadata')
        Dir.mkdir(File.join(checkout, 'work'))
        Dir.mkdir(File.join(checkout, 'artifacts'))
      end
      runtime = { 'bwrap' => { 'path' => '/usr/bin/bwrap' }, 'postgresql' => {
        'initdb' => { 'path' => '/usr/bin/initdb' }, 'pg_ctl' => { 'path' => '/usr/bin/pg_ctl' },
        'postgres' => { 'path' => '/usr/bin/postgres' } } }
      request = { 'trusted_root' => trusted, 'candidate_root' => candidate,
        'candidate_gem' => File.join(candidate, 'artifacts', 'rubyvow.gem'),
        'public_build_approval' => { 'RUBYVOW_T40_BUILD_APPROVAL_FILE' => '/srv/approval.json',
          'RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE' => '/srv/public.pem' }, 'program' => '/usr/bin/ruby' }
      command = RubyVowT40LinuxSandboxRunner.bubblewrap_command(request, runtime, '/scratch/request.json',
        '/scratch/sandbox-entry.rb', 'test/named/end_to_end_test.rb', candidate_gem_snapshot: '/scratch/candidate.gem',
        approval_snapshot: '/scratch/approval.json', key_snapshot: '/scratch/public-key.pem',
        empty_git_file: '/scratch/git-file', empty_git_dir: '/scratch/git-dir')
      assert_includes command, '/trusted/.git'
      assert_includes command, '/candidate/.git'
      assert_includes command, '/trusted/work'
      assert_includes command, '/candidate/artifacts'
      assert_operator command.index('/candidate/artifacts'), :<, command.index('/scratch/candidate.gem')
      refute_includes command, File.join(trusted, '.git')
    end
  end
end
