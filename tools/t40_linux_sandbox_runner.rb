# frozen_string_literal: true

require 'digest'
require 'fileutils'
require 'json'
require 'open3'
require 'pathname'
require 'rbconfig'
require 'securerandom'
require 'tmpdir'
require 'timeout'

# Linux-only protocol endpoint for tools/t40_protected_job.rb. Candidate Ruby
# runs only inside bubblewrap's user, mount, PID, IPC, UTS, and network
# namespaces. All host inputs are read-only; the only writable files live on
# the sandbox's temporary filesystem.
module RubyVowT40LinuxSandboxRunner
  module_function

  PROTOCOL = 'rubyvow.t40.unprivileged.v1'
  MAX_REQUEST_BYTES = 1 * 1024 * 1024
  MAX_CAPTURE_BYTES = 16 * 1024 * 1024
  MAX_EVIDENCE_BYTES = 16 * 1024 * 1024
  SUITES = {
    'test/named/end_to_end_test.rb' => ['test_final_scenario_candidates_run_from_installed_gem_and_never_promote_release_claims'],
    'test/named/t40_repaired_policy_proof_test.rb' => [
      'test_lean_proof_is_bound_to_accepted_repaired_source_and_detects_mutation',
      'test_rejects_source_outside_the_structural_bridge'
    ],
    'test/named/t40_second_environment_test.rb' => ['test_same_gem_package_replays_installed_only_scenario_in_fresh_gem_home']
  }.freeze
  ENV_ALLOWLIST = %w[
    RUBYVOW_T40_CANDIDATE_ROOT RUBYVOW_T40_CANDIDATE_GEM RUBYVOW_T40_CANDIDATE_GEM_SHA256
    RUBYVOW_T40_EVIDENCE_FILE RUBYVOW_RUBY RUBYVOW_LEAN RUBYVOW_Z3 RUBYVOW_QUINT
    RUBYVOW_T40_BUILD_APPROVAL_FILE RUBYVOW_T40_BUILD_APPROVAL_SHA256
    RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256
    RUBYVOW_T40_TRUSTED_CHECKER_DIGEST
  ].freeze

  def run(argv)
    raise ArgumentError, 'expected protocol switch' unless argv == ['--protocol', PROTOCOL]
    raise ArgumentError, 'runner is supported only on Linux' unless RUBY_PLATFORM.include?('linux')
    raw = STDIN.read(MAX_REQUEST_BYTES + 1)
    raise ArgumentError, 'request exceeds size limit' if raw.bytesize > MAX_REQUEST_BYTES
    request = JSON.parse(raw, allow_duplicate_key: false)
    validate_request!(request)
    result = execute_request(request)
    STDOUT.write(JSON.generate(result))
    STDOUT.write("\n")
    0
  rescue StandardError => error
    # Avoid exposing host paths, approval content, or child output on failure.
    warn "T40 Linux sandbox rejected request: #{error.class}"
    1
  end

  def validate_request!(request)
    required = %w[protocol program argv trusted_root candidate_root candidate_gem candidate_gem_sha256
      evidence_path expected_test_names environment constraints public_build_approval sandbox_runtime]
    raise ArgumentError, 'request schema differs' unless request.is_a?(Hash) && request.keys.sort == required.sort
    raise ArgumentError, 'protocol differs' unless request.fetch('protocol') == PROTOCOL
    trusted_root = checked_directory(request.fetch('trusted_root'))
    candidate_root = checked_directory(request.fetch('candidate_root'))
    raise ArgumentError, 'checkout roots overlap' if trusted_root == candidate_root ||
      trusted_root.start_with?(candidate_root + File::SEPARATOR) || candidate_root.start_with?(trusted_root + File::SEPARATOR)
    candidate_gem = checked_regular_file(request.fetch('candidate_gem'))
    raise ArgumentError, 'candidate gem is outside candidate root' unless candidate_gem.start_with?(candidate_root + File::SEPARATOR)
    raise ArgumentError, 'candidate gem digest mismatch' unless digest_file(candidate_gem) == request.fetch('candidate_gem_sha256')

    suite_relative = suite_relative_path(request.fetch('argv'), trusted_root)
    expected_names = SUITES.fetch(suite_relative)
    raise ArgumentError, 'test names differ from protected suite inventory' unless request.fetch('expected_test_names') == expected_names
    validate_program!(request.fetch('program'))
    validate_runtime!(request.fetch('sandbox_runtime'))
    validate_environment!(request.fetch('environment'), trusted_root, candidate_root, candidate_gem)
    validate_approval_inputs!(request.fetch('public_build_approval'), trusted_root, candidate_root)
    validate_constraints!(request.fetch('constraints'), suite_relative)
    safe_relative_path!(request.fetch('evidence_path'))
    true
  end

  def checked_directory(path)
    raise ArgumentError, 'directory path is not absolute' unless path.is_a?(String) && Pathname(path).absolute?
    raise ArgumentError, 'directory path has symlink components' if symlink_component?(path)
    real = File.realpath(path)
    raise ArgumentError, 'directory is not a real directory' unless File.directory?(real)
    real
  end

  def checked_regular_file(path)
    raise ArgumentError, 'file path is not absolute' unless path.is_a?(String) && Pathname(path).absolute?
    raise ArgumentError, 'file path has symlink components' if symlink_component?(path)
    real = File.realpath(path)
    stat = File.lstat(real)
    raise ArgumentError, 'file is not regular' unless stat.file? && !stat.symlink?
    real
  end

  def suite_relative_path(argv, trusted_root)
    raise ArgumentError, 'suite argv shape differs' unless argv.is_a?(Array) && argv.length == 3 && argv.last == '--verbose'
    include_arg = argv.fetch(0)
    source = argv.fetch(1)
    raise ArgumentError, 'Ruby include path differs' unless include_arg == "-I#{File.join(trusted_root, 'lib')}"
    path = checked_regular_file(source)
    raise ArgumentError, 'suite source is outside trusted checkout' unless path.start_with?(trusted_root + File::SEPARATOR)
    relative = path.delete_prefix(trusted_root + File::SEPARATOR).tr('\\', '/')
    raise ArgumentError, 'suite is not in the protected inventory' unless SUITES.key?(relative)
    relative
  end

  def validate_program!(path)
    program = checked_regular_file(path)
    raise ArgumentError, 'Ruby runtime must be from the system runtime tree' unless under_system_runtime?(program)
    true
  end

  def validate_runtime!(runtime)
    raise ArgumentError, 'sandbox runtime schema differs' unless runtime.is_a?(Hash) && runtime.keys.sort == %w[bwrap postgresql]
    [runtime.fetch('bwrap'), *runtime.fetch('postgresql').values].each do |item|
      raise ArgumentError, 'runtime executable manifest is malformed' unless item.is_a?(Hash) &&
        item.keys.sort == %w[bytes path sha256] && item.fetch('bytes').is_a?(Integer) && item.fetch('bytes').positive?
      path = checked_regular_file(item.fetch('path'))
      raise ArgumentError, 'runtime executable is outside system runtime tree' unless under_system_runtime?(path)
      raise ArgumentError, 'runtime executable digest mismatch' unless digest_file(path) == item.fetch('sha256')
      raise ArgumentError, 'runtime executable size mismatch' unless File.size(path) == item.fetch('bytes')
    end
    pg = runtime.fetch('postgresql')
    raise ArgumentError, 'PostgreSQL executable set differs' unless pg.keys.sort == %w[initdb pg_ctl postgres]
    configured_bwrap = File.realpath(ENV.fetch('RUBYVOW_T40_BWRAP'))
    raise ArgumentError, 'bubblewrap path differs from job pin' unless runtime.dig('bwrap', 'path') == configured_bwrap &&
      runtime.dig('bwrap', 'sha256') == ENV.fetch('RUBYVOW_T40_BWRAP_SHA256')
    pg_dir = File.realpath(ENV.fetch('RUBYVOW_T40_POSTGRES_BIN_DIR'))
    pins = { 'initdb' => 'RUBYVOW_T40_INITDB_SHA256', 'pg_ctl' => 'RUBYVOW_T40_PG_CTL_SHA256',
      'postgres' => 'RUBYVOW_T40_POSTGRES_SHA256' }
    pg.each do |name, item|
      raise ArgumentError, 'PostgreSQL path differs from job pin' unless item.fetch('path') == File.join(pg_dir, name) &&
        item.fetch('sha256') == ENV.fetch(pins.fetch(name))
    end
    true
  end

  def validate_environment!(environment, trusted_root, candidate_root, candidate_gem)
    raise ArgumentError, 'sandbox environment must be an object' unless environment.is_a?(Hash)
    raise ArgumentError, 'sandbox environment contains unexpected keys' unless (environment.keys - ENV_ALLOWLIST).empty?
    raise ArgumentError, 'candidate path environment differs' unless environment['RUBYVOW_T40_CANDIDATE_ROOT'] == candidate_root &&
      File.realpath(environment.fetch('RUBYVOW_T40_CANDIDATE_GEM')) == candidate_gem &&
      environment.fetch('RUBYVOW_T40_CANDIDATE_GEM_SHA256') == digest_file(candidate_gem)
    raise ArgumentError, 'trusted Ruby identity differs' unless File.realpath(environment.fetch('RUBYVOW_RUBY')) == File.realpath(RbConfig.ruby)
    environment.each do |name, value|
      raise ArgumentError, 'environment values must be strings' unless value.is_a?(String)
      raise ArgumentError, 'tool path is outside system runtime tree' if %w[RUBYVOW_RUBY RUBYVOW_LEAN RUBYVOW_Z3 RUBYVOW_QUINT].include?(name) && !under_system_runtime?(File.realpath(value))
    end
    true
  end

  def validate_approval_inputs!(approval, trusted_root, candidate_root)
    raise ArgumentError, 'approval input schema differs' unless approval.is_a?(Hash) &&
      approval.keys.sort == %w[RUBYVOW_T40_BUILD_APPROVAL_FILE RUBYVOW_T40_BUILD_APPROVAL_SHA256
        RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256 RUBYVOW_T40_TRUSTED_CHECKER_DIGEST].sort
    approval_file = checked_regular_file(approval.fetch('RUBYVOW_T40_BUILD_APPROVAL_FILE'))
    key_file = checked_regular_file(approval.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE'))
    [trusted_root, candidate_root].each do |root|
      raise ArgumentError, 'approval input is inside a checkout' if approval_file.start_with?(root + File::SEPARATOR) || key_file.start_with?(root + File::SEPARATOR)
    end
    raise ArgumentError, 'approval digest mismatch' unless digest_file(approval_file) == approval.fetch('RUBYVOW_T40_BUILD_APPROVAL_SHA256')
    raise ArgumentError, 'approval public-key digest mismatch' unless digest_file(key_file) == approval.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256')
    raise ArgumentError, 'checker digest malformed' unless approval.fetch('RUBYVOW_T40_TRUSTED_CHECKER_DIGEST').match?(/\A[0-9a-f]{64}\z/)
    true
  end

  def validate_constraints!(constraints, suite_relative)
    # The end-to-end T40 suite launches the RV22 PostgreSQL child itself, so
    # PostgreSQL must be provisioned for that outer test process.
    expected_pg = suite_relative == 'test/named/end_to_end_test.rb'
    raise ArgumentError, 'isolation constraints differ' unless constraints.is_a?(Hash) &&
      constraints.keys.sort == %w[fresh_work_directory max_output_bytes network_access postgresql secrets_unavailable
        trusted_and_candidate_inputs_read_only unprivileged_identity wall_timeout_seconds].sort &&
      constraints['unprivileged_identity'] == true && constraints['network_access'] == false &&
      constraints['secrets_unavailable'] == true && constraints['trusted_and_candidate_inputs_read_only'] == true &&
      constraints['fresh_work_directory'] == true && constraints['wall_timeout_seconds'] == 900 &&
      constraints['max_output_bytes'] == 32 * 1024 * 1024
    pg = constraints.fetch('postgresql')
    raise ArgumentError, 'PostgreSQL sandbox contract differs' unless pg.is_a?(Hash) &&
      pg.keys.sort == %w[auth binding enabled external_network external_secrets storage].sort &&
      pg['enabled'] == expected_pg && pg['storage'] == 'fresh-temporary-data-directory' &&
      pg['binding'] == 'private-unix-socket' && pg['auth'] == 'sandbox-local-trust' &&
      pg['external_network'] == false && pg['external_secrets'] == false
    true
  end

  def execute_request(request)
    runtime = request.fetch('sandbox_runtime')
    suite_relative = suite_relative_path(request.fetch('argv'), File.realpath(request.fetch('trusted_root')))
    Dir.mktmpdir('rubyvow-t40-bwrap-') do |scratch|
      File.chmod(0o700, scratch)
      request_file = File.join(scratch, 'request.json')
      wrapper_file = File.join(scratch, 'sandbox-entry.rb')
      empty_git_file = File.join(scratch, 'empty-git-file')
      empty_git_dir = File.join(scratch, 'empty-git-dir')
      candidate_gem_snapshot = snapshot_file!(request.fetch('candidate_gem'), request.fetch('candidate_gem_sha256'),
        File.join(scratch, 'candidate.gem'), 256 * 1024 * 1024)
      approval = request.fetch('public_build_approval')
      approval_snapshot = snapshot_file!(approval.fetch('RUBYVOW_T40_BUILD_APPROVAL_FILE'),
        approval.fetch('RUBYVOW_T40_BUILD_APPROVAL_SHA256'), File.join(scratch, 'approval.json'), 16 * 1024 * 1024)
      key_snapshot = snapshot_file!(approval.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE'),
        approval.fetch('RUBYVOW_T40_BUILD_PUBLIC_KEY_SHA256'), File.join(scratch, 'public-key.pem'), 64 * 1024)
      host_net_namespace_inode = File.stat('/proc/self/ns/net').ino
      File.binwrite(request_file, JSON.generate(sandbox_visible_request(request, suite_relative,
        host_net_namespace_inode: host_net_namespace_inode)))
      File.binwrite(wrapper_file, sandbox_entry_source)
      File.binwrite(empty_git_file, "gitdir: /redacted\n")
      Dir.mkdir(empty_git_dir)
      File.chmod(0o444, request_file)
      File.chmod(0o444, wrapper_file)
      File.chmod(0o444, empty_git_file)
      File.chmod(0o555, empty_git_dir)
      command = bubblewrap_command(request, runtime, request_file, wrapper_file, suite_relative,
        candidate_gem_snapshot: candidate_gem_snapshot, approval_snapshot: approval_snapshot, key_snapshot: key_snapshot,
        empty_git_file: empty_git_file, empty_git_dir: empty_git_dir)
      stdout, _stderr, status = bounded_process({}, command, timeout_seconds: 930)
      raise ArgumentError, 'bubblewrap sandbox failed' unless status&.success?
      response = JSON.parse(stdout, allow_duplicate_key: false)
      response
    end
  end

  def snapshot_file!(source_path, expected_sha256, destination, max_bytes)
    bytes = File.open(source_path, 'rb') { |file| file.read(max_bytes + 1) }
    raise ArgumentError, 'pinned input exceeds size limit' if bytes.bytesize > max_bytes
    raise ArgumentError, 'pinned input digest mismatch' unless Digest::SHA256.hexdigest(bytes) == expected_sha256
    File.open(destination, 'wb', 0o600) do |file|
      file.write(bytes)
      file.flush
      file.fsync
    end
    File.chmod(0o444, destination)
    raise ArgumentError, 'pinned input snapshot mismatch' unless digest_file(destination) == expected_sha256
    destination
  end

  def sandbox_visible_request(request, suite_relative, host_net_namespace_inode: 0)
    candidate_root = File.realpath(request.fetch('candidate_root'))
    candidate_gem = File.realpath(request.fetch('candidate_gem'))
    candidate_relative = candidate_gem.delete_prefix(candidate_root + File::SEPARATOR).tr('\\', '/')
    visible = JSON.parse(JSON.generate(request), allow_duplicate_key: false)
    visible['trusted_root'] = '/trusted'
    visible['candidate_root'] = '/candidate'
    visible['candidate_gem'] = File.join('/candidate', candidate_relative)
    visible['host_net_namespace_inode'] = host_net_namespace_inode
    visible['argv'] = ['-I/trusted/lib', "/trusted/#{suite_relative}", '--verbose']
    visible['environment']['RUBYVOW_T40_CANDIDATE_ROOT'] = '/candidate'
    visible['environment']['RUBYVOW_T40_CANDIDATE_GEM'] = visible.fetch('candidate_gem')
    approval = visible.fetch('public_build_approval')
    approval['RUBYVOW_T40_BUILD_APPROVAL_FILE'] = '/t40/public/approval.json'
    approval['RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE'] = '/t40/public/public-key.pem'
    visible['environment']['RUBYVOW_T40_BUILD_APPROVAL_FILE'] = '/t40/public/approval.json'
    visible['environment']['RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE'] = '/t40/public/public-key.pem'
    visible
  end

  def bubblewrap_command(request, runtime, request_file, wrapper_file, suite_relative,
                         candidate_gem_snapshot:, approval_snapshot:, key_snapshot:, empty_git_file:, empty_git_dir:)
    bwrap = runtime.fetch('bwrap').fetch('path')
    candidate_root = request.fetch('candidate_root')
    trusted_root = request.fetch('trusted_root')
    args = [bwrap, '--die-with-parent', '--new-session', '--clearenv', '--unshare-user', '--uid', '65534', '--gid', '65534',
      '--unshare-net', '--unshare-pid', '--unshare-ipc', '--unshare-uts', '--cap-drop', 'ALL']
    args += ['--dir', '/usr', '--ro-bind', '/usr', '/usr']
    %w[/bin /lib /lib64].each do |path|
      next unless File.exist?(path)
      source = File.realpath(path)
      args += ['--dir', path, '--ro-bind', source, path]
    end
    args += ['--dir', '/etc']
    %w[/etc/ld.so.cache /etc/localtime /etc/passwd /etc/group /etc/nsswitch.conf].each do |path|
      next unless File.file?(path)
      args += ['--ro-bind', File.realpath(path), path]
    end
    if File.directory?('/etc/ssl/certs')
      args += ['--dir', '/etc/ssl', '--ro-bind', File.realpath('/etc/ssl/certs'), '/etc/ssl/certs']
    end
    args += ['--proc', '/proc', '--dev', '/dev', '--size', '1073741824', '--tmpfs', '/tmp',
      '--dir', '/home', '--size', '134217728', '--tmpfs', '/home/t40', '--chmod', '0777', '/home/t40',
      '--dir', '/t40', '--dir', '/t40/public', '--dir', '/trusted', '--dir', '/candidate', '--chmod', '0555', '/t40',
      '--ro-bind', trusted_root, '/trusted',
      '--ro-bind', candidate_root, '/candidate']
    [[trusted_root, '/trusted'], [candidate_root, '/candidate']].each do |root, target|
      git_path = File.join(root, '.git')
      raise ArgumentError, 'checkout metadata cannot be a symlink' if File.symlink?(git_path)
      if File.directory?(git_path)
        args += ['--ro-bind', empty_git_dir, File.join(target, '.git')]
      elsif File.file?(git_path)
        args += ['--ro-bind', empty_git_file, File.join(target, '.git')]
      elsif File.exist?(git_path)
        raise ArgumentError, 'checkout metadata path has an unsupported type'
      end
      %w[work artifacts].each do |relative|
        host_path = File.join(root, relative)
        next unless File.exist?(host_path) || File.symlink?(host_path)
        raise ArgumentError, 'ignored output directory cannot be a symlink' if File.symlink?(host_path)
        if File.directory?(host_path)
          args += ['--size', '268435456', '--tmpfs', File.join(target, relative)]
        elsif File.file?(host_path)
          args += ['--ro-bind', empty_git_file, File.join(target, relative)]
        else
          raise ArgumentError, 'ignored output path has an unsupported type'
        end
      end
    end
    args += ['--ro-bind', candidate_gem_snapshot,
      "/candidate/#{request.fetch('candidate_gem').delete_prefix(candidate_root + File::SEPARATOR).tr('\\', '/')}",
      '--ro-bind', approval_snapshot, '/t40/public/approval.json',
      '--ro-bind', key_snapshot, '/t40/public/public-key.pem', '--ro-bind', request_file, '/t40/request.json',
      '--ro-bind', wrapper_file, '/t40/sandbox-entry.rb']
    # Existing roots are mounted under stable aliases. No host home, temp,
    # credential, service, or runner output directory is mounted into the VM.
    args += ['--chdir', '/tmp', '--setenv', 'HOME', '/home/t40', '--setenv', 'TMPDIR', '/tmp',
      '--setenv', 'PATH', '/usr/bin:/bin', '--setenv', 'RUBYOPT', '',
      '--', request.fetch('program'), '/t40/sandbox-entry.rb']
    args
  end

  def sandbox_entry_source
    <<~'RUBY'
      require 'json'
      require 'open3'
      require 'fileutils'
      require 'uri'
      def bounded_child(env, program, argv, timeout_seconds)
        stdout = stderr = nil
        status = nil
        Open3.popen3(env, program, *argv, chdir: '/tmp', pgroup: true, unsetenv_others: true) do |stdin, out, err, wait_thread|
          stdin.close
          out_reader = Thread.new { out.read(8 * 1024 * 1024 + 1) }
          err_reader = Thread.new { err.read(8 * 1024 * 1024 + 1) }
          deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout_seconds
          until wait_thread.join(0.1)
            too_large = (out_reader.value.bytesize > 8 * 1024 * 1024 rescue false) ||
              (err_reader.value.bytesize > 8 * 1024 * 1024 rescue false)
            break if too_large || Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
          end
          timed_out = wait_thread.alive?
          if timed_out
            begin
              Process.kill('TERM', -wait_thread.pid)
            rescue Errno::ESRCH
              nil
            end
            wait_thread.join(2)
            begin
              Process.kill('KILL', -wait_thread.pid)
            rescue Errno::ESRCH
              nil
            end
          end
          status = wait_thread.value
          stdout = out_reader.value
          stderr = err_reader.value
          raise 'T40 suite output limit or timeout exceeded' if timed_out || stdout.bytesize > 8 * 1024 * 1024 || stderr.bytesize > 8 * 1024 * 1024
        end
        [stdout, stderr, status]
      end
      def readonly_mount?(target)
        File.foreach('/proc/self/mountinfo').any? do |line|
          left = line.split(' - ', 2).first.to_s.split(' ')
          left.length >= 6 && left[4] == target && left[5].split(',').include?('ro')
        end
      end
      request = JSON.parse(File.binread('/t40/request.json'), allow_duplicate_key: false)
      env = request.fetch('environment').dup
      env['RUBYVOW_T40_CANDIDATE_ROOT'] = '/candidate'
      relative_gem = request.fetch('candidate_gem').delete_prefix(request.fetch('candidate_root') + File::SEPARATOR).tr('\\', '/')
      env['RUBYVOW_T40_CANDIDATE_GEM'] = File.join('/candidate', relative_gem)
      env['RUBYVOW_T40_EVIDENCE_FILE'] = File.join('/tmp', request.fetch('evidence_path'))
      env['RUBYVOW_T40_BUILD_APPROVAL_FILE'] = '/t40/public/approval.json'
      env['RUBYVOW_T40_BUILD_PUBLIC_KEY_FILE'] = '/t40/public/public-key.pem'
      pg_enabled = request.dig('constraints', 'postgresql', 'enabled')
      pg_started = false
      pg_stopped = true
      pg_isolated = true
      if pg_enabled
        data = '/tmp/t40-postgresql/data'
        socket = '/tmp/t40-postgresql/socket'
        FileUtils.mkdir_p([data, socket])
        File.chmod(0o700, data)
        File.chmod(0o700, socket)
        pg = request.fetch('sandbox_runtime').fetch('postgresql')
        initdb = pg.fetch('initdb').fetch('path')
        pg_ctl = pg.fetch('pg_ctl').fetch('path')
        postgresql = pg.fetch('postgres').fetch('path')
        abort 'PostgreSQL runtime mismatch' unless [initdb, pg_ctl, postgresql].all? { |path| File.file?(path) && File.executable?(path) }
        out, err, status = Open3.capture3(initdb, '-D', data, '-U', 'rubyvow', '--auth-local=trust',
          '--auth-host=reject', '--no-sync', '--locale=C', '--encoding=UTF8')
        abort 'PostgreSQL initdb failed' unless status.success?
        start_out, start_err, start_status = Open3.capture3(pg_ctl, '-D', data, '-l', '/tmp/t40-postgresql/server.log',
          '-o', "-c listen_addresses='' -k #{socket} -p 55432", '-w', 'start')
        abort 'PostgreSQL start failed' unless start_status.success?
        pg_started = true
        pg_stopped = false
        env['RUBYVOW_PG_URL'] = "postgresql://rubyvow@/postgres?host=#{URI.encode_www_form_component(socket)}&port=55432"
      end
      argv = request.fetch('argv').dup
      argv[0] = "-I/trusted/lib"
      argv[1] = '/trusted/' + argv[1].delete_prefix(request.fetch('trusted_root') + File::SEPARATOR).tr('\\', '/')
      program = request.fetch('program')
      stdout = +''
      stderr = +''
      code = nil
      begin
        stdout, stderr, status = bounded_child(env, program, argv, 900)
        code = status&.exitstatus || 1
      ensure
        if pg_enabled && pg_started
          _out, _err, stop_status = Open3.capture3(pg.fetch('pg_ctl').fetch('path'), '-D', data, '-m', 'fast', '-w', 'stop')
          pg_stopped = stop_status.success?
        end
      end
      evidence_path = env.fetch('RUBYVOW_T40_EVIDENCE_FILE')
      evidence_json = if File.file?(evidence_path) && File.size(evidence_path) <= 16 * 1024 * 1024
        File.binread(evidence_path)
      end
      network_isolated = File.stat('/proc/self/ns/net').ino != request.fetch('host_net_namespace_inode') &&
        File.readlines('/proc/net/route').length == 1 && File.readlines('/proc/net/ipv6_route').empty?
      readonly_inputs = ['/trusted', '/candidate', request.fetch('candidate_gem'),
        '/t40/public/approval.json', '/t40/public/public-key.pem'].all? { |path| readonly_mount?(path) }
      no_secret_env = ENV.keys.none? { |name| name.match?(/SECRET|TOKEN|PASSWORD|CREDENTIAL|PRIVATE_KEY/i) } &&
        ENV.fetch('HOME') == '/home/t40'
      result = { 'exit_code' => code, 'stdout' => stdout, 'stderr' => stderr, 'evidence_json' => evidence_json,
        'unprivileged_identity' => Process.uid == 65_534 && Process.euid == 65_534,
        'network_disabled' => network_isolated, 'secrets_unavailable' => no_secret_env, 'inputs_read_only' => readonly_inputs,
        'postgresql_started' => pg_started, 'postgresql_isolated' => pg_isolated, 'postgresql_stopped' => pg_stopped }
      puts JSON.generate(result)
    RUBY
  end

  def bounded_process(environment, argv, timeout_seconds:)
    stdout = stderr = nil
    status = nil
    Open3.popen3(environment, *argv, pgroup: true, unsetenv_others: true) do |stdin, out, err, wait_thread|
      stdin.close
      out_thread = Thread.new { out.read(MAX_CAPTURE_BYTES + 1) }
      err_thread = Thread.new { err.read(MAX_CAPTURE_BYTES + 1) }
      unless wait_thread.join(timeout_seconds)
        begin
          Process.kill('TERM', -wait_thread.pid)
        rescue Errno::ESRCH
          nil
        end
        wait_thread.join(2)
        begin
          Process.kill('KILL', -wait_thread.pid)
        rescue Errno::ESRCH
          nil
        end
      end
      status = wait_thread.value
      stdout = out_thread.value
      stderr = err_thread.value
    end
    raise ArgumentError, 'sandbox capture exceeds output limit' if stdout.bytesize > MAX_CAPTURE_BYTES || stderr.bytesize > MAX_CAPTURE_BYTES
    [stdout, stderr, status]
  end

  def under_system_runtime?(path)
    value = File.expand_path(path.to_s)
    value.start_with?('/usr/') || value.start_with?('/bin/') || value == '/usr' || value == '/bin'
  end

  def symlink_component?(path)
    absolute = File.expand_path(path)
    current = File::SEPARATOR
    absolute.split(File::SEPARATOR).reject(&:empty?).any? do |part|
      current = File.join(current, part)
      File.symlink?(current)
    end
  end

  def safe_relative_path!(path)
    raise ArgumentError, 'evidence path must be safe and relative' unless path.is_a?(String) && !Pathname(path).absolute? &&
      path.split('/').none? { |part| part.empty? || part == '.' || part == '..' }
    path
  end

  def digest_file(path)
    Digest::SHA256.file(path).hexdigest
  end
end

exit RubyVowT40LinuxSandboxRunner.run(ARGV) if $PROGRAM_NAME == __FILE__
