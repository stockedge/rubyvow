# frozen_string_literal: true

require 'digest'
require 'find'
require 'json'
require 'open3'
require 'pathname'
require 'rbconfig'
require 'optparse'
require 'tmpdir'
require 'fileutils'
require_relative 'trusted_candidate_replay'
require_relative '../lib/rubyvow/soundness/protected_receipt'

module RubyVowTrustedCheckerJob
  module_function

  MAX_FILES = 10_000
  MAX_TOTAL_BYTES = 512 * 1024 * 1024
  MAX_JSON_BYTES = 16 * 1024 * 1024
  SUITES = {
    't48' => 'test/conformance/T48_test.rb',
    't54' => 'test/conformance/T54_test.rb',
    't54-corpus' => 'test/soundness/mutation_corpus_test.rb',
    't54-receipt' => 'test/soundness/protected_receipt_test.rb'
  }.freeze

  def run(argv)
    options = { suites: %w[t48 t54] }
    OptionParser.new do |parser|
      parser.banner = 'Usage: ruby trusted_checker_job.rb --candidate-root PATH [--suite t48,t54,t54-corpus,t54-receipt] [--evidence REL --manifest REL | --replay-source REL]'
      parser.on('--candidate-root PATH', 'Candidate checkout, opened as data only') { |value| options[:candidate_root] = value }
      parser.on('--suite LIST', 'Trusted test suites: t48,t54,t54-corpus,t54-receipt') { |value| options[:suites] = value.split(',') }
      parser.on('--evidence REL', 'Optional candidate-relative schema-3 report JSON') { |value| options[:evidence] = value }
      parser.on('--manifest REL', 'Optional candidate-relative build manifest JSON') { |value| options[:manifest] = value }
      parser.on('--replay-source REL', 'Replay every target-bearing candidate .rbv source; REL must be one of them') { |value| options[:replay_source] = value }
    end.parse!(argv)

    raise ArgumentError, 'unexpected positional arguments' unless argv.empty?
    raise ArgumentError, '--candidate-root is required' unless options[:candidate_root]
    raise ArgumentError, 'at least one trusted suite is required' if options[:suites].empty?
    raise ArgumentError, 'suite list contains unknown or duplicate names' unless
      options[:suites].uniq == options[:suites] && options[:suites].all? { |name| SUITES.key?(name) }
    raise ArgumentError, 'candidate evidence and manifest must be supplied together' unless
      !!options[:evidence] == !!options[:manifest]
    raise ArgumentError, 'candidate replay source cannot be combined with report/manifest gate inputs' if
      options[:replay_source] && (options[:evidence] || options[:manifest])

    trusted_root = File.realpath(File.expand_path('..', __dir__))
    candidate_root = validate_candidate_root(options[:candidate_root], trusted_root)
    verify_checkout_revisions(trusted_root, candidate_root)
    ensure_clean_trusted_checkout(trusted_root)
    trusted_inventory = trusted_source_inventory(trusted_root)
    toolchain = protected_toolchain_manifest
    inventory = inventory_candidate(candidate_root)

    $LOAD_PATH.unshift(File.join(trusted_root, 'lib'))
    require 'rubyvow/dependency_closure'
    candidate_gate = options[:evidence] ? check_candidate_evidence(options, candidate_root) : nil
    candidate_replay = options[:replay_source] && RubyVowTrustedCandidateReplay.replay(
      candidate_root: candidate_root, trusted_root: trusted_root, source_relative_path: options[:replay_source],
      trusted_commit: checkout_revision(trusted_root), candidate_commit: checkout_revision(candidate_root),
      trusted_inventory: trusted_inventory.fetch('files'), trusted_inventory_digest: trusted_inventory.fetch('sha256'),
      candidate_inventory: inventory, candidate_inventory_digest: canonical_inventory_digest(inventory),
      expected_source_digest: inventory.find { |item| item.fetch('path') == options[:replay_source].tr('\\', '/') }&.fetch('sha256'))
    mutation_summary = nil
    tests = options[:suites].map do |suite|
      if suite == 't54-corpus'
        Dir.mktmpdir('rubyvow-trusted-t54-corpus-') do |directory|
          receipt_path = File.join(directory, 'mutation-evidence.jsonl')
          result = run_trusted_test(trusted_root, SUITES.fetch(suite),
            extra_env: { 'RUBYVOW_RUBY' => RbConfig.ruby, 'RUBYVOW_T54_EVIDENCE_FILE' => receipt_path })
          records = read_mutation_evidence(receipt_path)
          require 'rubyvow/soundness/mutation_corpus'
          mutation_summary = RubyVow::Soundness::MutationCorpus.summarize(records, replay_general_soundness: true)
          mutation_summary['evidence_sha256'] = File.file?(receipt_path) ? Digest::SHA256.file(receipt_path).hexdigest : nil
          result
        end
      else
        run_trusted_test(trusted_root, SUITES.fetch(suite))
      end
    end
    status, exit_code = job_outcome(tests: tests, candidate_gate: candidate_gate,
      candidate_replay: candidate_replay, mutation_summary: mutation_summary)
    if !ensure_clean_trusted_checkout(trusted_root) ||
        checkout_revision(trusted_root) != ENV.fetch('RUBYVOW_TRUSTED_COMMIT') ||
        checkout_revision(candidate_root) != ENV.fetch('RUBYVOW_CANDIDATE_COMMIT') ||
        trusted_source_inventory(trusted_root).fetch('sha256') != trusted_inventory.fetch('sha256') ||
        canonical_inventory_digest(inventory_candidate(candidate_root)) != canonical_inventory_digest(inventory) ||
        protected_toolchain_manifest != toolchain
      status = 'ERROR'
      exit_code = 1
    end
    t54_receipt_payload = if status == 'CANDIDATE_REPLAYED' && candidate_replay &&
                              tests.map { |item| item[:suite] }.sort == SUITES.values.sort && valid_mutation_summary?(mutation_summary)
                            protected_receipt_payload(trusted_commit: checkout_revision(trusted_root),
                              source_inventory: trusted_inventory, candidate_commit: checkout_revision(candidate_root),
                              candidate_inventory: inventory, candidate_replay: candidate_replay, toolchain: toolchain,
                              tests: tests, mutation_summary: mutation_summary)
                          end
    output = {
      schema: 1, status: status,
      checker_checkout: checkout_revision(trusted_root), candidate_checkout: checkout_revision(candidate_root),
      candidate_proof_replay: candidate_replay&.fetch('candidate_proof_replay', false) || false, release_promotion: false,
      candidate_data: { regular_files: inventory.length,
        bytes: inventory.sum { |item| item.fetch('bytes') }, manifest_sha256: canonical_inventory_digest(inventory) },
      candidate_report: candidate_gate, candidate_replay_receipt: candidate_replay, tests: tests
    }
    output[:mutation_corpus] = mutation_summary if mutation_summary
    output[:t54_protected_receipt_payload] = t54_receipt_payload if t54_receipt_payload
    puts JSON.pretty_generate(output)
    exit_code
  end

  def validate_candidate_root(path, trusted_root)
    workspace = File.realpath(ENV.fetch('GITHUB_WORKSPACE'))
    expected = File.join(workspace, 'candidate')
    raise ArgumentError, 'candidate checkout path must not be a symlink' if File.symlink?(path)
    candidate = File.realpath(path)
    raise ArgumentError, 'candidate checkout path must be exactly GITHUB_WORKSPACE/candidate' unless candidate == expected
    raise ArgumentError, 'candidate checkout cannot be the trusted checkout' if candidate == trusted_root
    raise ArgumentError, 'candidate checkout must be a real directory' unless File.directory?(candidate) && !File.symlink?(candidate)
    candidate
  end

  def checkout_revision(root)
    out, err, status = Open3.capture3('git', '-C', root, 'rev-parse', '--verify', 'HEAD^{commit}')
    raise ArgumentError, "cannot identify checkout revision: #{err.strip}" unless status.success?
    out.strip
  end

  def verify_checkout_revisions(trusted_root, candidate_root)
    expected_trusted = ENV.fetch('RUBYVOW_TRUSTED_COMMIT')
    expected_candidate = ENV.fetch('RUBYVOW_CANDIDATE_COMMIT')
    raise ArgumentError, 'trusted checkout does not match protected base commit' unless checkout_revision(trusted_root) == expected_trusted
    raise ArgumentError, 'candidate checkout does not match requested head commit' unless checkout_revision(candidate_root) == expected_candidate
  end

  def ensure_clean_trusted_checkout(root)
    out, err, status = Open3.capture3('git', '-C', root, 'status', '--porcelain=v1', '--untracked-files=all')
    raise ArgumentError, "cannot verify trusted checkout cleanliness: #{err.strip}" unless status.success?
    raise ArgumentError, 'trusted checker checkout must match its recorded commit exactly' unless out.empty?
    true
  end

  def trusted_source_inventory(root)
    out, err, status = Open3.capture3('git', '-C', root, 'ls-files', '-z')
    raise ArgumentError, "cannot enumerate trusted checker source: #{err.strip}" unless status.success?
    files = out.split("\0").reject(&:empty?).sort.map do |relative|
      path = File.join(root, relative)
      stat = File.lstat(path)
      raise ArgumentError, "trusted source is not a regular file: #{relative}" unless stat.file? && !stat.symlink?
      { 'path' => relative.tr('\\', '/'), 'bytes' => stat.size, 'sha256' => Digest::SHA256.file(path).hexdigest }
    end
    { 'files' => files, 'file_count' => files.length, 'bytes' => files.sum { |item| item.fetch('bytes') },
      'sha256' => canonical_inventory_digest(files) }
  end

  def canonical_inventory_digest(files)
    Digest::SHA256.hexdigest(RubyVow::Soundness::ProtectedReceipt.canonical_json(files))
  end

  def protected_toolchain_manifest
    ruby_path = File.realpath(RbConfig.ruby)
    lean_path = resolve_executable(ENV.fetch('RUBYVOW_LEAN', 'lean'))
    z3_path = resolve_executable(ENV.fetch('RUBYVOW_Z3', 'z3'))
    require 'rubygems'
    prism_spec = Gem::Specification.find_by_name('prism')
    prism_files = []
    Find.find(prism_spec.full_gem_path) do |path|
      next if path == prism_spec.full_gem_path
      stat = File.lstat(path)
      raise ArgumentError, 'Prism installation contains a symlink' if stat.symlink?
      next unless stat.file?
      relative = path.delete_prefix(prism_spec.full_gem_path + File::SEPARATOR).tr('\\', '/')
      prism_files << { 'path' => relative, 'bytes' => stat.size, 'sha256' => Digest::SHA256.file(path).hexdigest }
    end
    prism_files.sort_by! { |item| item.fetch('path') }
    {
      'ruby' => { 'version' => RUBY_DESCRIPTION, 'sha256' => Digest::SHA256.file(ruby_path).hexdigest },
      'lean' => { 'version' => executable_version(lean_path, '--version'), 'sha256' => Digest::SHA256.file(lean_path).hexdigest },
      'z3' => { 'version' => executable_version(z3_path, '-version'), 'sha256' => Digest::SHA256.file(z3_path).hexdigest },
      'prism' => { 'version' => prism_spec.version.to_s,
        'sha256' => canonical_inventory_digest(prism_files) }
    }
  end

  def resolve_executable(value)
    expanded = File.expand_path(value)
    return File.realpath(expanded) if File.file?(expanded)
    extensions = Gem.win_platform? ? ENV.fetch('PATHEXT', '.EXE;.BAT;.CMD').split(';') : ['']
    ENV.fetch('PATH', '').split(File::PATH_SEPARATOR).each do |directory|
      extensions.each do |extension|
        candidate = File.join(directory, value + extension)
        return File.realpath(candidate) if File.file?(candidate)
      end
    end
    raise ArgumentError, "required trusted tool is unavailable: #{value}"
  end

  def executable_version(path, flag)
    output, error, status = Open3.capture3(path, flag)
    raise ArgumentError, "cannot identify trusted tool #{File.basename(path)}: #{error.strip}" unless status.success?
    line = output.lines.first.to_s.strip
    raise ArgumentError, "trusted tool returned no version: #{File.basename(path)}" if line.empty?
    line
  end

  def protected_receipt_payload(trusted_commit:, source_inventory:, candidate_commit:, candidate_inventory:,
      candidate_replay:, toolchain:, tests:, mutation_summary:)
    candidate_inventory_digest = canonical_inventory_digest(candidate_inventory)
    {
      'schema' => RubyVow::Soundness::ProtectedReceipt::SCHEMA,
      'kind' => RubyVow::Soundness::ProtectedReceipt::KIND,
      'status' => 'T54_CHECKS_PASSED',
      'binding' => { 'trusted_commit' => trusted_commit,
        'source_inventory_sha256' => source_inventory.fetch('sha256'),
        'source_file_count' => source_inventory.fetch('file_count'), 'source_bytes' => source_inventory.fetch('bytes'),
        'source_files' => source_inventory.fetch('files'), 'candidate_commit' => candidate_commit,
        'candidate_inventory_sha256' => candidate_inventory_digest, 'candidate_file_count' => candidate_inventory.length,
        'candidate_bytes' => candidate_inventory.sum { |item| item.fetch('bytes') }, 'candidate_files' => candidate_inventory },
      'candidate_replay' => candidate_replay,
      'toolchain' => toolchain,
      'suites' => tests.map do |test|
        { 'suite' => test.fetch(:suite), 'exit_code' => test.fetch(:exit_code),
          'process_exit_code' => test.fetch(:process_exit_code), 'runs' => test.fetch(:runs),
          'assertions' => test.fetch(:assertions), 'failures' => test.fetch(:failures),
          'errors' => test.fetch(:errors), 'skips' => test.fetch(:skips), 'test_names' => test.fetch(:test_names) }
      end,
      'mutation_summary' => mutation_summary
    }
  end

  def inventory_candidate(root)
    records = []
    total = 0
    Find.find(root) do |path|
      relative = path.delete_prefix(root + File::SEPARATOR).tr('\\', '/')
      if relative == '.git' || relative.start_with?('.git/')
        Find.prune
        next
      end
      next if relative.empty?
      stat = File.lstat(path)
      raise ArgumentError, "candidate contains a symlink: #{relative}" if stat.symlink?
      next if stat.directory?
      raise ArgumentError, "candidate contains a non-regular file: #{relative}" unless stat.file?
      total += stat.size
      raise ArgumentError, "candidate data exceeds #{MAX_TOTAL_BYTES} bytes" if total > MAX_TOTAL_BYTES
      raise ArgumentError, "candidate data exceeds #{MAX_FILES} files" if records.length >= MAX_FILES
      records << { 'path' => relative, 'bytes' => stat.size, 'sha256' => Digest::SHA256.file(path).hexdigest }
    end
    records.sort_by { |item| item.fetch('path') }
  end

  def check_candidate_evidence(options, candidate_root)
    require_relative '../lib/rubyvow/core'
    report = read_candidate_json(candidate_root, options.fetch(:evidence))
    manifest = read_candidate_json(candidate_root, options.fetch(:manifest))
    raise ArgumentError, 'candidate Lean source is not accepted by the protected checker job' if contains_lean_source?(report)
    result = RubyVow::DependencyClosure.check(report: report, manifest: manifest,
      trusted_checker_digest: nil, trusted_checker_approval_file: nil,
      trusted_checker_approval_sha256: nil, trusted_checker_approval_public_key_file: nil,
      trusted_checker_approval_public_key_sha256: nil)
    raise 'candidate report crossed protected approval boundary' if result[:status] == 'VALID' || result[:valid] == true
    { status: result[:status], promotion_eligible: false, errors: result[:errors] }
  end

  def contains_lean_source?(value)
    case value
    when Hash
      value.any? do |key, item|
        key.to_s.match?(/\A(?:lean_source|lean_text|lean_program|lean_artifact)\z/i) || contains_lean_source?(item)
      end
    when Array then value.any? { |item| contains_lean_source?(item) }
    else false
    end
  end

  def job_outcome(tests:, candidate_gate:, candidate_replay: nil, mutation_summary: nil)
    failed_tests = tests.any? { |result| !result.fetch(:exit_code).zero? }
    return ['ERROR', 1] if failed_tests
    if tests.any? { |result| result[:suite] == SUITES.fetch('t54-corpus') }
      return ['ERROR', 1] unless valid_mutation_summary?(mutation_summary)
    end
    if candidate_replay
      return ['CANDIDATE_REPLAYED', 0] if candidate_replay.fetch('status') == 'CANDIDATE_REPLAYED' &&
        candidate_replay.fetch('promotion_eligible') == false
      return ['CONDITIONAL', 3] if candidate_replay.fetch('status') == 'CONDITIONAL' &&
        candidate_replay.fetch('promotion_eligible') == false
      return ['REJECTED', 4] if candidate_replay.fetch('status') == 'REJECTED'
      return ['UNKNOWN', 3]
    end
    return ['TESTED', 0] unless candidate_gate

    case candidate_gate.fetch(:status)
    when 'UNKNOWN' then ['UNKNOWN', 3]
    when 'REJECTED' then ['REJECTED', 4]
    else ['ERROR', 1]
    end
  end

  def read_candidate_json(root, relative)
    path = Pathname(relative)
    raise ArgumentError, 'candidate JSON path must be relative' if path.absolute? || path.each_filename.any? { |part| part == '..' }
    file = File.realpath(File.join(root, relative))
    raise ArgumentError, 'candidate JSON path escapes checkout' unless file.start_with?(root + File::SEPARATOR)
    stat = File.lstat(file)
    raise ArgumentError, 'candidate JSON must be a regular file' unless stat.file? && !stat.symlink?
    raise ArgumentError, 'candidate JSON exceeds size limit' if stat.size > MAX_JSON_BYTES
    JSON.parse(File.read(file), allow_duplicate_key: false)
  end

  def run_trusted_test(trusted_root, relative, extra_env: {})
    test_path = File.join(trusted_root, relative)
    raise ArgumentError, "trusted test is missing: #{relative}" unless File.file?(test_path)
    child_env = {
      'PATH' => ENV.fetch('PATH'), 'HOME' => ENV.fetch('HOME', ''),
      'TMPDIR' => ENV.fetch('RUNNER_TEMP', ENV.fetch('TMPDIR', Dir.tmpdir)),
      'RUBYVOW_LEAN' => ENV.fetch('RUBYVOW_LEAN', 'lean'),
      'RUBYVOW_Z3' => ENV.fetch('RUBYVOW_Z3', 'z3'), 'RUBYVOW_RUBY' => RbConfig.ruby
    }.merge(extra_env.transform_keys(&:to_s))
    stdout, stderr, status = Open3.capture3(child_env, RbConfig.ruby, '-Ilib', test_path, '--verbose',
      chdir: trusted_root, unsetenv_others: true)
    summary = stdout.match(/(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/)
    runs = summary && Integer(summary[1])
    failures = summary && Integer(summary[3])
    errors = summary && Integer(summary[4])
    skips = summary && Integer(summary[5])
    test_names = stdout.lines.filter_map { |line| line[/\b(test_[A-Za-z0-9_]+)\s*=/, 1] }
    valid = status.success? && runs && runs.positive? && failures.zero? && errors.zero? && skips.zero?
    valid &&= test_names.length == runs && test_names.uniq.length == test_names.length
    { suite: relative, exit_code: valid ? 0 : (status.exitstatus.zero? ? 1 : status.exitstatus),
      process_exit_code: status.exitstatus, runs: runs, assertions: summary && Integer(summary[2]),
      failures: failures, errors: errors, skips: skips, test_names: test_names, stdout: stdout, stderr: stderr }
  end

  def read_mutation_evidence(path)
    return [] unless File.file?(path)
    File.readlines(path, chomp: true).reject(&:empty?).map do |line|
      value = JSON.parse(line, allow_duplicate_key: false)
      raise ArgumentError, 'mutation evidence line must be an object' unless value.is_a?(Hash)
      value
    end
  rescue JSON::ParserError => error
    raise ArgumentError, "malformed trusted mutation evidence: #{error.message}"
  end

  def valid_mutation_summary?(summary)
    return false unless summary.is_a?(Hash)
    require 'rubyvow/soundness/mutation_corpus'
    ids = RubyVow::Soundness::MutationCorpus::IDS
    summary['status'] == 'FINITE_CONTROLS_TESTED' && summary['all_mutations_fired'] == true &&
      summary['mutation_ids'] == ids && summary['required_count'] == ids.length &&
      summary['observed_count'] == ids.length && summary['missing_ids'] == [] &&
      summary['unexpected_ids'] == [] && summary['duplicate_ids'] == false &&
      summary['reason_mismatches'] == [] && summary['case_checks'].is_a?(Array) &&
      summary['case_checks'].length == ids.length && summary['general_soundness_theorem_replayed'] == true &&
      summary['surviving_mutant_ids'] == [] && summary['surviving_mutant_count'] == 0 &&
      summary.dig('detected_by_category', 'program_mutations', 'required_count') == 2 &&
      summary.dig('detected_by_category', 'program_mutations', 'detected_count') == 2 &&
      summary.dig('detected_by_category', 'verifier_faults', 'required_count') == 10 &&
      summary.dig('detected_by_category', 'verifier_faults', 'detected_count') == 10 &&
      summary.dig('mutation_groups', 'target_code', 'required_count') == 2 &&
      summary.dig('mutation_groups', 'target_code', 'observed_count') == 2 &&
      summary.dig('mutation_groups', 'target_code', 'complete') == true &&
      summary.dig('mutation_groups', 'checker', 'required_count') == 10 &&
      summary.dig('mutation_groups', 'checker', 'observed_count') == 10 &&
      summary.dig('mutation_groups', 'checker', 'complete') == true &&
      summary.dig('general_soundness', 'status') == 'KERNEL_REPLAYED' &&
      summary['protected_replay_complete'] == false && (begin
        recomputed = RubyVow::Soundness::MutationCorpus.summarize(summary.fetch('cases'))
        summary['case_checks'] == recomputed['case_checks'] &&
          summary['reason_mismatches'] == recomputed['reason_mismatches'] &&
          summary['detected_by_category'] == recomputed['detected_by_category'] &&
          summary['surviving_mutant_ids'] == recomputed['surviving_mutant_ids'] &&
          summary['surviving_mutant_count'] == recomputed['surviving_mutant_count'] &&
          summary['mutation_groups'] == recomputed['mutation_groups'] &&
          recomputed['status'] == 'FINITE_CONTROLS_TESTED'
      end)
  rescue StandardError
    false
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    exit RubyVowTrustedCheckerJob.run(ARGV)
  rescue StandardError => error
    warn JSON.generate(schema: 1, status: 'ERROR', error: "#{error.class}: #{error.message}")
    exit 1
  end
end
