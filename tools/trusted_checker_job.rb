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

module RubyVowTrustedCheckerJob
  module_function

  MAX_FILES = 10_000
  MAX_TOTAL_BYTES = 512 * 1024 * 1024
  MAX_JSON_BYTES = 16 * 1024 * 1024
  SUITES = {
    't48' => 'test/conformance/T48_test.rb',
    't54' => 'test/conformance/T54_test.rb',
    't54-corpus' => 'test/soundness/mutation_corpus_test.rb'
  }.freeze

  def run(argv)
    options = { suites: %w[t48 t54] }
    OptionParser.new do |parser|
      parser.banner = 'Usage: ruby trusted_checker_job.rb --candidate-root PATH [--suite t48,t54,t54-corpus] [--evidence REL --manifest REL | --replay-source REL]'
      parser.on('--candidate-root PATH', 'Candidate checkout, opened as data only') { |value| options[:candidate_root] = value }
      parser.on('--suite LIST', 'Trusted test suites: t48,t54,t54-corpus') { |value| options[:suites] = value.split(',') }
      parser.on('--evidence REL', 'Optional candidate-relative schema-3 report JSON') { |value| options[:evidence] = value }
      parser.on('--manifest REL', 'Optional candidate-relative build manifest JSON') { |value| options[:manifest] = value }
      parser.on('--replay-source REL', 'Regenerate and replay one candidate .rbv source as data only') { |value| options[:replay_source] = value }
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
    inventory = inventory_candidate(candidate_root)

    $LOAD_PATH.unshift(File.join(trusted_root, 'lib'))
    require 'rubyvow/dependency_closure'
    candidate_gate = options[:evidence] ? check_candidate_evidence(options, candidate_root) : nil
    candidate_replay = options[:replay_source] && RubyVowTrustedCandidateReplay.replay(
      candidate_root: candidate_root, source_relative_path: options[:replay_source],
      trusted_commit: checkout_revision(trusted_root), candidate_commit: checkout_revision(candidate_root),
      candidate_inventory_digest: Digest::SHA256.hexdigest(JSON.generate(inventory)),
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
    output = {
      schema: 1, status: status,
      checker_checkout: checkout_revision(trusted_root), candidate_checkout: checkout_revision(candidate_root),
      candidate_proof_replay: candidate_replay&.fetch('candidate_proof_replay', false) || false, release_promotion: false,
      candidate_data: { regular_files: inventory.length,
        bytes: inventory.sum { |item| item.fetch('bytes') }, manifest_sha256: Digest::SHA256.hexdigest(JSON.generate(inventory)) },
      candidate_report: candidate_gate, candidate_replay_receipt: candidate_replay, tests: tests
    }
    output[:mutation_corpus] = mutation_summary if mutation_summary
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
    stdout, stderr, status = Open3.capture3(child_env, RbConfig.ruby, '-Ilib', test_path,
      chdir: trusted_root, unsetenv_others: true)
    summary = stdout.match(/(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/)
    runs = summary && Integer(summary[1])
    failures = summary && Integer(summary[3])
    errors = summary && Integer(summary[4])
    skips = summary && Integer(summary[5])
    valid = status.success? && runs && runs.positive? && failures.zero? && errors.zero? && skips.zero?
    { suite: relative, exit_code: valid ? 0 : (status.exitstatus.zero? ? 1 : status.exitstatus),
      process_exit_code: status.exitstatus, runs: runs, assertions: summary && Integer(summary[2]),
      failures: failures, errors: errors, skips: skips, stdout: stdout, stderr: stderr }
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
      summary.dig('general_soundness', 'status') == 'KERNEL_REPLAYED' &&
      summary['protected_replay_complete'] == false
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
