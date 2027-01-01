# frozen_string_literal: true

require 'minitest/autorun'
require 'fileutils'
require 'tmpdir'
require 'json'
require_relative '../../tools/trusted_checker_job'
require_relative '../../lib/rubyvow/soundness/mutation_corpus'

class TrustedCheckerJobTest < Minitest::Test
  def test_candidate_inventory_hashes_data_without_executing_it
    Dir.mktmpdir('rubyvow-trusted-job-') do |workspace|
      candidate = File.join(workspace, 'candidate')
      Dir.mkdir(candidate)
      marker = File.join(workspace, 'executed')
      payload = "File.write(#{marker.inspect}, 'ran')\n"
      File.write(File.join(candidate, 'candidate.rb'), payload)
      records = RubyVowTrustedCheckerJob.inventory_candidate(candidate)
      assert_equal 1, records.length
      assert_equal 'candidate.rb', records.first.fetch('path')
      assert_equal Digest::SHA256.file(File.join(candidate, 'candidate.rb')).hexdigest,
        records.first.fetch('sha256')
      refute File.exist?(marker)
    end
  end

  def test_candidate_path_is_bound_to_the_workspace_candidate_directory
    Dir.mktmpdir('rubyvow-trusted-job-') do |workspace|
      trusted = File.join(workspace, 'trusted')
      candidate = File.join(workspace, 'candidate')
      Dir.mkdir(trusted)
      Dir.mkdir(candidate)
      old_workspace = ENV['GITHUB_WORKSPACE']
      ENV['GITHUB_WORKSPACE'] = workspace
      assert_equal File.realpath(candidate), RubyVowTrustedCheckerJob.validate_candidate_root(candidate, trusted)
      assert_raises(ArgumentError) do
        RubyVowTrustedCheckerJob.validate_candidate_root(trusted, trusted)
      end
    ensure
      old_workspace ? ENV['GITHUB_WORKSPACE'] = old_workspace : ENV.delete('GITHUB_WORKSPACE')
    end
  end

  def test_candidate_report_is_rejected_or_unknown_without_any_promotion_inputs
    Dir.mktmpdir('rubyvow-trusted-job-') do |workspace|
      candidate = File.join(workspace, 'candidate')
      Dir.mkdir(candidate)
      report = File.join(candidate, 'report.json')
      manifest = File.join(candidate, 'manifest.json')
      File.write(report, JSON.generate(schema: 3, status: 'SMT_VALID', complete: false,
        independent_checker: false))
      File.write(manifest, JSON.generate(schema: 1, artifact_kind: 'release_source'))
      result = RubyVowTrustedCheckerJob.check_candidate_evidence(
        { evidence: 'report.json', manifest: 'manifest.json' }, candidate)
      assert_equal 'UNKNOWN', result.fetch(:status)
      assert_equal false, result.fetch(:promotion_eligible)
      assert_equal 'REPORT_NOT_PROVED', result.dig(:errors, 0, :code)

      unsafe = { schema: 3, status: 'PROVED', obligations: [
        { evidence: { lean_source: '#eval IO.println "candidate-controlled"' } }
      ] }
      File.write(report, JSON.generate(unsafe))
      error = assert_raises(ArgumentError) do
        RubyVowTrustedCheckerJob.check_candidate_evidence(
          { evidence: 'report.json', manifest: 'manifest.json' }, candidate)
      end
      assert_match(/candidate Lean source is not accepted/, error.message)

      File.write(report, JSON.generate(schema: 3, status: 'SMT_VALID'))
      File.write(manifest, JSON.generate(schema: 2, artifact_kind: 'release_source'))
      rejected = RubyVowTrustedCheckerJob.check_candidate_evidence(
        { evidence: 'report.json', manifest: 'manifest.json' }, candidate)
      assert_equal 'REJECTED', rejected.fetch(:status)
      assert_equal ['REJECTED', 4], RubyVowTrustedCheckerJob.job_outcome(
        tests: [{ exit_code: 0 }], candidate_gate: rejected)
    end
  end

  def test_candidate_lean_text_is_classified_as_code_and_rejected
    report = { 'obligations' => [{ 'evidence' => { 'lean_source' => '#eval IO.println "unsafe"' } }] }
    assert RubyVowTrustedCheckerJob.contains_lean_source?(report)
    refute RubyVowTrustedCheckerJob.contains_lean_source?({ 'digest' => 'f' * 64, 'claim' => 'true' })
  end

  def test_trusted_test_runner_requires_real_non_skipped_minitest_evidence
    Dir.mktmpdir('rubyvow-trusted-job-tests-') do |trusted|
      test_dir = File.join(trusted, 'test', 'conformance')
      FileUtils.mkdir_p(test_dir)
      test_path = File.join(test_dir, 'fixture.rb')
      File.write(test_path, <<~RUBY)
        require 'minitest/autorun'
        class TrustedFixtureTest < Minitest::Test
          def test_first; assert true; end
          def test_second; assert_equal 2, 1 + 1; end
        end
      RUBY
      passed = RubyVowTrustedCheckerJob.run_trusted_test(trusted, 'test/conformance/fixture.rb')
      assert_equal 0, passed.fetch(:exit_code)
      assert_equal 2, passed.fetch(:runs)
      assert_equal 2, passed.fetch(:assertions)
      assert_equal %w[test_first test_second], passed.fetch(:test_names).sort

      File.write(test_path, "puts '2 runs, 3 assertions, 0 failures, 0 errors, 1 skips'\n")
      skipped = RubyVowTrustedCheckerJob.run_trusted_test(trusted, 'test/conformance/fixture.rb')
      refute_equal 0, skipped.fetch(:exit_code)
      assert_equal 2, skipped.fetch(:runs)
      assert_empty skipped.fetch(:test_names)

      File.write(test_path, "puts ENV.fetch('RUBYVOW_RUBY')\n")
      explicit_ruby = RubyVowTrustedCheckerJob.run_trusted_test(trusted, 'test/conformance/fixture.rb',
        extra_env: { 'RUBYVOW_RUBY' => 'trusted-ruby.exe' })
      assert_equal 'trusted-ruby.exe', explicit_ruby.fetch(:stdout).strip
    end
  end

  def test_t54_corpus_summary_is_required_and_reason_complete
    corpus_test = { suite: RubyVowTrustedCheckerJob::SUITES.fetch('t54-corpus'), exit_code: 0 }
    incomplete = { 'status' => 'INCOMPLETE', 'general_soundness_theorem_replayed' => false,
      'protected_replay_complete' => false }
    assert_equal ['ERROR', 1], RubyVowTrustedCheckerJob.job_outcome(
      tests: [corpus_test], candidate_gate: nil, mutation_summary: incomplete)

    complete = RubyVow::Soundness::MutationCorpus.summarize(
      RubyVow::Soundness::MutationCorpus::IDS.map do |id|
        definition = RubyVow::Soundness::MutationCorpus.case!(id)
        statuses = (Array(definition[:required_statuses]) + Array(definition[:acceptable_statuses])).uniq
        controls = Array(definition[:required_controls]).to_h { |name| [name, true] }
        RubyVow::Soundness::MutationCorpus.evidence(id, observed: 'synthetic unit-test observation',
          fired: true, rejected: 'synthetic unit-test rejection',
          reason_codes: Array(definition[:required_reason_codes]), statuses: statuses, controls: controls)
      end
    )
    complete['general_soundness_theorem_replayed'] = true
    complete['general_soundness'] = { 'status' => 'KERNEL_REPLAYED' }
    assert_equal ['TESTED', 0], RubyVowTrustedCheckerJob.job_outcome(
      tests: [corpus_test], candidate_gate: nil, mutation_summary: complete)
  end

  def test_mutation_evidence_reader_rejects_duplicate_json_keys_and_non_objects
    Dir.mktmpdir('rubyvow-t54-evidence-') do |directory|
      path = File.join(directory, 'evidence.jsonl')
      File.write(path, "{\"id\":\"F01\",\"id\":\"F02\"}\n")
      assert_raises(ArgumentError) { RubyVowTrustedCheckerJob.read_mutation_evidence(path) }
      File.write(path, "[]\n")
      assert_raises(ArgumentError) { RubyVowTrustedCheckerJob.read_mutation_evidence(path) }
    end
  end

  def test_submitted_candidate_evidence_cannot_be_reported_as_a_successful_test_job
    passing_controls = [{ exit_code: 0 }]
    assert_equal ['TESTED', 0], RubyVowTrustedCheckerJob.job_outcome(
      tests: passing_controls, candidate_gate: nil)
    assert_equal ['UNKNOWN', 3], RubyVowTrustedCheckerJob.job_outcome(
      tests: passing_controls, candidate_gate: { status: 'UNKNOWN' })
    assert_equal ['REJECTED', 4], RubyVowTrustedCheckerJob.job_outcome(
      tests: passing_controls, candidate_gate: { status: 'REJECTED' })
    assert_equal ['CONDITIONAL', 3], RubyVowTrustedCheckerJob.job_outcome(
      tests: passing_controls, candidate_gate: nil,
      candidate_replay: { 'status' => 'CONDITIONAL', 'promotion_eligible' => false })
    assert_equal ['CANDIDATE_REPLAYED', 0], RubyVowTrustedCheckerJob.job_outcome(
      tests: passing_controls, candidate_gate: nil,
      candidate_replay: { 'status' => 'CANDIDATE_REPLAYED', 'promotion_eligible' => false })
    assert_equal ['ERROR', 1], RubyVowTrustedCheckerJob.job_outcome(
      tests: [{ exit_code: 1 }], candidate_gate: { status: 'UNKNOWN' })
  end

  def test_workflow_is_unprivileged_and_runs_only_from_trusted_checkout
    workflow = File.read(File.expand_path('../../.github/workflows/trusted-checker-t48-t54.yml', __dir__))
    assert_match(/^  pull_request:/, workflow)
    assert_match(/permissions:\s+contents: read/m, workflow)
    assert_includes workflow, 'path: trusted'
    assert_includes workflow, 'path: candidate'
    assert_includes workflow, 'trusted/tools/trusted_checker_job.rb'
    assert_includes workflow, '--replay-source examples/verified_withdraw.rbv'
    assert_includes workflow, '--suite t48,t54,t54-corpus,t54-receipt'
    assert_includes workflow, 'persist-credentials: false'
    refute_includes workflow, 'pull_request_target'
    refute_includes workflow, 'workflow_dispatch'
    refute_match(/secrets\./i, workflow)
    refute_includes workflow, 'actions/upload-artifact'
  end
end
