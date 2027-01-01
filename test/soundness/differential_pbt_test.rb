# frozen_string_literal: true

require 'minitest/autorun'
require 'json'
require_relative '../../lib/rubyvow/soundness/differential_pbt'

class DifferentialPBTTest < Minitest::Test
  PBT = RubyVow::Soundness::DifferentialPBT

  def test_fresh_seed_runs_compare_one_thousand_generated_expressions_in_cruby
    seeds = 3.times.map { Random.new_seed }
    seeds.each do |seed|
      report = PBT.run(seed: seed, runs: 1_000)
      assert_equal seed, report.fetch('seed')
      assert_equal RbConfig.ruby, report.fetch('cruby_executable')
      assert_equal 'MATCHED', report.fetch('status'), "seed=#{seed}"
      assert_equal 3_000, report.fetch('generated')
      assert_equal 3_000, report.fetch('executed')
      unique_samples = report.fetch('samples').map { |sample| JSON.generate(sample) }.uniq.length
      assert_equal report.fetch('generated') - unique_samples, report.fetch('duplicates')
      assert_equal 0, report.fetch('discarded')
      assert_equal 0, report.fetch('unexecutable')
      assert_equal 0, report.fetch('mismatch_count')
      assert_equal 0, report.fetch('false_success_count')
      assert_equal 2_000, report.fetch('normal_matches')
      assert_equal 1_000, report.fetch('exception_matches')
      assert_equal({ 'NoMethodError' => 1_000 }, report.fetch('exception_class_matches'))
      assert_empty report.fetch('exception_class_mismatches')
      assert_equal 1_000, report.fetch('short_circuit_skipped_exception_matches')
      assert_equal false, report.fetch('complete')
      replay = PBT.replay(report)
      assert_equal 'MATCHED_REPLAYED', replay.fetch('status')
    end
  end

  def test_false_success_is_shrunk_recorded_and_replayed_in_cruby
    report = PBT.compare_samples(seed: Random.new_seed, samples: [
      { 'source_expression' => '(x < y)', 'candidate_expression' => '(x >= y)', 'x' => 7, 'y' => 4 }
    ])
    assert_equal 'FALSE_SUCCESS_FOUND', report.fetch('status')
    assert_equal 1, report.fetch('false_success_count')
    evidence = report.fetch('false_success')
    assert_equal({ 'x' => 0, 'y' => 0 }, evidence.fetch('input'))
    assert_equal false, evidence.fetch('cruby_value')
    assert_equal true, evidence.fetch('candidate_value')
    assert_operator evidence.fetch('shrink_steps'), :>, 0
    assert_equal true, evidence.fetch('reproduced')
    replay = PBT.replay(report)
    assert_equal 'FALSE_SUCCESS_REPLAYED', replay.fetch('status')
    assert_equal true, replay.fetch('reproduced')

    tampered = Marshal.load(Marshal.dump(report))
    tampered.dig('false_success', 'input')['x'] = 1
    assert_raises(ArgumentError) { PBT.replay(tampered) }
    tampered['evidence_digest'] = PBT.evidence_digest(tampered.reject { |key, _| key == 'evidence_digest' })
    assert_raises(ArgumentError, 'a refreshed digest must not bless changed shrink evidence') { PBT.replay(tampered) }
  end

  def test_replay_rederives_seeded_counts_and_rejects_refreshed_false_status
    report = PBT.run(seed: Random.new_seed, runs: 32)
    assert_equal 'MATCHED', report.fetch('status')
    forged = Marshal.load(Marshal.dump(report))
    forged['status'] = 'FALSE_SUCCESS_FOUND'
    forged['false_success_count'] = 1
    forged['evidence_digest'] = PBT.evidence_digest(forged.reject { |key, _| key == 'evidence_digest' })
    assert_raises(ArgumentError) { PBT.replay(forged) }
  end

  def test_changed_candidate_that_only_rejects_a_valid_case_is_not_recorded_as_false_success
    report = PBT.compare_samples(seed: Random.new_seed, samples: [
      { 'source_expression' => '(x < y)', 'candidate_expression' => '(x >= y)', 'x' => 4, 'y' => 7 }
    ])
    assert_equal 'DIFFERENTIAL_MISMATCH', report.fetch('status')
    assert_equal 0, report.fetch('false_success_count')
    assert_nil report.fetch('false_success')
    assert_equal true, report.dig('first_mismatch', 'cruby', 'value')
    assert_equal false, report.dig('first_mismatch', 'candidate', 'value')
  end

  def test_untrusted_expression_text_is_rejected_before_cruby_execution
    ["system", "Kernel.system('echo unsafe')", "x; system('echo unsafe')"].each do |expression|
      assert_raises(ArgumentError) do
        PBT.compare_samples(seed: 1, samples: [
          { 'source_expression' => expression, 'candidate_expression' => 'true', 'x' => 1, 'y' => 2 }
        ])
      end
    end
  end

  def test_exception_classes_match_exactly_and_short_circuit_skips_the_raising_branch
    samples = [
      { 'source_expression' => '(true && (nil + y))', 'candidate_expression' => '(true && (nil + y))', 'x' => 0, 'y' => 3 },
      { 'source_expression' => '(false || (nil + y))', 'candidate_expression' => '(false || (nil + y))', 'x' => 0, 'y' => 3 },
      { 'source_expression' => '(false && (nil + y))', 'candidate_expression' => '(false && (nil + y))', 'x' => 0, 'y' => 3 },
      { 'source_expression' => '(true || (nil + y))', 'candidate_expression' => '(true || (nil + y))', 'x' => 0, 'y' => 3 }
    ]
    report = PBT.compare_samples(seed: Random.new_seed, samples: samples)
    assert_equal 'MATCHED', report.fetch('status'), report.inspect
    assert_equal 2, report.fetch('exception_matches')
    assert_equal 2, report.fetch('normal_matches')
    assert_equal 2, report.fetch('short_circuit_skipped_exception_matches')
    assert_equal({ 'NoMethodError' => 2 }, report.fetch('exception_class_matches'))
    assert_equal 'MATCHED_REPLAYED', PBT.replay(report).fetch('status')

    runtime_error = PBT.compare_samples(seed: 5, samples: [
      { 'source_expression' => '(x + 1)', 'candidate_expression' => '(x + 1)', 'x' => nil, 'y' => 1 }
    ])
    assert_equal({ 'NoMethodError' => 1 }, runtime_error.fetch('exception_class_matches'))
    assert_equal 1, runtime_error.fetch('exception_matches')
  end
end
