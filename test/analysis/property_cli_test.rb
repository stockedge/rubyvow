# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/analysis/property_cli"

class PropertyCLITest < Minitest::Test
  P = RubyVow::Analysis::PropertyCLI

  def test_seeded_failure_records_provenance_and_replay_checks_both_inputs
    manifest = { "property" => "x >= 0", "generators" => { "x" => { "type" => "integer", "min" => -40, "max" => 40 } }, "runs" => 200 }
    report = P.pbt(manifest, seed: 17)
    assert_equal 17, report.fetch("seed")
    assert_equal manifest.fetch("generators"), report.fetch("generators")
    assert_equal 0, report.fetch("discarded")
    assert report.fetch("pre_shrink_reproduced")
    assert report.fetch("post_shrink_reproduced")
    assert_equal "REFUTED", P.replay(report).fetch("status")

    out_of_domain = Marshal.load(Marshal.dump(report))
    out_of_domain["counterexample"]["x"] = -900
    assert_raises(ArgumentError) { P.replay(out_of_domain) }
    altered_original = Marshal.load(Marshal.dump(report))
    altered_original["original_input"]["x"] = 0
    assert_raises(ArgumentError) { P.replay(altered_original) }
    altered_seed = report.merge("seed" => report.fetch("seed") + 1)
    assert_raises(ArgumentError) { P.replay(altered_seed) }
    %w[schema status assurance complete].each do |field|
      altered = report.merge(field => (field == "complete" ? true : "tampered"))
      assert_raises(ArgumentError) { P.replay(altered) }
    end
  end

  def test_model_check_stops_at_first_counterexample_and_only_claims_complete_exhaustion
    base = { "property" => "x >= 0", "generators" => { "x" => { "type" => "integer", "min" => -4, "max" => 2 } } }
    failed = P.model_check(base)
    assert_equal "REFUTED", failed.fetch("status")
    assert_equal 1, failed.fetch("explored")
    refute failed.fetch("enumeration_complete")

    safe = P.model_check(base.merge("property" => "x >= -4"))
    assert_equal "BOUNDED", safe.fetch("status")
    assert_equal safe.fetch("search_limit"), safe.fetch("explored")
    assert safe.fetch("enumeration_complete")
    refute safe.fetch("complete")

    assert_equal "REFUTED", P.replay(failed).fetch("status")
    mutated = failed.merge("explored" => failed.fetch("explored") + 1)
    assert_raises(ArgumentError) { P.replay(mutated) }
    %w[schema assurance complete].each do |field|
      altered = failed.merge(field => (field == "complete" ? true : "tampered"))
      assert_raises(ArgumentError) { P.replay(altered) }
    end
  end
end
