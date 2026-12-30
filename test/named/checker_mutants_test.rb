# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/soundness/mutation_corpus"
require_relative "suite_support"

class NamedCheckerMutantsTest < Minitest::Test
  include NamedSuiteSupport

  def test_f01_to_f12_mutation_controls
    run_conformance("../soundness/mutation_corpus_test.rb")
  end

  def test_not_fired_or_missing_mutations_cannot_be_counted_as_complete
    assert_raises(ArgumentError) do
      RubyVow::Soundness::MutationCorpus.evidence("F01", observed: "no probe", fired: false, rejected: "none")
    end
    one = RubyVow::Soundness::MutationCorpus.evidence("F01", observed: "fired", fired: true, rejected: "controlled reason")
    report = RubyVow::Soundness::MutationCorpus.summarize([one])
    assert_equal "INCOMPLETE", report.fetch("status")
    assert_equal 11, report.fetch("missing_ids").length
  end
end
