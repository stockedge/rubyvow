# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../lib/rubyvow/core'
require_relative '../lib/rubyvow/consumers'

class ConsumersSchema3Test < Minitest::Test
  def test_current_core_report_passes_shared_independent_adjudication
    Dir.mktmpdir('rubyvow-consumers') do |dir|
      path = File.join(dir, 'plain.rb')
      File.write(path, "class PlainRuby; end\n")
      report = RubyVow::Core.check(path)
      result = RubyVow::Consumers.verify_source_report(path, report)

      assert_equal 3, report[:schema]
      assert result['required']
      assert result['valid'], result['errors'].inspect
      assert_equal report[:status], result.dig('report', 'status')
      assert result.dig('report', 'independent_coverage', 'valid')
    end
  end

  def test_schema3_report_cannot_skip_missing_source_or_environment_identity
    Dir.mktmpdir('rubyvow-consumers') do |dir|
      path = File.join(dir, 'plain.rb')
      File.write(path, "class PlainRuby; end\n")
      original = RubyVow::Core.check(path)
      {
        'policy_digest' => 'SCHEMA3_POLICY_DIGEST_MISSING',
        'input_manifest' => 'SCHEMA3_INPUT_MANIFEST_INVALID',
        'checker_digest' => 'SCHEMA3_CHECKER_DIGEST_MISSING',
        'environment_digest' => 'SCHEMA3_ENVIRONMENT_DIGEST_MISSING'
      }.each do |field, reason|
        mutated = original.dup
        mutated.delete(field.to_sym)
        result = RubyVow::Consumers.verify_source_report(path, mutated)
        refute result['valid'], field
        assert_equal 'ERROR', result.dig('report', 'status')
        assert_includes result['errors'], reason
      end
    end
  end

  def test_stale_checker_and_environment_digests_are_rejected
    Dir.mktmpdir('rubyvow-consumers') do |dir|
      path = File.join(dir, 'plain.rb')
      File.write(path, "class PlainRuby; end\n")
      report = RubyVow::Core.check(path)

      stale_checker = RubyVow::Consumers.verify_source_report(path, report.merge(checker_digest: 'a' * 64))
      refute stale_checker['valid']
      assert_includes stale_checker['errors'], 'SCHEMA3_CHECKER_DIGEST_STALE'

      stale_environment = RubyVow::Consumers.verify_source_report(path, report.merge(environment_digest: 'b' * 64))
      refute stale_environment['valid']
      assert_includes stale_environment['errors'], 'SCHEMA3_ENVIRONMENT_DIGEST_STALE'
    end
  end

  def test_legacy_report_without_schema3_manifest_keeps_legacy_path
    result = RubyVow::Consumers.verify_source_report('unused.rb', { 'status' => 'UNKNOWN' })
    refute result['required']
    assert result['valid']
  end
end
