# frozen_string_literal: true

require 'json'
require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/core'
require_relative '../../lib/rubyvow/evidence_checker'

class RubyVowRBSInputReplayTest < Minitest::Test
  def test_rbvs_implementation_and_rbs_sidecar_replay_in_isolated_checker
    Dir.mktmpdir('rubyvow-rbs-rbvs-') do |directory|
      ruby_path = File.join(directory, 'pair.rb')
      contract_path = File.join(directory, 'pair.rbvs')
      rbs_path = File.join(directory, 'pair.rbs')
      File.write(ruby_path, <<~RUBY)
        class PairTarget
          def self.allowed?(id)
            id >= 0
          end
        end
      RUBY
      File.write(contract_path, <<~RBVS)
        spec PairTarget.allowed?
          verified (id: Integer) -> Bool
          pure
          requires id >= 0
          ensures result == (id >= 0)
        end
      RBVS
      File.write(rbs_path, "class PairTarget\n  def self.allowed?: (Integer) -> bool\nend\n")

      report = RubyVow::Core.check(contract_path)
      assert_equal %w[pair.rbvs pair.rb pair.rbs], report.fetch(:input_manifest).map { |item| File.basename(item.fetch(:path)) }
      refute report.fetch(:errors).any? { |item| item[:code].to_s.start_with?('RBS_') }, report.fetch(:errors).inspect
      replay = RubyVow::EvidenceChecker.verify_isolated(contract_path, JSON.parse(JSON.generate(report)), timeout_seconds: 60)
      assert replay.fetch(:valid), replay.fetch(:errors).inspect
    end
  end

  def test_plain_rb_rbs_sidecar_must_name_a_real_method_with_matching_arity
    Dir.mktmpdir('rubyvow-rbs-rb-') do |directory|
      ruby_path = File.join(directory, 'plain.rb')
      rbs_path = File.join(directory, 'plain.rbs')
      File.write(ruby_path, "module PlainTarget\n  class Nested\n    def self.call(value)\n      value\n    end\n  end\nend\n")
      File.write(rbs_path, "class PlainTarget::Nested\n  def self.call: (Integer) -> Integer\nend\n")
      valid_types = RubyVow::Core.check(ruby_path)
      assert_equal %w[plain.rb plain.rbs], valid_types.fetch(:input_manifest).map { |item| File.basename(item.fetch(:path)) }
      refute valid_types.fetch(:errors).any? { |item| item[:code].to_s.start_with?('RBS_') }, valid_types.fetch(:errors).inspect

      File.write(rbs_path, "class OtherTarget\n  def self.call: (Integer) -> Integer\nend\n")
      missing_method = RubyVow::Core.check(ruby_path)
      assert_includes missing_method.fetch(:errors).map { |item| item[:code] }, 'RBS_SOURCE_METHOD_MISSING'

      File.write(rbs_path, "class PlainTarget::Nested\n  def self.call: (Integer, Integer) -> Integer\nend\n")
      wrong_arity = RubyVow::Core.check(ruby_path)
      assert_includes wrong_arity.fetch(:errors).map { |item| item[:code] }, 'RBS_ARITY_MISMATCH'
    end
  end

  def test_replay_rejects_foreign_duplicate_and_partial_ordered_file_inputs
    Dir.mktmpdir('rubyvow-rbs-manifest-') do |directory|
      ruby_path, contract_path, rbs_path = write_pair(directory)
      original = JSON.parse(JSON.generate(RubyVow::Core.check(contract_path)))
      source_entry = original.fetch('input_manifest').find { |item| item.fetch('path') == File.expand_path(contract_path) }

      foreign = Marshal.load(Marshal.dump(original))
      foreign_path = File.join(directory, 'unrelated.rb')
      File.write(foreign_path, "# foreign manifest input\n")
      foreign.fetch('input_manifest') << { 'path' => File.expand_path(foreign_path), 'digest' => Digest::SHA256.file(foreign_path).hexdigest }
      assert_replay_rejects_manifest(contract_path, foreign)

      duplicate_main = Marshal.load(Marshal.dump(original))
      duplicate_main.fetch('input_manifest') << Marshal.load(Marshal.dump(source_entry))
      assert_replay_rejects_manifest(contract_path, duplicate_main)

      partial = Marshal.load(Marshal.dump(original))
      partial.fetch('input_manifest').reject! { |item| item.fetch('path') == File.expand_path(ruby_path) }
      assert_replay_rejects_manifest(contract_path, partial)

      reordered = Marshal.load(Marshal.dump(original))
      reordered.fetch('input_manifest').reverse!
      assert_replay_rejects_manifest(contract_path, reordered)
    end
  end

  private

  def write_pair(directory)
    ruby_path = File.join(directory, 'pair.rb')
    contract_path = File.join(directory, 'pair.rbvs')
    rbs_path = File.join(directory, 'pair.rbs')
    File.write(ruby_path, "class PairTarget\n  def self.allowed?(id)\n    id >= 0\n  end\nend\n")
    File.write(contract_path, "spec PairTarget.allowed?\n verified (id: Integer) -> Bool\n pure\n requires id >= 0\n ensures result == (id >= 0)\nend\n")
    File.write(rbs_path, "class PairTarget\n  def self.allowed?: (Integer) -> bool\nend\n")
    [ruby_path, contract_path, rbs_path]
  end

  def assert_replay_rejects_manifest(path, report)
    replay = RubyVow::EvidenceChecker.verify(path, report)
    refute replay.fetch(:valid)
    assert_includes replay.fetch(:errors), 'RBS_INPUT_MANIFEST_MISMATCH'
  end
end
