# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../../lib/rubyvow/evidence_checker"
require_relative "../../lib/rubyvow/core"

class T18EvidenceInvalidationTest < Minitest::Test
  def test_source_change_invalidates_saved_obligation_coverage
    Dir.mktmpdir("rubyvow-t18") do |dir|
      path = File.join(dir, "policy.rbv")
      original = <<~RUBY
        class Policy
          verified def self.value(x: Integer) -> Integer
            pure
            ensures result == x
            x
          end
        end
      RUBY
      changed = original.sub("ensures result == x", "ensures result == result")
      File.write(path, original)
      source = RubyVow::EvidenceChecker.expected_from_source(path)
      report = {
        "target" => source[:obligations].map { |o| o["target"] }.uniq,
        "policy_digest" => source[:digest],
        "checker_digest" => RubyVow::Core.checker_digest,
        "environment_digest" => RubyVow::Core.environment_digest,
        "input_manifest" => [{ "path" => File.expand_path(path), "digest" => source[:digest] }],
        "expected_keys" => source[:obligations].map { |o| o["id"] },
        "checked_keys" => [],
        "obligations" => source[:obligations].map do |o|
          { "id" => o["id"], "claim" => "requires -> #{o['claim']}", "status" => "UNKNOWN", "source_digest" => source[:digest] }
        end
      }
      assert RubyVow::EvidenceChecker.verify(path, report)[:valid]
      File.write(path, changed)
      stale = RubyVow::EvidenceChecker.verify(path, report)
      refute stale[:valid]
      assert_includes stale[:errors], "SOURCE_DIGEST_MISMATCH"
      assert stale[:errors].any? { |e| e.start_with?("CLAIM_MISMATCH:") }
    end
  end

  def test_checker_version_and_runtime_configuration_change_invalidate_evidence
    Dir.mktmpdir("rubyvow-t18-config") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, <<~RUBY)
        class Policy
          verified def self.value(x: Integer) -> Integer
            pure
            ensures result == x
            x
          end
        end
      RUBY
      report = valid_report(path)
      report["checker_digest"] = "old-checker-version"
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "CHECKER_DIGEST_MISMATCH"
      report = valid_report(path)
      prior = ENV["RUBYVOW_Z3"]
      ENV["RUBYVOW_Z3"] = "changed-z3-configuration"
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "ENVIRONMENT_DIGEST_MISMATCH"
    ensure
      prior ? ENV["RUBYVOW_Z3"] = prior : ENV.delete("RUBYVOW_Z3")
    end
  end

  def test_runtime_prepend_changes_checker_digest
    Dir.mktmpdir("rubyvow-t18-prepend") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, "class Policy; verified def self.value(x: Integer) -> Integer; ensures result == x; x; end; end\n")
      report = valid_report(path)
      injected = Module.new { define_method(:check) { |_path, **_opts| { status: "PROVED" } } }
      RubyVow::Core.singleton_class.prepend(injected)
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "CHECKER_DIGEST_MISMATCH"
    ensure
      injected&.remove_method(:check) if injected&.instance_methods(false)&.include?(:check)
    end
  end

  def test_gem_version_change_followed_by_core_reload_invalidates_old_digest
    Dir.mktmpdir("rubyvow-t18-reload") do |dir|
      path = File.join(dir, "policy.rbv")
      File.write(path, <<~RUBY)
        class Policy
          verified def self.value(x: Integer) -> Integer
            pure
            ensures result == x
            x
          end
        end
      RUBY
      report = valid_report(path)
      prior_version = RubyVow::VERSION
      RubyVow.send(:remove_const, :VERSION)
      RubyVow.const_set(:VERSION, "#{prior_version}+reload-fixture")
      load File.expand_path("../../lib/rubyvow/core.rb", __dir__)
      assert_includes RubyVow::EvidenceChecker.verify(path, report)[:errors], "CHECKER_DIGEST_MISMATCH"
    ensure
      if prior_version
        RubyVow.send(:remove_const, :VERSION) if RubyVow.const_defined?(:VERSION, false)
        RubyVow.const_set(:VERSION, prior_version)
      end
    end
  end

  private

  def valid_report(path)
    source = RubyVow::EvidenceChecker.expected_from_source(path)
    { "target" => source[:obligations].map { |o| o["target"] }.uniq,
      "policy_digest" => source[:digest], "checker_digest" => RubyVow::Core.checker_digest,
      "environment_digest" => RubyVow::Core.environment_digest,
      "input_manifest" => [{ "path" => File.expand_path(path), "digest" => source[:digest] }],
      "expected_keys" => source[:obligations].map { |o| o["id"] }, "checked_keys" => [],
      "obligations" => source[:obligations].map do |o|
        { "id" => o["id"], "claim" => "requires -> #{o['claim']}", "status" => "UNKNOWN", "source_digest" => source[:digest] }
      end }
  end
end
