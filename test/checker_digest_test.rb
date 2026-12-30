# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rubyvow/core"
require_relative "../lib/rubyvow/evidence_checker"

class CheckerDigestTest < Minitest::Test
  def setup_copy
    source_root = File.expand_path("..", __dir__)
    dir = Dir.mktmpdir("rubyvow-checker-digest")
    RubyVow::Core::CHECKER_FILES.each do |relative|
      source = File.join(source_root, relative)
      target = File.join(dir, relative)
      FileUtils.mkdir_p(File.dirname(target))
      FileUtils.cp(source, target)
    end
    [dir, source_root]
  end

  def test_digest_is_stable_across_checkout_roots_and_binds_real_checker_files
    first, source = setup_copy
    second = Dir.mktmpdir("rubyvow-checker-copy")
    RubyVow::Core::CHECKER_FILES.each do |relative|
      target = File.join(second, relative)
      FileUtils.mkdir_p(File.dirname(target))
      FileUtils.cp(File.join(source, relative), target)
    end
    base = RubyVow::Core.checker_digest_for(root: first)
    assert_equal base, RubyVow::Core.checker_digest_for(root: second)

    checker = File.join(first, "lib/rubyvow/verification/checker.rb")
    File.open(checker, "a") { |file| file.write("\n# mutation\n") }
    refute_equal base, RubyVow::Core.checker_digest_for(root: first)
  ensure
    FileUtils.remove_entry(first) if first && File.directory?(first)
    FileUtils.remove_entry(second) if second && File.directory?(second)
  end

  def test_missing_inventory_member_fails_closed
    dir = Dir.mktmpdir("rubyvow-checker-missing")
    assert_raises(RuntimeError) { RubyVow::Core.checker_digest_for(root: dir) }
  ensure
    FileUtils.remove_entry(dir) if dir && File.directory?(dir)
  end

  def test_prism_bridge_files_are_in_checker_receipts_and_invalidate_old_evidence
    bridge_files = %w[
      lib/rubyvow/verification/prism_bridge.rb
      lean/RubyVow/PrismBridge.lean
    ]
    assert_equal bridge_files, bridge_files & RubyVow::Core::CHECKER_FILES

    source = <<~RBV
      class Rule
        verified def self.apply(x: Integer) -> Integer
          ensures result == x + 1
          x + 1
        end
      end
    RBV

    bridge_files.each do |relative|
      root, = setup_copy
      policy = File.join(root, "receipt.rbv")
      File.write(policy, source)
      expected = RubyVow::EvidenceChecker.expected_from_source(policy)
      expected_ids = expected[:obligations].map { |item| item.fetch("id") }
      receipt = {
        "target" => expected[:obligations].map { |item| item.fetch("target") }.uniq,
        "policy_digest" => expected.fetch(:digest),
        "checker_digest" => RubyVow::Core.checker_digest,
        "expected_keys" => expected_ids,
        "checked_keys" => [],
        "obligations" => expected[:obligations].map do |item|
          { "id" => item.fetch("id"), "target" => item.fetch("target"),
            "claim" => "requires -> #{item.fetch('claim')}",
            "source_digest" => expected.fetch(:digest), "status" => "UNKNOWN" }
        end
      }
      baseline = verify_in_root(root, policy, receipt)
      assert_equal true, baseline.fetch("valid"), baseline.inspect
      manifest_before = RubyVow::DependencyClosure.checker_manifest_digest_for(root)

      changed_file = File.join(root, relative)
      File.open(changed_file, "a") { |file| file.write("\n# bridge mutation\n") }
      refute_equal manifest_before, RubyVow::DependencyClosure.checker_manifest_digest_for(root), relative
      stale = verify_in_root(root, policy, receipt)
      assert_includes stale.fetch("errors"), "CHECKER_DIGEST_MISMATCH", relative
    ensure
      FileUtils.remove_entry(root) if root && File.directory?(root)
      root = nil
    end
  end

  private

  def verify_in_root(root, policy, report)
    script = <<~'RUBY'
      require "json"
      require "rubyvow/evidence_checker"
      report = JSON.parse(STDIN.read)
      STDOUT.write(JSON.generate(RubyVow::EvidenceChecker.verify(ARGV.fetch(0), report)))
    RUBY
    stdout, stderr, status = Open3.capture3({ "RUBYOPT" => nil, "RUBYLIB" => nil },
      RbConfig.ruby, "-I", File.join(root, "lib"), "-e", script,
      policy, stdin_data: JSON.generate(report))
    raise "isolated evidence checker failed: #{stderr}" unless status.success?
    JSON.parse(stdout)
  end
end
