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

  def test_checker_inventory_covers_every_transitive_core_dependency
    root = File.expand_path("..", __dir__)
    normalized_root = root.tr("\\", "/").sub(%r{/\z}, "")
    visited = {}
    pending = ["lib/rubyvow/core.rb"]
    until pending.empty?
      relative = pending.pop
      next if visited[relative]
      visited[relative] = true
      source = File.read(File.join(root, relative))
      source.scan(/require_relative\s+[\"']([^\"']+)[\"']/).flatten.each do |dependency|
        path = File.expand_path(dependency, File.dirname(File.join(root, relative)))
        path += ".rb" unless File.extname(path) == ".rb"
        normalized_path = path.tr("\\", "/")
        prefix = "#{normalized_root}/"
        pending << normalized_path.delete_prefix(prefix) if normalized_path.start_with?(prefix)
      end
    end

    refute_empty visited, "Core dependency traversal did not visit any files"
    assert_includes visited, "lib/rubyvow/core.rb"
    assert_equal RubyVow::Core::CHECKER_FILES.uniq, RubyVow::Core::CHECKER_FILES,
      "checker digest inventory must not contain duplicate paths"
    missing = visited.keys - RubyVow::Core::CHECKER_FILES
    assert_empty missing, "Core dependencies are not covered by the checker digest"

    isolated, = setup_copy
    _stdout, stderr, status = Open3.capture3({ "RUBYOPT" => nil, "RUBYLIB" => nil },
      RbConfig.ruby, "-I", File.join(isolated, "lib"), "-e", "require 'rubyvow/core'")
    assert status.success?, "isolated Core load failed: #{stderr}"
  ensure
    FileUtils.remove_entry(isolated) if isolated && File.directory?(isolated)
  end

  def test_environment_digest_binds_resolved_lean_and_z3_executable_bytes
    Dir.mktmpdir('rubyvow-tool-identity-') do |directory|
      tool = File.join(directory, 'lean-fixture.exe')
      File.binwrite(tool, 'trusted tool bytes A')
      prior = ENV['RUBYVOW_LEAN']
      ENV['RUBYVOW_LEAN'] = tool
      before = RubyVow::Core.environment_digest
      identity = RubyVow::Core.executable_identity(tool)
      assert_equal File.realpath(tool), identity.fetch(:resolved)
      assert_equal Digest::SHA256.file(tool).hexdigest, identity.fetch(:sha256)

      File.binwrite(tool, 'trusted tool bytes B')
      refute_equal before, RubyVow::Core.environment_digest
    ensure
      prior ? ENV['RUBYVOW_LEAN'] = prior : ENV.delete('RUBYVOW_LEAN')
    end
  end

  def test_environment_digest_resolves_bare_tool_names_from_path
    Dir.mktmpdir('rubyvow-tool-path-') do |directory|
      tool_name = File::ALT_SEPARATOR ? 'z3-fixture' : 'z3-fixture'
      extension = File::ALT_SEPARATOR ? '.EXE' : ''
      tool = File.join(directory, "#{tool_name}#{extension}")
      File.binwrite(tool, 'z3 fixture bytes')
      prior_path = ENV['PATH']
      prior_z3 = ENV['RUBYVOW_Z3']
      prior_pathext = ENV['PATHEXT']
      ENV['PATH'] = directory
      ENV['PATHEXT'] = '.EXE' if File::ALT_SEPARATOR
      ENV['RUBYVOW_Z3'] = tool_name
      identity = RubyVow::Core.executable_identity(tool_name)
      assert_equal File.realpath(tool), identity.fetch(:resolved)
      assert_equal Digest::SHA256.file(tool).hexdigest, identity.fetch(:sha256)
      assert_match(/\A[0-9a-f]{64}\z/, RubyVow::Core.environment_digest)
    ensure
      prior_path ? ENV['PATH'] = prior_path : ENV.delete('PATH')
      prior_z3 ? ENV['RUBYVOW_Z3'] = prior_z3 : ENV.delete('RUBYVOW_Z3')
      prior_pathext ? ENV['PATHEXT'] = prior_pathext : ENV.delete('PATHEXT')
    end
  end

  def test_semantic_checker_files_are_in_receipts_and_invalidate_old_evidence
    bridge_files = %w[
      lib/rubyvow/verification/transaction_contract.rb
      lib/rubyvow/verification/prism_bridge.rb
      lean/RubyVow/PrismBridge.lean
    ]
    assert_equal bridge_files, bridge_files & RubyVow::Core::CHECKER_FILES

    source = <<~RBV
      # rubyvow: 1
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
            "source_digest" => expected.fetch(:digest), "status" => "UNKNOWN",
            "scope" => "ir", "requested_scope" => "ir", "basis" => nil,
            "axioms" => [], "dependency_ids" => [] }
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
