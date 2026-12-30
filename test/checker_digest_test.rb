# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "tmpdir"
require_relative "../lib/rubyvow/core"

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
end
