# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "installed_rubyvow"

class InstalledRubyVowCleanupTest < Minitest::Test
  include InstalledRubyVow

  def test_transient_windows_access_denial_retries_after_restoring_cwd
    original_directory = Dir.pwd
    root = Dir.mktmpdir("rubyvow-cleanup-retry-")
    working_directory = File.join(root, "install", "gems", "rubyvow-0")
    FileUtils.mkdir_p(working_directory)
    attempts = 0
    waits = []
    remove_entry = lambda do |path|
      attempts += 1
      raise Errno::EACCES, path if attempts == 1
      FileUtils.remove_entry(path)
    end

    Dir.chdir(working_directory)
    result = cleanup_installed_gem_sandbox(root, original_directory: original_directory,
      remove_entry: remove_entry, retry_wait: ->(attempt) { waits << attempt })

    assert_equal true, result
    assert_equal original_directory, Dir.pwd
    assert_equal 2, attempts
    assert_equal [1], waits
    refute File.exist?(root)
  ensure
    Dir.chdir(original_directory) if original_directory && File.directory?(original_directory)
    FileUtils.remove_entry(root) if root && File.directory?(root)
  end

  def test_repeated_access_denial_fails_after_bounded_retries_and_leaves_path_visible
    root = Dir.mktmpdir("rubyvow-cleanup-stuck-")
    attempts = 0
    waits = []
    remove_entry = lambda do |path|
      attempts += 1
      raise Errno::EACCES, path
    end

    error = assert_raises(Errno::EACCES) do
      remove_installed_gem_sandbox(root, remove_entry: remove_entry,
        retry_wait: ->(attempt) { waits << attempt })
    end

    assert_match root, error.message
    assert_equal 5, attempts
    assert_equal [1, 2, 3, 4], waits
    assert File.directory?(root), "failed cleanup must leave the path observable"
  ensure
    FileUtils.remove_entry(root) if root && File.directory?(root)
  end

  def test_cleanup_failure_does_not_replace_original_test_exception
    original_directory = Dir.pwd
    root = Dir.mktmpdir("rubyvow-cleanup-primary-")
    primary = RuntimeError.new("original test failure")
    attempts = 0
    remove_entry = lambda do |path|
      attempts += 1
      raise Errno::EACCES, path
    end
    rescued = nil
    _stdout, stderr = capture_io do
      begin
        begin
          raise primary
        ensure
          cleanup_installed_gem_sandbox(root, original_directory: original_directory,
            primary_error: primary, remove_entry: remove_entry, retry_wait: ->(_attempt) {})
        end
      rescue RuntimeError => error
        rescued = error
      end
    end

    assert_same primary, rescued
    assert_equal 5, attempts
    assert_includes stderr, "original test failure"
    assert_includes stderr, "Errno::EACCES"
    assert File.directory?(root), "cleanup failure must be reported and remain inspectable"
  ensure
    FileUtils.remove_entry(root) if root && File.directory?(root)
  end
end
