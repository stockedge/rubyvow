# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "stringio"
require "fileutils"
require_relative "../../lib/rubyvow/acceptance"

class T53AtomicAcceptancePublicationTest < Minitest::Test
  def test_atomic_write_replaces_complete_output
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      File.write(path, "old complete report\n")
      RubyVow::Acceptance.atomic_write(path, "new complete report\n")
      assert_equal "new complete report\n", File.read(path)
      refute File.exist?(path + ".lock")
      assert_empty Dir.glob(File.join(dir, ".final.json.tmp-*"))
    end
  end

  def test_concurrent_writer_lock_preserves_existing_output
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      lock = path + ".lock"
      File.write(path, "previous report\n")
      File.write(lock, "another process owns this lock")
      error = assert_raises(RuntimeError) { RubyVow::Acceptance.atomic_write(path, "candidate report\n") }
      assert_match(/concurrent writer/, error.message)
      assert_equal "previous report\n", File.read(path)
      assert File.exist?(lock)
    end
  end

  def test_interrupted_rename_leaves_prior_output_and_cleans_temp
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      File.write(path, "previous report\n")
      singleton = File.singleton_class
      original_rename = singleton.instance_method(:rename)
      singleton.define_method(:rename) { |_source, _destination| raise IOError, "injected publication interruption" }
      begin
        assert_raises(IOError) { RubyVow::Acceptance.atomic_write(path, "partial candidate\n") }
      ensure
        singleton.define_method(:rename, original_rename)
      end
      assert_equal "previous report\n", File.read(path)
      refute File.exist?(path + ".lock")
      assert_empty Dir.glob(File.join(dir, ".final.json.tmp-*"))
    end
  end

  def test_unsupported_suite_publication_cannot_become_proved
    Dir.mktmpdir("rubyvow-t53") do |dir|
      path = File.join(dir, "final.json")
      old = $stdout
      $stdout = StringIO.new
      code = RubyVow::Acceptance.run(["--suite", "end-to-end", "--output", path])
      report = JSON.parse(File.read(path))
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      refute_equal "PROVED", report.fetch("status")
      assert_equal "UNSUPPORTED", report.fetch("suites").fetch(0).fetch("status")
    ensure
      $stdout = old
    end
  end
end
