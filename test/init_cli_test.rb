# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "stringio"
require "open3"
require "rbconfig"
if RbConfig::CONFIG["host_os"].match?(/mswin|mingw|cygwin/i)
  require "fiddle/import"
  module RubyVowInitTestWindowsDirectory
    extend Fiddle::Importer
    dlload "kernel32.dll"
    extern "int RemoveDirectoryW(void*)"
  end
end
require_relative "../lib/rubyvow/cli"
require_relative "../lib/rubyvow/initializer"

class RubyVowInitCliTest < Minitest::Test
  def invoke(*args)
    output = StringIO.new
    previous = $stdout
    $stdout = output
    code = RubyVow::CLI.run(["init", *args, "--format", "json"])
    [code, JSON.parse(output.string)]
  ensure
    $stdout = previous
  end

  def test_creates_example_that_check_accepts
    Dir.mktmpdir do |directory|
      code, result = invoke(directory)
      assert_equal 0, code
      assert_equal 3, result.fetch("schema")
      assert_equal "CREATED", result.fetch("status")
      source = File.join(directory, "rubyvow_example.rbv")
      assert File.file?(source)
      output = StringIO.new
      previous = $stdout
      $stdout = output
      check_code = RubyVow::CLI.run(["check", source, "--format", "json"])
      check_report = JSON.parse(output.string)
      assert_includes [0, 3], check_code
      assert_kind_of Array, check_report.fetch("obligations")
      refute_empty check_report.fetch("obligations")
      if ENV["RUBYVOW_Z3"] && File.file?(ENV.fetch("RUBYVOW_Z3"))
        assert_equal "SMT_VALID", check_report.fetch("status")
        assert_equal 3, check_code
        assert_empty Array(check_report["errors"])
      end
    ensure
      $stdout = previous
    end
  end

  def test_does_not_overwrite_existing_file
    Dir.mktmpdir do |directory|
      path = File.join(directory, "rubyvow_example.rbv")
      File.write(path, "keep me")
      code, result = invoke(directory)
      assert_equal 2, code
      assert_equal "ERROR", result.fetch("status")
      assert_equal "keep me", File.read(path)
    end
  end

  def test_rejects_missing_destination_and_extra_arguments
    Dir.mktmpdir do |directory|
      code, result = invoke(File.join(directory, "missing"))
      assert_equal 2, code
      assert_equal "ERROR", result.fetch("status")
      code, result = invoke(directory, directory)
      assert_equal 2, code
      assert_equal "ERROR", result.fetch("status")
    end
  end

  def test_rejects_symlink_destination
    Dir.mktmpdir do |directory|
      target = File.join(directory, "target")
      link = File.join(directory, "link")
      Dir.mkdir(target)
      link_kind = create_link(target, link)
      begin
        assert RubyVow::Initializer.send(:windows_reparse_point?, link) if link_kind == :junction
        code, result = invoke(link)
        assert_equal 2, code
        assert_equal "ERROR", result.fetch("status")
        refute File.exist?(File.join(target, "rubyvow_example.rbv"))
      ensure
        remove_link(link, link_kind)
      end
    end
  end

  def test_rejects_symlinked_ancestor
    Dir.mktmpdir do |directory|
      target = File.join(directory, "target")
      link = File.join(directory, "link")
      Dir.mkdir(target)
      child = File.join(target, "child")
      Dir.mkdir(child)
      link_kind = create_link(target, link)
      begin
        assert RubyVow::Initializer.send(:windows_reparse_point?, link) if link_kind == :junction
        code, result = invoke(File.join(link, "child"))
        assert_equal 2, code
        assert_equal "ERROR", result.fetch("status")
      ensure
        remove_link(link, link_kind)
      end
    end
  end

  if RbConfig::CONFIG["host_os"].match?(/mswin|mingw|cygwin/i)
    def test_rejects_windows_junction_by_reparse_attribute
      Dir.mktmpdir do |directory|
        target = File.join(directory, "target")
        link = File.join(directory, "junction")
        Dir.mkdir(target)
        link_kind = create_junction(target, link)
        begin
          assert RubyVow::Initializer.send(:windows_reparse_point?, link)
          code, result = invoke(link)
          assert_equal 2, code
          assert_equal "ERROR", result.fetch("status")
        ensure
          remove_link(link, link_kind)
        end
      end
    end
  end

  private

  def create_link(target, link)
    File.symlink(target, link)
    :symlink
  rescue NotImplementedError, Errno::EACCES, Errno::EPERM
    raise unless RbConfig::CONFIG["host_os"].match?(/mswin|mingw|cygwin/i)

    create_junction(target, link)
  end

  def create_junction(target, link)
    script = "New-Item -ItemType Junction -Path $env:RV_LINK -Target $env:RV_TARGET -ErrorAction Stop | Out-Null"
    _out, error, status = Open3.capture3({ "RV_LINK" => link, "RV_TARGET" => target },
      "powershell.exe", "-NoProfile", "-NonInteractive", "-Command", script)
    raise "could not create test junction: #{error}" unless status.success?

    :junction
  end

  def remove_link(link, kind)
    if kind == :junction
      # RemoveDirectoryW unlinks the junction itself and never recurses.
      native_path = link.encode(Encoding::UTF_16LE) + "\0".encode(Encoding::UTF_16LE)
      raise "could not remove test junction (Win32 error #{Fiddle.last_error})" unless
        RubyVowInitTestWindowsDirectory.RemoveDirectoryW(native_path) != 0
    else
      File.unlink(link)
    end
  end
end
