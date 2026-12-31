# frozen_string_literal: true

require 'minitest/autorun'
require 'stringio'
require 'tmpdir'
require 'uri'
require_relative '../lib/rubyvow/lsp'

class LspAdjudicationTest < Minitest::Test
  def test_lsp_runs_current_core_schema3_report_through_shared_adjudicator
    Dir.mktmpdir('rubyvow-lsp-adjudication') do |root|
      server = RubyVow::LSP::Server.new
      initialize_server(server, root)
      uri = file_uri(File.join(root, 'plain.rb'))
      server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => "class Plain; end\n" })

      result = server.handle('workspace/executeCommand', 'command' => 'rubyvow.inspectEvidence', 'arguments' => [uri])
      inspection = result.dig('contents', 'value')
      assert_includes inspection, 'independent_coverage'
      assert_includes inspection, '"valid": true'
      refute_includes inspection, 'INDEPENDENT_COVERAGE_REJECTED'
    end
  end

  def test_lock_change_during_analysis_replaces_candidate_report_with_stale
    Dir.mktmpdir('rubyvow-lsp-lock') do |root|
      lock = File.join(root, 'Gemfile.lock')
      File.write(lock, "revision one\n")
      analyzer = lambda do |path, _text|
        report = RubyVow::Core.check(path)
        File.write(lock, "revision two\n")
        report
      end
      server = RubyVow::LSP::Server.new(analyzer: analyzer)
      initialize_server(server, root)
      uri = file_uri(File.join(root, 'plain.rb'))
      result = server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => "class Plain; end\n" })

      assert_equal 'STALE', result.dig('params', 'diagnostics', 0, 'code')
      inspection = server.handle('workspace/executeCommand', 'command' => 'rubyvow.inspectEvidence', 'arguments' => [uri]).dig('contents', 'value')
      assert_includes inspection, 'ANALYSIS_INPUTS_CHANGED'
      refute_includes inspection, 'PROVED'
    end
  end

  def test_watched_lock_change_invalidates_cached_diagnostics
    Dir.mktmpdir('rubyvow-lsp-lock-watch') do |root|
      lock = File.join(root, 'Gemfile.lock')
      File.write(lock, "revision one\n")
      server = RubyVow::LSP::Server.new
      initialize_server(server, root)
      uri = file_uri(File.join(root, 'plain.rb'))
      server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => "class Plain; end\n" })
      File.write(lock, "revision two\n")

      notifications = server.handle('workspace/didChangeWatchedFiles', 'changes' => [{ 'uri' => file_uri(lock), 'type' => 2 }])
      assert_operator notifications.length, :<=, 1
      if notifications.any?
        assert_equal uri, notifications.first.dig('params', 'uri')
        assert_equal 'STALE', notifications.first.dig('params', 'diagnostics', 0, 'code')
        assert_includes notifications.first.dig('params', 'diagnostics', 0, 'message'), 'changed'
      end
      inspection = server.handle('workspace/executeCommand', 'command' => 'rubyvow.inspectEvidence', 'arguments' => [uri]).dig('contents', 'value')
      assert_includes inspection, '"status": "STALE"'
    end
  end

  def test_stdio_publishes_stale_diagnostics_after_watched_lock_change
    Dir.mktmpdir('rubyvow-lsp-lock-stdio') do |root|
      lock = File.join(root, 'Gemfile.lock')
      started = File.join(root, 'analysis.started')
      File.write(lock, "revision one\n")
      uri = file_uri(File.join(root, 'plain.rb'))
      analyzer = lambda do |path, _text|
        File.write(started, 'started')
        RubyVow::Core.check(path)
      end
      server = RubyVow::LSP::Server.new(analyzer: analyzer)
      messages = [
        { 'jsonrpc' => '2.0', 'id' => 1, 'method' => 'initialize', 'params' => { 'rootUri' => file_uri(root) } },
        { 'jsonrpc' => '2.0', 'method' => 'textDocument/didOpen', 'params' => { 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => "class Plain; end\n" } } },
        { 'jsonrpc' => '2.0', 'method' => 'workspace/didChangeWatchedFiles', 'params' => { 'changes' => [{ 'uri' => file_uri(lock), 'type' => 2 }] } },
        { 'jsonrpc' => '2.0', 'id' => 2, 'method' => 'shutdown', 'params' => {} },
        { 'jsonrpc' => '2.0', 'method' => 'exit', 'params' => {} }
      ]
      stream = messages.map do |message|
        body = JSON.generate(message)
        "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
      end.join
      input = MutatingInput.new(stream, lock, started, 3)
      output = StringIO.new

      assert_equal 0, RubyVow::LSP.run(input: input, output: output, server: server)
      assert_includes output.string, 'textDocument/publishDiagnostics'
      assert_includes output.string, 'changed during analysis'
      assert_includes output.string, '"code":"STALE"'
    end
  end

  def test_checker_identity_change_during_analysis_cannot_keep_successful_diagnostics
    Dir.mktmpdir('rubyvow-lsp-checker') do |root|
      original = RubyVow::Core.method(:checker_digest)
      calls = 0
      RubyVow::Core.define_singleton_method(:checker_digest) do
        calls += 1
        calls <= 3 ? 'a' * 64 : 'b' * 64
      end
      server = RubyVow::LSP::Server.new(analyzer: ->(path, _text) { RubyVow::Core.check(path) })
      initialize_server(server, root)
      uri = file_uri(File.join(root, 'plain.rb'))
      result = server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => "class Plain; end\n" })
      assert_equal 'STALE', result.dig('params', 'diagnostics', 0, 'code')
    ensure
      RubyVow::Core.define_singleton_method(:checker_digest, original) if original
    end
  end

  private

  def initialize_server(server, root)
    server.handle('initialize', 'rootUri' => file_uri(root))
  end

  def file_uri(path)
    RubyVow::LSP::Server.allocate.send(:path_to_uri, path)
  end

  class MutatingInput
    def initialize(text, path, started_path, mutate_on_read)
      @input = StringIO.new(text)
      @path = path
      @started_path = started_path
      @mutate_on_read = mutate_on_read
      @reads = 0
    end

    def gets(*args)
      @input.gets(*args)
    end

    def read(length = nil)
      @reads += 1
      if @reads == @mutate_on_read
        deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 10
        sleep(0.01) until File.exist?(@started_path) || Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
        File.write(@path, "revision two\n")
      end
      @input.read(length)
    end
  end
end
