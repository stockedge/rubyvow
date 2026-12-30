# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require "tmpdir"
require "uri"
require_relative "../../lib/rubyvow"
require_relative "../../lib/rubyvow/acceptance"
require_relative "../support/installed_rubyvow"

class T38LspConsumerTest < Minitest::Test
  include InstalledRubyVow
  def test_json_rpc_initialize_open_change_stale_change_close_and_shutdown
    server = RubyVow::LSP::Server.new
    initialized = server.handle("initialize")
    assert_equal true, initialized.dig("capabilities", "hoverProvider")
    assert_equal true, initialized.dig("capabilities", "definitionProvider")
    uri = "file:///tmp/日本語😀.rbv"
    first = server.handle("textDocument/didOpen", "textDocument" => { "uri" => uri, "version" => 1, "text" => "# 日本語😀\nverified def f(x: Integer) -> Integer\n  ensures result == x\n  x\nend\n" })
    assert_equal uri, first.dig("params", "uri")
    state = first.dig("params", "diagnostics").first&.fetch("code", "PROVED") || "PROVED"
    assert_includes %w[PROVED SMT_VALID UNKNOWN], state
    assert_equal 3, RubyVow::Consumers.exit_code(state) if state != "PROVED"
    hover = server.handle("textDocument/hover", "textDocument" => { "uri" => uri })
    assert_includes hover.dig("contents", "value"), "RubyVow status:"
    changed = server.handle("textDocument/didChange", "textDocument" => { "uri" => uri, "version" => 2 },
                            "contentChanges" => [{ "text" => "# updated 日本語\nnot ruby vow\n" }])
    assert_equal uri, changed.dig("params", "uri")
    assert_nil server.handle("textDocument/didChange", "textDocument" => { "uri" => uri, "version" => 1 },
                             "contentChanges" => [{ "text" => "stale" }])
    assert_nil server.handle("shutdown")
    closed = server.handle("textDocument/didClose", "textDocument" => { "uri" => uri })
    assert_empty closed.dig("params", "diagnostics")
  end

  def test_utf16_positions_and_cross_document_definition
    line = "日本語😀x"
    assert_equal 5, RubyVow::LSP::Server.utf16_column(line, 13)
    assert_equal 13, RubyVow::LSP::Server.byte_index_for_utf16(line, 5)
    server = RubyVow::LSP::Server.new
    target_uri = "file:///tmp/contract.rbv"
    source_uri = "file:///tmp/source.rb"
    server.handle("textDocument/didOpen", "textDocument" => { "uri" => target_uri, "version" => 1,
      "text" => "class Contract\n  def self.allow?(x)\n    x\n  end\nend\n" })
    server.handle("textDocument/didOpen", "textDocument" => { "uri" => source_uri, "version" => 1,
      "text" => "# 日本語😀\nContract.allow?\n" })
    location = server.handle("textDocument/definition", "textDocument" => { "uri" => source_uri },
                             "position" => { "line" => 1, "character" => 9 }).first
    assert_equal target_uri, location.fetch("uri")
    assert_equal 1, location.dig("range", "start", "line")
    assert_equal 11, location.dig("range", "start", "character")
  end

  def test_external_sidecar_definition_link_and_code_action_are_available
    Dir.mktmpdir("rubyvow-lsp-contract") do |root|
      contract_path = File.join(root, "account.rbvs")
      File.write(contract_path, "spec AccountMath.withdraw\n  verified (balance: Integer) -> Integer\n  ensures result >= 0\nend\n")
      root_uri = file_uri(root)
      server = RubyVow::LSP::Server.new
      server.handle("initialize", "rootUri" => root_uri)
      source_uri = file_uri(File.join(root, "app.rb"))
      server.handle("textDocument/didOpen", "textDocument" => { "uri" => source_uri, "version" => 1,
        "text" => "AccountMath.withdraw(10)\n" })
      location = server.handle("textDocument/definition", "textDocument" => { "uri" => source_uri },
                               "position" => { "line" => 0, "character" => 12 }).first
      assert_equal file_uri(contract_path), location.fetch("uri")
      assert_equal 0, location.dig("range", "start", "line")
      actions = server.handle("textDocument/codeAction", "textDocument" => { "uri" => source_uri },
                              "range" => { "start" => { "line" => 0, "character" => 0 }, "end" => { "line" => 0, "character" => 1 } })
      assert_equal "quickfix", actions.first.fetch("kind")
      inspected = server.handle("workspace/executeCommand", "command" => "rubyvow.inspectEvidence", "arguments" => [source_uri])
      assert_includes inspected.dig("contents", "value"), "status"
    end
  end

  def file_uri(path)
    absolute = File.expand_path(path).tr("\\", "/")
    URI::File.build(path: absolute.start_with?("/") ? absolute : "/#{absolute}").to_s
  end

  def test_japanese_and_emoji_diagnostic_position_is_utf16
    server = RubyVow::LSP::Server.new
    uri = "file:///tmp/unicode.rbv"
    source = "verified def f() -> Integer\n  ensures result == 1\n  日本語😀 x = )\nend\n"
    result = server.handle("textDocument/didOpen", "textDocument" => { "uri" => uri, "version" => 1, "text" => source })
    syntax = result.dig("params", "diagnostics").find { |diagnostic| diagnostic["code"] == "RUBY_SYNTAX" }
    refute_nil syntax
    assert_equal 2, syntax.dig("range", "start", "line")
    assert_equal 10, syntax.dig("range", "start", "character")
    assert_equal 11, syntax.dig("range", "end", "character")
  end

  def test_old_inflight_diagnostics_are_discarded_after_newer_version
    entered = Queue.new
    release = Queue.new
    analyzer = lambda do |_path, text|
      if text == "old"
        entered << true
        release.pop
      end
      { "schema" => 3, "status" => text == "old" ? "UNKNOWN" : "TESTED", "errors" => [] }
    end
    server = RubyVow::LSP::Server.new(analyzer: analyzer)
    uri = "file:///tmp/race.rbv"
    old = Thread.new do
      server.handle("textDocument/didOpen", "textDocument" => { "uri" => uri, "version" => 1, "text" => "old" })
    end
    entered.pop
    current = server.handle("textDocument/didChange", "textDocument" => { "uri" => uri, "version" => 2 },
                            "contentChanges" => [{ "text" => "current" }])
    assert_equal "TESTED", current.dig("params", "diagnostics", 0, "code")
    release << true
    assert_nil old.value
  end

  def test_json_rpc_stdio_frames_and_shared_consumer_status
    messages = [
      { "jsonrpc" => "2.0", "id" => 1, "method" => "initialize", "params" => {} },
      { "jsonrpc" => "2.0", "method" => "initialized", "params" => {} },
      { "jsonrpc" => "2.0", "id" => 2, "method" => "shutdown", "params" => {} },
      { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
    ]
    stream = messages.map do |message|
      body = JSON.generate(message)
      "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
    end.join
    input = StringIO.new(stream)
    output = StringIO.new
    assert_equal 0, RubyVow::LSP.run(input: input, output: output)
    assert_includes output.string, '"serverInfo"'
    assert_equal 2, output.string.scan(/Content-Length:/).length, "notifications must not receive JSON-RPC responses"
    assert_equal RubyVow::Consumers.diagnostic("CONDITIONAL"), RubyVow::Consumers.diagnostic("CONDITIONAL", "CONDITIONAL")
    assert_equal 3, RubyVow::Consumers.exit_code("CONDITIONAL")
    assert_equal 3, RubyVow::Consumers.exit_code("STALE")
    exit_body = JSON.generate("jsonrpc" => "2.0", "method" => "exit", "params" => {})
    exit_input = StringIO.new("Content-Length: #{exit_body.bytesize}\r\n\r\n#{exit_body}")
    assert_equal 1, RubyVow::LSP.run(input: exit_input, output: StringIO.new)
    assert_equal RubyVow::Consumers::EXIT_CODES, RubyVow::CLI::EXIT
    status = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(0)
    suite = RubyVow::Acceptance.summarize_outputs("consumer", ["test/conformance/T38_test.rb"], [["1 runs, 1 assertions, 0 failures, 0 errors, 0 skips", "", status]])
    assert_equal "TESTED", suite.fetch(:consumer_diagnostic).fetch("status")
    assert_equal 3, suite.fetch(:consumer_diagnostic).fetch("exit_code")
  end

  def test_built_gem_serves_json_rpc_over_stdio
    with_installed_rubyvow do |invoke, _gem_root|
      requests = [
        { "jsonrpc" => "2.0", "id" => 1, "method" => "initialize", "params" => {} },
        { "jsonrpc" => "2.0", "method" => "initialized", "params" => {} },
        { "jsonrpc" => "2.0", "id" => 2, "method" => "shutdown", "params" => {} },
        { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
      ]
      input = requests.map do |request|
        body = JSON.generate(request)
        "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
      end.join
      stdout, stderr, process = invoke.call("lsp", stdin: input)
      assert process.success?, stderr
      messages = parse_lsp_frames(stdout)
      initialized = messages.find { |message| message["id"] == 1 }
      shutdown = messages.find { |message| message["id"] == 2 }
      assert initialized, stdout
      assert_equal "RubyVow", initialized.dig("result", "serverInfo", "name")
      refute initialized.dig("result", "serverInfo").key?("version")
      assert shutdown, stdout
      assert_nil shutdown["result"]
    end
  end

  private

  def parse_lsp_frames(output)
    messages = []
    cursor = 0
    while (header = /Content-Length:\s*(\d+)/i.match(output, cursor))
      start = output.index("{", header.end(0))
      raise "LSP frame body missing" unless start
      depth = 0
      quoted = false
      escaped = false
      finish = nil
      (start...output.length).each do |index|
        character = output[index]
        if quoted
          if escaped
            escaped = false
          elsif character == "\\"
            escaped = true
          elsif character == '"'
            quoted = false
          end
        elsif character == '"'
          quoted = true
        elsif character == "{"
          depth += 1
        elsif character == "}"
          depth -= 1
          if depth.zero?
            finish = index + 1
            break
          end
        end
      end
      raise "unterminated LSP frame" unless finish
      body = output[start...finish]
      raise "LSP Content-Length mismatch" unless body.bytesize == Integer(header[1], 10)
      messages << JSON.parse(body)
      cursor = finish
    end
    messages
  end
end
