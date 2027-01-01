# frozen_string_literal: true
# encoding: UTF-8

require "minitest/autorun"
require "stringio"
require "tmpdir"
require "uri"
require "timeout"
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
    first = server.handle("textDocument/didOpen", "textDocument" => { "uri" => uri, "version" => 1, "text" => "# rubyvow: 1\n# 日本語😀\nverified def f(x: Integer) -> Integer\n  ensures result == x\n  x\nend\n" })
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

  def test_stdio_keeps_array_request_results_inside_json_rpc_responses
    server = RubyVow::LSP::Server.new(analyzer: ->(_path, _text) { {} })
    requests = [
      { "jsonrpc" => "2.0", "id" => 1, "method" => "initialize", "params" => { "rootUri" => "file:///tmp" } },
      { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => {
        "uri" => "file:///tmp/external.rbvs", "version" => 1,
        "text" => "module ExternalPolicy\n  def self.allowed?(user)\n    user\n  end\nend\n" } } },
      { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => {
        "uri" => "file:///tmp/app.rb", "version" => 1,
        "text" => "ExternalPolicy.allowed?(true)\n" } } },
      { "jsonrpc" => "2.0", "id" => 2, "method" => "textDocument/definition", "params" => {
        "textDocument" => { "uri" => "file:///tmp/app.rb" }, "position" => { "line" => 0, "character" => 15 } } },
      { "jsonrpc" => "2.0", "id" => 3, "method" => "textDocument/codeAction", "params" => {
        "textDocument" => { "uri" => "file:///tmp/app.rb" },
        "range" => { "start" => { "line" => 0, "character" => 0 }, "end" => { "line" => 0, "character" => 1 } },
        "context" => { "diagnostics" => [] } } },
      { "jsonrpc" => "2.0", "id" => 4, "method" => "shutdown", "params" => {} },
      { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
    ]
    input = StringIO.new(requests.map do |request|
      body = JSON.generate(request)
      "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
    end.join)
    output = StringIO.new

    assert_equal 0, RubyVow::LSP.run(input: input, output: output, server: server)
    messages = parse_lsp_frames(output.string)
    definition = messages.find { |message| message["id"] == 2 }
    assert_equal "file:///tmp/external.rbvs", definition.dig("result", 0, "uri")
    action = messages.find { |message| message["id"] == 3 }
    assert_equal "quickfix", action.dig("result", 0, "kind")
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
    source = "# rubyvow: 1\nverified def f() -> Integer\n  ensures result == 1\n  日本語😀 x = )\nend\n"
    result = server.handle("textDocument/didOpen", "textDocument" => { "uri" => uri, "version" => 1, "text" => source })
    syntax = result.dig("params", "diagnostics").find { |diagnostic| diagnostic["code"] == "RUBY_SYNTAX" }
    refute_nil syntax
    assert_equal 3, syntax.dig("range", "start", "line")
    assert_equal 10, syntax.dig("range", "start", "character")
    assert_equal 11, syntax.dig("range", "end", "character")
  end

  def test_hover_shows_contract_effect_counterexample_scope_and_expiry_reason
    report = {
      "schema" => 2, "status" => "UNKNOWN", "target" => ["Account#withdraw"],
      "contracts" => [{ "target" => "Account#withdraw", "ensures" => "result >= 0" }],
      "declared_effects" => { "writes" => ["accounts"] },
      "observed_effects" => { "writes" => ["accounts", "audit"] },
      "proof_scope" => "bounded arithmetic candidate", "expiry_reasons" => ["source digest changed"],
      "counterexample" => { "balance" => 10, "amount" => 20, "result" => -10 }, "errors" => []
    }
    server = RubyVow::LSP::Server.new(analyzer: ->(_path, _text) { report })
    uri = "file:///tmp/account.rbv"
    server.handle("textDocument/didOpen", "textDocument" => { "uri" => uri, "version" => 1, "text" => "class Account; end\n" })
    hover = server.handle("textDocument/hover", "textDocument" => { "uri" => uri }).dig("contents", "value")
    assert_includes hover, "Contracts:"
    assert_includes hover, "Effects:"
    assert_includes hover, "Counterexample:"
    assert_includes hover, "Proof scope:"
    assert_includes hover, "Expiry reasons:"
    assert_includes hover, "source digest changed"
  end

  def test_utf16_diagnostic_mapping_preserves_rb_rbv_and_rbvs_buffer_extensions
    source = "日本語😀 value\n"
    byte_column = "日本語😀 ".bytesize
    analyzer = lambda do |_path, _text|
      { "schema" => 2, "status" => "ERROR", "errors" => [{ "code" => "FIXTURE_POSITION", "line" => 1, "byte_column" => byte_column }] }
    end
    %w[rb rbv rbvs].each do |extension|
      server = RubyVow::LSP::Server.new(analyzer: analyzer)
      uri = "file:///tmp/source.#{extension}"
      result = server.handle("textDocument/didOpen", "textDocument" => { "uri" => uri, "version" => 1, "text" => source })
      diagnostic = result.dig("params", "diagnostics").find { |item| item["code"] == "FIXTURE_POSITION" }
      refute_nil diagnostic, extension
      assert_equal 6, diagnostic.dig("range", "start", "character"), extension
    end
  end

  def test_old_inflight_diagnostics_are_discarded_after_newer_version
    entered = Queue.new
    release = Queue.new
    analyzer = lambda do |_path, text|
      if text == "old"
        entered << true
        release.pop
      end
      { "schema" => 2, "status" => text == "old" ? "UNKNOWN" : "TESTED", "errors" => [] }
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

  def test_close_reopen_same_version_invalidates_pre_close_analysis
    entered = Queue.new
    release = Queue.new
    analyzer = lambda do |_path, text|
      if text == 'old'
        entered << true
        release.pop
      end
      { 'schema' => 2, 'status' => 'ERROR', 'errors' => [{ 'code' => text.upcase, 'line' => 1, 'byte_column' => 0 }] }
    end
    server = RubyVow::LSP::Server.new(analyzer: analyzer)
    uri = 'file:///tmp/reopen.rbv'
    old = Thread.new { server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => 'old' }) }
    entered.pop
    server.handle('textDocument/didClose', 'textDocument' => { 'uri' => uri })
    current = server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => 'new' })
    assert_equal 'NEW', current.dig('params', 'diagnostics', 0, 'code')
    release << true
    assert_nil old.value
    assert_equal 'new', server.send(:current_document, uri).fetch(:text)
  end

  def test_ranged_content_changes_apply_sequentially_in_utf16_and_reject_invalid_ranges
    server = RubyVow::LSP::Server.new(analyzer: ->(_path, text) { { 'schema' => 2, 'status' => 'ERROR', 'errors' => [{ 'code' => text, 'line' => 1, 'byte_column' => 0 }] } })
    uri = 'file:///tmp/ranged.rbv'
    server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => uri, 'version' => 1, 'text' => "a😀bc\ndef\n" })
    changed = server.handle('textDocument/didChange', { 'textDocument' => { 'uri' => uri, 'version' => 2 },
      'contentChanges' => [
        { 'range' => { 'start' => { 'line' => 0, 'character' => 1 }, 'end' => { 'line' => 0, 'character' => 3 } }, 'text' => 'X' },
        { 'range' => { 'start' => { 'line' => 1, 'character' => 0 }, 'end' => { 'line' => 1, 'character' => 3 } }, 'text' => 'ghi' }
      ] })
    assert_equal "aXbc\nghi\n", server.send(:current_document, uri).fetch(:text)
    assert_equal "aXbc\nghi\n", changed.dig('params', 'diagnostics', 0, 'code')
    invalid = server.handle('textDocument/didChange', { 'textDocument' => { 'uri' => uri, 'version' => 3 },
      'contentChanges' => [{ 'range' => { 'start' => { 'line' => 0, 'character' => 9 }, 'end' => { 'line' => 0, 'character' => 10 } }, 'text' => 'bad' }] })
    assert_nil invalid
    assert_equal 2, server.send(:current_document, uri).fetch(:version)
    assert_equal "aXbc\nghi\n", server.send(:current_document, uri).fetch(:text)
  end

  def test_unsaved_linked_source_marks_sidecar_analysis_stale
    Dir.mktmpdir('rubyvow-lsp-linked') do |root|
      source_path = File.join(root, 'source.rb')
      sidecar_path = File.join(root, 'source.rbvs')
      File.write(source_path, "def allowed?; true; end\n")
      File.write(sidecar_path, "spec Source#allowed?\n")
      server = RubyVow::LSP::Server.new(analyzer: ->(_path, _text) { { 'schema' => 2, 'status' => 'PROVED', 'errors' => [] } })
      server.handle('initialize', 'rootUri' => file_uri(root))
      server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => file_uri(source_path), 'version' => 1, 'text' => "def allowed?; false; end\n" })
      result = server.handle('textDocument/didOpen', 'textDocument' => { 'uri' => file_uri(sidecar_path), 'version' => 1, 'text' => File.read(sidecar_path) })
      assert_equal 'STALE', result.dig('params', 'diagnostics', 0, 'code')
      assert_includes result.dig('params', 'diagnostics', 0, 'message'), 'unsaved editor changes'
    end
  end

  def test_stdio_drops_stale_async_diagnostics_after_newer_buffer_version
    release_old = Queue.new
    analyzer = lambda do |_path, text|
      if text == "old"
        release_old.pop
        code = "STALE_BUFFER"
      else
        release_old << true
        code = "CURRENT_BUFFER"
      end
      { "schema" => 2, "status" => "ERROR", "errors" => [{ "code" => code, "line" => 1, "byte_column" => 0 }] }
    end
    server = RubyVow::LSP::Server.new(analyzer: analyzer)
    messages = [
      { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => { "uri" => "file:///tmp/race.rb", "version" => 1, "text" => "old" } } },
      { "jsonrpc" => "2.0", "method" => "textDocument/didChange", "params" => { "textDocument" => { "uri" => "file:///tmp/race.rb", "version" => 2 }, "contentChanges" => [{ "text" => "new" }] } },
      { "jsonrpc" => "2.0", "id" => 1, "method" => "shutdown", "params" => {} },
      { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
    ]
    input = StringIO.new(messages.map do |message|
      body = JSON.generate(message)
      "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
    end.join)
    output = StringIO.new
    assert_equal 0, RubyVow::LSP.run(input: input, output: output, server: server)
    assert_includes output.string, "CURRENT_BUFFER"
    refute_includes output.string, "STALE_BUFFER"
  end

  def test_stdio_immediate_close_suppresses_inflight_diagnostics_and_finishes
    entered = Queue.new
    release = Queue.new
    analyzer = lambda do |_path, text|
      entered << text
      release.pop
      { "schema" => 2, "status" => "ERROR", "errors" => [{ "code" => "AFTER_CLOSE", "line" => 1, "byte_column" => 0 }] }
    end
    server = RubyVow::LSP::Server.new(analyzer: analyzer)
    uri = "file:///tmp/close-race.rbv"
    requests = [
      { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => { "uri" => uri, "version" => 1, "text" => "blocked" } } },
      { "jsonrpc" => "2.0", "method" => "textDocument/didClose", "params" => { "textDocument" => { "uri" => uri } } },
      { "jsonrpc" => "2.0", "id" => 1, "method" => "shutdown", "params" => {} },
      { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
    ]
    input = StringIO.new(requests.map do |request|
      body = JSON.generate(request)
      "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
    end.join)
    output = StringIO.new
    run = Thread.new { RubyVow::LSP.run(input: input, output: output, server: server) }
    assert_equal "blocked", entered.pop
    Timeout.timeout(5) do
      until server.instance_variable_get(:@lock).synchronize { server.instance_variable_get(:@epochs)[uri] > 1 }
        Thread.pass
      end
    end
    release << true
    assert_equal 0, run.value
    messages = parse_lsp_frames(output.string)
    diagnostics = messages.select { |message| message["method"] == "textDocument/publishDiagnostics" }
    assert_equal 1, diagnostics.length
    assert_equal uri, diagnostics.first.dig("params", "uri")
    assert_empty diagnostics.first.dig("params", "diagnostics")
    assert messages.any? { |message| message["id"] == 1 }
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

  def test_installed_gem_editor_protocol_covers_unicode_sidecar_hover_actions_changes_and_shutdown
    with_installed_rubyvow do |invoke, _gem_root|
      Dir.mktmpdir("rubyvow-t38-protocol") do |root|
        contract_path = File.join(root, "external.rbvs")
        source_path = File.join(root, "app.rb")
        unicode_path = File.join(root, "unicode.rbv")
        repair_path = File.join(root, "repair.rb")
        File.write(contract_path, "module ExternalPolicy\n  def self.allowed?(user)\n    user\n  end\nend\n")
        source = "# 日本語😀\nExternalPolicy.allowed?(true)\n"
        unicode_source = "# rubyvow: 1\nverified def f() -> Integer\n  ensures result == 1\n  日本語😀 x = )\nend\n"
        broken_source = "def repaired\n  value = 1)\n  value\nend\n"
        repaired_source = "def repaired\n  value = 1\n  value\nend\n"
        source_uri = file_uri(source_path)
        contract_uri = file_uri(contract_path)
        unicode_uri = file_uri(unicode_path)
        repair_uri = file_uri(repair_path)
        requests = [
          { "jsonrpc" => "2.0", "id" => 1, "method" => "initialize", "params" => { "rootUri" => file_uri(root) } },
          { "jsonrpc" => "2.0", "method" => "initialized", "params" => {} },
          { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => { "uri" => contract_uri, "version" => 1, "text" => File.read(contract_path) } } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => { "uri" => source_uri, "version" => 1, "text" => source } } },
          { "jsonrpc" => "2.0", "id" => 2, "method" => "textDocument/hover", "params" => { "textDocument" => { "uri" => source_uri }, "position" => { "line" => 1, "character" => 15 } } },
          { "jsonrpc" => "2.0", "id" => 3, "method" => "textDocument/definition", "params" => { "textDocument" => { "uri" => source_uri }, "position" => { "line" => 1, "character" => 15 } } },
          { "jsonrpc" => "2.0", "id" => 4, "method" => "textDocument/codeAction", "params" => { "textDocument" => { "uri" => source_uri }, "range" => { "start" => { "line" => 1, "character" => 0 }, "end" => { "line" => 1, "character" => 24 } }, "context" => { "diagnostics" => [] } } },
          { "jsonrpc" => "2.0", "id" => 5, "method" => "workspace/executeCommand", "params" => { "command" => "rubyvow.inspectEvidence", "arguments" => [source_uri] } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => { "uri" => unicode_uri, "version" => 1, "text" => unicode_source } } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didChange", "params" => { "textDocument" => { "uri" => source_uri, "version" => 2 }, "contentChanges" => [{ "text" => source + "# current\n" }] } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didChange", "params" => { "textDocument" => { "uri" => source_uri, "version" => 1 }, "contentChanges" => [{ "text" => "stale text\n" }] } },
          { "jsonrpc" => "2.0", "id" => 8, "method" => "textDocument/hover", "params" => { "textDocument" => { "uri" => source_uri }, "position" => { "line" => 1, "character" => 15 } } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didClose", "params" => { "textDocument" => { "uri" => source_uri } } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didOpen", "params" => { "textDocument" => { "uri" => repair_uri, "version" => 1, "text" => broken_source } } },
          { "jsonrpc" => "2.0", "id" => 7, "method" => "textDocument/codeAction", "params" => { "textDocument" => { "uri" => repair_uri }, "range" => { "start" => { "line" => 1, "character" => 11 }, "end" => { "line" => 1, "character" => 12 } }, "context" => { "diagnostics" => [] } } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didChange", "params" => { "textDocument" => { "uri" => repair_uri, "version" => 2 }, "contentChanges" => [{ "text" => repaired_source }] } },
          { "jsonrpc" => "2.0", "id" => 9, "method" => "textDocument/hover", "params" => { "textDocument" => { "uri" => repair_uri }, "position" => { "line" => 1, "character" => 5 } } },
          { "jsonrpc" => "2.0", "method" => "textDocument/didClose", "params" => { "textDocument" => { "uri" => repair_uri } } },
          { "jsonrpc" => "2.0", "id" => 6, "method" => "shutdown", "params" => {} },
          { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
        ]
        input = requests.map do |request|
          body = JSON.generate(request)
          "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
        end.join
        stdout, stderr, process = invoke.call("lsp", stdin: input)
        assert process.success?, stderr
        messages = parse_lsp_frames(stdout)
        initialized = messages.find { |message| message["id"] == 1 }.fetch("result")
        assert_equal true, initialized.dig("capabilities", "hoverProvider")
        assert_equal true, initialized.dig("capabilities", "definitionProvider")
        hover = messages.find { |message| message["id"] == 2 }.dig("result", "contents", "value")
        assert_includes hover, "RubyVow status:"
        definition_response = messages.find { |message| message["id"] == 3 }
        refute_nil definition_response, messages.inspect
        refute_nil definition_response["result"], messages.inspect
        definition = definition_response.fetch("result").first
        assert_equal contract_uri, definition.fetch("uri")
        assert_equal 1, definition.dig("range", "start", "line")
        assert_equal 11, definition.dig("range", "start", "character")
        actions = messages.find { |message| message["id"] == 4 }.fetch("result")
        assert_equal "quickfix", actions.first.fetch("kind")
        refute actions.first.key?("edit"), "this build opens evidence review; it does not generate a source edit"
        inspection = messages.find { |message| message["id"] == 5 }.dig("result", "contents", "value")
        assert_includes inspection, "status"
        assert_includes messages.find { |message| message["id"] == 8 }.dig("result", "contents", "value"), "RubyVow status:"
        assert_includes messages.find { |message| message["id"] == 9 }.dig("result", "contents", "value"), "RubyVow status:"
        unicode_diagnostics = messages.find do |message|
          message["method"] == "textDocument/publishDiagnostics" && message.dig("params", "uri") == unicode_uri
        end.dig("params", "diagnostics")
        syntax = unicode_diagnostics.find { |diagnostic| diagnostic["code"] == "RUBY_SYNTAX" }
        refute_nil syntax
        assert_equal 3, syntax.dig("range", "start", "line")
        assert_equal 10, syntax.dig("range", "start", "character")
        source_diagnostics = messages.select do |message|
          message["method"] == "textDocument/publishDiagnostics" && message.dig("params", "uri") == source_uri
        end
        assert_equal 3, source_diagnostics.length, "open and newer change publish; stale change must not publish, close emits an empty diagnostic set"
        assert_empty source_diagnostics.last.dig("params", "diagnostics")
        repair_actions = messages.find { |message| message["id"] == 7 }.fetch("result")
        fix = repair_actions.find { |action| action["edit"] }
        refute_nil fix, repair_actions.inspect
        assert_equal "Remove unmatched closing parenthesis (rechecked)", fix.fetch("title")
        assert_equal true, fix.dig("data", "rechecked")
        assert_equal 0, fix.dig("data", "syntax_errors_remaining")
        edit = fix.dig("edit", "documentChanges", 0)
        assert_equal repair_uri, edit.dig("textDocument", "uri")
        assert_equal 1, edit.dig("textDocument", "version")
        assert_equal "", edit.dig("edits", 0, "newText")
        repair_diagnostics = messages.select do |message|
          message["method"] == "textDocument/publishDiagnostics" && message.dig("params", "uri") == repair_uri
        end
        assert_equal 3, repair_diagnostics.length
        assert repair_diagnostics.first.dig("params", "diagnostics").any? { |diagnostic| diagnostic["code"] == "RUBY_SYNTAX" }
        refute repair_diagnostics[1].dig("params", "diagnostics").any? { |diagnostic| diagnostic["code"] == "RUBY_SYNTAX" }
        assert_empty repair_diagnostics.last.dig("params", "diagnostics")
        shutdown = messages.find { |message| message["id"] == 6 }
        assert shutdown
        assert_nil shutdown["result"]
      end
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
