# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "stringio"
require "tmpdir"
require_relative "../../lib/rubyvow/lsp"
require_relative "../support/installed_rubyvow"

class NamedInstalledLspProtocolTest < Minitest::Test
  include InstalledRubyVow

  def test_unknown_request_returns_json_rpc_error_and_server_still_shuts_down
    with_installed_rubyvow do |invoke, _gem_root|
      stdout, stderr, process = invoke.call("lsp", stdin: stream([
        { "jsonrpc" => "2.0", "id" => 1, "method" => "rubyvow/not-a-method", "params" => {} },
        { "jsonrpc" => "2.0", "id" => 2, "method" => "shutdown", "params" => {} },
        { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
      ]))
      assert process.success?, stderr
      messages = parse_frames(stdout)
      error = messages.find { |message| message["id"] == 1 }.fetch("error")
      assert_equal(-32601, error.fetch("code"))
      assert_includes error.fetch("message"), "unsupported LSP method"
      assert_nil messages.find { |message| message["id"] == 2 }.fetch("result")
    end
  end

  def test_exit_without_shutdown_fails_and_malformed_frame_is_internal_error
    with_installed_rubyvow do |invoke, _gem_root|
      _stdout, stderr, process = invoke.call("lsp", stdin: stream([
        { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
      ]))
      assert_equal 1, process.exitstatus, stderr

      body = JSON.generate("jsonrpc" => "2.0", "id" => 3, "method" => "initialize", "params" => {})
      malformed = "Content-Length: #{body.bytesize + 1}\r\n\r\n#{body}"
      _malformed_out, _malformed_err, malformed_process = invoke.call("lsp", stdin: malformed)
      assert_equal 4, malformed_process.exitstatus
    end
  end

  def test_multibyte_frame_uses_utf8_byte_length
    output = StringIO.new(encoding: Encoding::BINARY)
    RubyVow::LSP.write_frame(output, Mutex.new, { "jsonrpc" => "2.0", "id" => 8, "result" => "日本語" })
    frame = output.string
    header, body = frame.split("\r\n\r\n", 2)
    assert_equal 1, header.scan(/Content-Length:/).length
    length = Integer(header[/Content-Length: (\d+)/, 1])
    assert_equal length, body.bytesize
    assert_equal "日本語", JSON.parse(body).fetch("result")
  end

  def test_invalid_params_returns_error_and_duplicate_length_is_rejected
    with_installed_rubyvow do |invoke, _gem_root|
      stdout, stderr, process = invoke.call("lsp", stdin: stream([
        { "jsonrpc" => "2.0", "id" => 5, "method" => "initialize", "params" => [] },
        { "jsonrpc" => "2.0", "id" => 6, "method" => "shutdown", "params" => {} },
        { "jsonrpc" => "2.0", "method" => "exit", "params" => {} }
      ]))
      assert process.success?, stderr
      messages = parse_frames(stdout)
      assert_equal(-32602, messages.find { |message| message["id"] == 5 }.dig("error", "code"))
      assert_nil messages.find { |message| message["id"] == 6 }.fetch("result")

      body = JSON.generate("jsonrpc" => "2.0", "id" => 7, "method" => "shutdown")
      malformed = "Content-Length: #{body.bytesize}\r\nContent-Length: #{body.bytesize}\r\n\r\n#{body}"
      _out, _err, malformed_process = invoke.call("lsp", stdin: malformed)
      assert_equal 4, malformed_process.exitstatus
    end
  end

  def test_null_lifecycle_params_and_legacy_utf8_charset_are_accepted
    with_installed_rubyvow do |invoke, _gem_root|
      messages = [
        { "jsonrpc" => "2.0", "id" => 10, "method" => "shutdown", "params" => nil },
        { "jsonrpc" => "2.0", "method" => "exit", "params" => nil }
      ]
      input = messages.map do |message|
        body = JSON.generate(message)
        "Content-Length: #{body.bytesize}\r\nContent-Type: application/vscode-jsonrpc; charset=utf8\r\n\r\n#{body}"
      end.join
      stdout, stderr, process = invoke.call("lsp", stdin: input)
      assert process.success?, stderr
      assert_equal [10], parse_frames(stdout).map { |message| message["id"] }
    end
  end

  private

  def stream(messages)
    messages.map do |message|
      body = JSON.generate(message)
      "Content-Length: #{body.bytesize}\r\n\r\n#{body}"
    end.join
  end

  def parse_frames(output)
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
