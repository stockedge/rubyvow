# frozen_string_literal: true

require "json"
require "tmpdir"
require "uri"
require "pathname"
require "thread"
require "digest"
require_relative "core"
require_relative "cli"
require_relative "consumers"

module RubyVow
  module LSP
    class Server
      LOCK_FILES = %w[Gemfile Gemfile.lock upstream.lock.json bootstrap.lock.json rubyvow.lock.json
                      .rubyvow/specs.lock.json .rubyvow/assumptions.json].freeze

      def initialize(analyzer: nil)
        @documents = {}
        @versions = {}
        @roots = []
        @lock = Mutex.new
        @analyzer = analyzer
      end

      def handle(method, params = {})
        case method
        when "initialize"
          root_uri = params["rootUri"] || params.dig("workspaceFolders", 0, "uri")
          @roots = [uri_to_path(root_uri)].compact
          { "capabilities" => { "textDocumentSync" => { "openClose" => true, "change" => 1 },
                                "hoverProvider" => true, "definitionProvider" => true,
                                "codeActionProvider" => true,
                                "workspace" => { "workspaceFolders" => { "supported" => true, "changeNotifications" => true } },
                                "executeCommandProvider" => { "commands" => ["rubyvow.inspectEvidence"] } },
            "serverInfo" => { "name" => "RubyVow" } }
        when "initialized", "exit", "$/cancelRequest"
          method == "exit" ? (@shutdown_requested ? :exit_success : :exit_failure) : nil
        when "shutdown"
          @documents.clear
          @versions.clear
          @shutdown_requested = true
          nil
        when "textDocument/didOpen"
          item = params.fetch("textDocument")
          publish(item.fetch("uri"), item.fetch("text"), item.fetch("version", 0))
        when "textDocument/didChange"
          item = params.fetch("textDocument")
          previous = @documents[item.fetch("uri")]
          return nil if previous && item.fetch("version", 0) <= previous.fetch(:version)
          changes = params.fetch("contentChanges")
          text = changes.last.fetch("text")
          publish(item.fetch("uri"), text, item.fetch("version", 0))
        when "textDocument/didClose"
          uri = params.fetch("textDocument").fetch("uri")
          @lock.synchronize do
            @documents.delete(uri)
            @versions.delete(uri)
          end
          { "method" => "textDocument/publishDiagnostics", "params" => { "uri" => uri, "diagnostics" => [] } }
        when "workspace/didChangeWatchedFiles", "workspace/didChangeConfiguration"
          refresh_open_documents
        when "textDocument/hover"
          doc = current_document(params.dig("textDocument", "uri"))
          return nil unless doc
          { "contents" => { "kind" => "markdown", "value" => hover_content(doc) } }
        when "textDocument/definition"
          current_document(params.dig("textDocument", "uri"))
          definition(params)
        when "textDocument/codeAction"
          document = current_document(params.dig("textDocument", "uri"))
          return [] unless document
          uri = params.dig("textDocument", "uri")
          actions = []
          repair = syntax_repair_action(uri, document)
          actions << repair if repair
          actions << { "title" => "Review contract evidence and counterexample",
             "kind" => "quickfix", "command" => { "title" => "Inspect RubyVow evidence and counterexample",
               "command" => "rubyvow.inspectEvidence", "arguments" => [uri] } }
          actions
        when "workspace/executeCommand"
          return nil unless params["command"] == "rubyvow.inspectEvidence"
          document = current_document(Array(params["arguments"]).first)
          return nil unless document
          { "contents" => { "kind" => "markdown", "value" => document.fetch(:inspection) } }
        else
          raise ArgumentError, "unsupported LSP method: #{method}"
        end
      end

      private

      def analyze(path, text, uri)
        return @analyzer.call(path, text) if @analyzer
        RubyVow::Core.check(path, source_path: linked_source_path(uri))
      end

      def linked_source_path(uri)
        source_path = uri_path(uri).to_s
        return nil unless source_path.end_with?('.rbvs')
        candidate = source_path.sub(/\.rbvs\z/, '.rb')
        return nil unless File.file?(candidate)
        absolute = File.realpath(candidate)
        roots = @roots.empty? ? [File.dirname(File.expand_path(source_path))] : @roots
        return nil unless roots.any? do |root|
          real_root = File.realpath(root)
          absolute == real_root || absolute.start_with?(real_root + File::SEPARATOR)
        rescue SystemCallError
          false
        end
        absolute
      rescue SystemCallError
        nil
      end

      def workspace_fingerprint(uri)
        roots = @roots.empty? ? [File.dirname(File.expand_path(uri_path(uri).to_s))] : @roots
        lockfiles = roots.map { |root| File.expand_path(root) }.uniq.sort.flat_map do |root|
          LOCK_FILES.map do |relative|
            path = File.join(root, relative)
            digest = File.file?(path) ? Digest::SHA256.file(path).hexdigest : nil
            { 'path' => relative, 'root' => root, 'digest' => digest }
          end
        end
        linked = linked_source_path(uri)
        source_dependency = linked && Digest::SHA256.file(linked).hexdigest
        material = {
          'checker_digest' => RubyVow::Core.checker_digest,
          'environment_digest' => RubyVow::Core.environment_digest,
          'lockfiles' => lockfiles,
          'linked_source_digest' => source_dependency
        }
        Digest::SHA256.hexdigest(JSON.generate(material))
      rescue StandardError
        nil
      end

      def current_document(uri)
        document = @lock.synchronize { @documents[uri] }
        return nil unless document
        return document if document[:status] == 'STALE'
        current = workspace_fingerprint(uri)
        return document if current && current == document[:freshness]
        @lock.synchronize do
          stored = @documents[uri]
          if stored && stored[:version] == document[:version] && stored[:status] != 'STALE'
            stale = stale_report('ANALYSIS_INPUTS_CHANGED', 'source dependencies, lockfiles, checker, or verification environment changed; reanalyze this document')
            stored[:status] = stale.fetch('status')
            stored[:message] = stale.fetch('errors').first.fetch('message')
            stored[:report] = stale
            stored[:diagnostics] = [stale_diagnostic(stored[:message])]
            stored[:inspection] = JSON.pretty_generate(stale)
          end
          @documents[uri]
        end
      end

      def refresh_open_documents
        uris = @lock.synchronize { @documents.keys.dup }
        prior = @lock.synchronize { @documents.transform_values { |document| document[:status] } }
        notifications = uris.filter_map do |uri|
          document = current_document(uri)
          next unless document && prior[uri] != 'STALE' && document[:status] == 'STALE'
          { 'method' => 'textDocument/publishDiagnostics',
            'params' => { 'uri' => uri, 'diagnostics' => document[:diagnostics] } }
        end
        notifications
      end

      def stale_report(code, message)
        { 'schema' => 3, 'status' => 'STALE', 'complete' => false,
          'reason_codes' => [code], 'errors' => [{ 'code' => code, 'message' => message }] }
      end

      def stale_diagnostic(message)
        { 'range' => { 'start' => { 'line' => 0, 'character' => 0 },
                       'end' => { 'line' => 0, 'character' => 1 } },
          'severity' => 2, 'source' => 'rubyvow', 'code' => 'STALE', 'message' => message }
      end

      def publish(uri, text, version)
        accepted = @lock.synchronize do
          current = @versions[uri]
          next false if current && version.to_i <= current
          @versions[uri] = version.to_i
          true
        end
        return nil unless accepted
        freshness_before = workspace_fingerprint(uri)
        status = "UNKNOWN"
        message = "analysis incomplete"
        diagnostics = []
        report = {}
        freshness_after = nil
        Dir.mktmpdir("rubyvow-lsp") do |dir|
          path = File.join(dir, File.extname(uri_path(uri).to_s).match?(/\.rb(?:v|vs)?\z/) ? File.basename(uri_path(uri)) : "buffer.rbv")
          File.binwrite(path, text)
          report = analyze(path, text, uri)
          coverage = RubyVow::Consumers.verify_source_report(path, report)
          report = coverage.fetch("report")
          freshness_after = workspace_fingerprint(uri)
          if freshness_before.nil? || freshness_after.nil? || freshness_before != freshness_after
            report = stale_report('ANALYSIS_INPUTS_CHANGED', 'source dependencies, lockfiles, checker, or verification environment changed during analysis')
            status = 'STALE'
            message = report.fetch('errors').first.fetch('message')
            diagnostics = [stale_diagnostic(message)]
            next
          end
          status = report[:status].to_s
          status = report["status"].to_s if status.empty?
          errors = report["errors"] || report[:errors]
          message = Array(errors).map { |error| error[:message] || error["message"] }.compact.join("; ")
          message = status if message.empty?
          diagnostics = Array(errors).filter_map do |error|
            line = error[:line] || error["line"]
            next unless line
            column = error[:byte_column] || error["byte_column"] || error[:column] || error["column"] || 0
            line_text = text.lines[[line.to_i - 1, 0].max].to_s.chomp
            character = self.class.utf16_column(line_text, column.to_i)
            { "range" => { "start" => { "line" => [line.to_i - 1, 0].max, "character" => character },
                           "end" => { "line" => [line.to_i - 1, 0].max, "character" => character + 1 } },
              "severity" => 1, "source" => "rubyvow", "code" => error[:code] || error["code"],
              "message" => error[:message] || error["message"] }
          end
          consumer = RubyVow::Consumers.diagnostic(status, message)
          unless %w[PROVED REFUTED ERROR].include?(status)
            diagnostics << { "range" => { "start" => { "line" => 0, "character" => 0 },
                                           "end" => { "line" => 0, "character" => 1 } },
              "severity" => consumer.fetch("severity") == "warning" ? 2 : 3,
              "source" => "rubyvow", "code" => status, "message" => message }
          end
        end
        current = @lock.synchronize do
          if @versions[uri] == version.to_i
            @documents[uri] = { text: text, version: version, status: status, message: message,
                                report: RubyVow::Consumers.stringify(report),
                                diagnostics: diagnostics,
                                freshness: freshness_after,
                                inspection: JSON.pretty_generate(RubyVow::Consumers.stringify(report)) }
            true
          else
            false
          end
        end
        return nil unless current
        { "method" => "textDocument/publishDiagnostics", "params" => { "uri" => uri, "diagnostics" => diagnostics } }
      end

      # Offer only a narrow syntax repair that is regenerated and rechecked
      # against the current buffer. Semantic counterexamples remain review
      # evidence and never produce a guessed program edit.
      def syntax_repair_action(uri, document)
        diagnostic = Array(document[:diagnostics]).find do |item|
          item["code"].to_s == "RUBY_SYNTAX" && item.dig("range", "start")
        end
        return nil unless diagnostic
        start = diagnostic.dig("range", "start")
        line_index = start.fetch("line").to_i
        character = start.fetch("character").to_i
        lines = document.fetch(:text).lines
        line = lines[line_index]
        return nil unless line
        byte_index = self.class.byte_index_for_utf16(line.chomp, character)
        line_content = line.chomp
        return nil unless line_content.byteslice(byte_index, 1) == ")"
        absolute_byte_index = lines.take(line_index).sum(&:bytesize) + byte_index
        old_text = document.fetch(:text)
        candidate = old_text.byteslice(0, absolute_byte_index) + old_text.byteslice(absolute_byte_index + 1..).to_s
        checked = recheck_buffer(uri, candidate)
        return nil unless checked
        {
          "title" => "Remove unmatched closing parenthesis (rechecked)",
          "kind" => "quickfix",
          "edit" => { "documentChanges" => [{
            "textDocument" => { "uri" => uri, "version" => document.fetch(:version).to_i },
            "edits" => [{
              "range" => { "start" => { "line" => line_index, "character" => character },
                           "end" => { "line" => line_index, "character" => character + 1 } },
              "newText" => ""
            }]
          }] },
          "data" => { "rechecked" => true, "syntax_errors_remaining" => 0,
                      "source_digest" => Digest::SHA256.hexdigest(old_text),
                      "candidate_digest" => Digest::SHA256.hexdigest(candidate),
                      "recheck_status" => checked.fetch("status") }
        }
      end

      def recheck_buffer(uri, text)
        report = nil
        coverage = nil
        freshness_before = workspace_fingerprint(uri)
        Dir.mktmpdir("rubyvow-lsp-fix") do |directory|
          name = File.basename(URI(uri).path.to_s)
          name = "buffer.rbv" unless name.match?(/\.(?:rb|rbv|rbvs)\z/)
          path = File.join(directory, name)
          File.binwrite(path, text)
          report = analyze(path, text, uri)
          coverage = RubyVow::Consumers.verify_source_report(path, report) if report.is_a?(Hash)
        end
        return nil unless report.is_a?(Hash)
        return nil unless coverage.fetch('valid') && freshness_before && freshness_before == workspace_fingerprint(uri)
        normalized = coverage.fetch('report')
        errors = Array(normalized["errors"])
        return nil if errors.any? { |error| error.is_a?(Hash) && error["code"].to_s == "RUBY_SYNTAX" }
        return nil if defined?(Prism) && !Prism.parse(text).success?
        { "status" => normalized["status"].to_s }
      rescue StandardError
        nil
      end

      def definition(params)
        uri = params.dig("textDocument", "uri")
        document = @documents[uri]
        return nil unless document
        position = params.fetch("position")
        lines = document.fetch(:text).lines
        line_index = position.fetch("line").to_i
        line = lines[line_index].to_s.chomp
        byte_index = self.class.byte_index_for_utf16(line, position.fetch("character").to_i)
        prefix = line.byteslice(0, byte_index).to_s.force_encoding(Encoding::UTF_8)
        suffix = line.byteslice(byte_index..).to_s.force_encoding(Encoding::UTF_8)
        name = suffix[/\A[\p{Alnum}_!?]+/] || prefix[/[\p{Alnum}_!?]+\z/]
        return nil unless name
        @documents.each do |other_uri, other|
          next if other_uri == uri
          other.fetch(:text).lines.each_with_index do |source_line, index|
            next unless source_line.match?(/\bdef\s+(?:self\.)?#{Regexp.escape(name)}(?=\s|\(|$)/)
            start = source_line.index(name) || 0
            start_character = self.class.utf16_column(source_line, start)
            return [{ "uri" => other_uri, "range" => { "start" => { "line" => index, "character" => start_character },
                                                        "end" => { "line" => index, "character" => start_character + name.encode("UTF-16LE").bytesize / 2 } } }]
          end
        end
        @roots.each do |root|
          next unless File.directory?(root)
          Dir.glob(File.join(root, "**", "*.{rb,rbv,rbvs}")).sort.each do |path|
            next unless File.file?(path)
            begin
              File.readlines(path, chomp: true).each_with_index do |source_line, index|
                next unless source_line.match?(/\b(?:def\s+(?:self\.)?#{Regexp.escape(name)}(?=\s|\(|$)|spec\s+[\w:]+[.#]#{Regexp.escape(name)}\b)/)
                start = source_line.index(name) || 0
                start_character = self.class.utf16_column(source_line, start)
                return [{ "uri" => path_to_uri(Pathname(path).realpath.to_s),
                          "range" => { "start" => { "line" => index, "character" => start_character },
                                       "end" => { "line" => index, "character" => start_character + name.encode("UTF-16LE").bytesize / 2 } } }]
              end
            rescue SystemCallError, EncodingError
              next
            end
          end
        end
        nil
      end

      def hover_content(document)
        report = document.fetch(:report, {})
        obligations = Array(report["obligations"] || report[:obligations])
        lines = ["RubyVow status: `#{document[:status]}`", "", document[:message].to_s]
        targets = report["target"] || report[:target]
        lines << "" << "Targets: `#{Array(targets).join(', ')}`" if targets
        contracts = report["contracts"] || report[:contracts] || report["contract"] || report[:contract]
        contracts ||= obligations.filter_map do |obligation|
          item = RubyVow::Consumers.stringify(obligation)
          { "id" => item["id"], "claim" => item["claim"] } if item["claim"]
        end
        lines << "" << "Contracts: `#{contracts.empty? ? 'not present' : JSON.generate(contracts)}`"
        effects = report["effects"] || report[:effects] || report["observed_effects"] || report[:observed_effects]
        declared_effects = report["declared_effects"] || report[:declared_effects]
        effect_details = effects || declared_effects ? JSON.generate({ declared: declared_effects, observed: effects }) : "not reported"
        lines << "" << "Effects: `#{effect_details}`"
        scopes = obligations.filter_map do |obligation|
          item = RubyVow::Consumers.stringify(obligation)
          item["scope"] || item["proof_scope"]
        end.uniq
        proof_scope = report["proof_scope"] || report[:proof_scope] || report["scope"] || report[:scope] || scopes
        lines << "" << "Proof scope: `#{proof_scope.nil? || proof_scope == [] ? 'not reported' : JSON.generate(proof_scope)}`"
        counterexample = report["counterexample"] || report[:counterexample] || obligations.filter_map do |obligation|
          RubyVow::Consumers.stringify(obligation)["counterexample"]
        end.first
        lines << "" << "Counterexample: `#{counterexample ? JSON.generate(counterexample) : 'none recorded'}`"
        expiry = report["expiry_reasons"] || report[:expiry_reasons] || report["stale_reasons"] || report[:stale_reasons]
        expiry ||= Array(report["reason_codes"] || report[:reason_codes]).select { |reason| reason.to_s.match?(/STALE|EXPIRED|DIGEST|INVALIDAT/i) }
        expiry_summary = if expiry
                           JSON.generate(expiry)
                         elsif report.key?("source_digest") || report.key?(:source_digest)
                           "none reported; freshness was not independently established"
                         else
                           "not reported; freshness metadata is absent"
                         end
        lines << "" << "Expiry reasons: `#{expiry_summary}`"
        obligations.each do |obligation|
          item = RubyVow::Consumers.stringify(obligation)
          lines << "" << "**#{item['id']}** — `#{item['status']}`" << "Claim: `#{item['claim']}`" if item["id"]
          lines << "Scope: `#{item['scope']}`; basis: `#{item['basis']}`" if item["scope"] || item["basis"]
          lines << "Assumptions: #{Array(item['assumptions']).map { |entry| "`#{entry}`" }.join(', ')}" unless Array(item["assumptions"]).empty?
          lines << "Reason: #{Array(item['reason_codes']).join(', ')}" unless Array(item["reason_codes"]).empty?
          lines << "Counterexample: `#{JSON.generate(item['counterexample'])}`" if item["counterexample"]
        end
        errors = report["errors"] || report[:errors]
        lines << "" << "Errors: #{Array(errors).map { |error| error[:code] || error['code'] }.compact.join(', ')}" unless Array(errors).empty?
        lines.join("\n")
      end

      def uri_to_path(uri)
        return nil unless uri
        parsed = URI.parse(uri)
        return nil unless parsed.scheme == "file"
        path = URI::DEFAULT_PARSER.unescape(parsed.path.to_s)
        path = path.delete_prefix("/") if path.match?(/\A\/[A-Za-z]:\//)
        path.tr("/", File::SEPARATOR)
      rescue URI::InvalidURIError
        nil
      end

      def uri_path(uri)
        return nil unless uri
        raw = uri.to_s.sub(/\Afile:\/\/[^\/]*/, "")
        URI::DEFAULT_PARSER.unescape(raw)
      end

      def path_to_uri(path)
        normalized = path.to_s.tr("\\", "/")
        URI::File.build(path: normalized.start_with?("/") ? normalized : "/#{normalized}").to_s
      end

      def self.utf16_column(line, byte_column)
        prefix = line.to_s.b.byteslice(0, [byte_column.to_i, line.to_s.bytesize].min).to_s.force_encoding(Encoding::UTF_8)
        prefix.scrub.encode("UTF-16LE").bytesize / 2
      end

      def self.byte_index_for_utf16(line, character)
        text = line.to_s
        used = 0
        byte_index = 0
        text.each_char do |char|
          width = char.encode("UTF-16LE").bytesize / 2
          return byte_index if used + width > character
          used += width
          byte_index += char.bytesize
          return byte_index if used >= character
        end
        text.bytesize
      end
    end

    def self.run(input: $stdin, output: $stdout, server: Server.new)
      exit_code = 0
      output_lock = Mutex.new
      workers = []
      loop do
        header = input.gets
        break unless header
        next unless header.downcase.start_with?("content-length:")
        length = Integer(header.split(":", 2).last.strip, 10)
        raise ArgumentError, "invalid Content-Length" if length.negative?
        input.gets until (line = input.gets) && line.strip.empty?
        body = input.read(length)
        raise ArgumentError, "truncated JSON-RPC frame" unless body && body.bytesize == length
        request = JSON.parse(body)
        begin
          if request.fetch("method") == "shutdown"
            workers.each(&:join)
            workers.clear
          end
          if %w[textDocument/hover textDocument/definition textDocument/codeAction workspace/executeCommand workspace/didChangeWatchedFiles workspace/didChangeConfiguration].include?(request.fetch("method"))
            workers.each(&:join)
            workers.clear
          end
          if %w[textDocument/didOpen textDocument/didChange].include?(request.fetch("method"))
            workers << Thread.new(request) do |notification_request|
              notification = server.handle(notification_request.fetch("method"), notification_request["params"] || {})
              write_frame(output, output_lock, notification) if notification
            end
            next
          end
          result = server.handle(request.fetch("method"), request["params"] || {})
          # Arrays returned for a request (definition/codeAction) are the
          # request's JSON-RPC result. Only notification handlers use an array
          # to publish several independent notifications.
          if result.is_a?(Array) && !request.key?("id")
            result.each { |notification| write_frame(output, output_lock, notification) }
            next
          end
          if result == :exit_success || result == :exit_failure
            exit_code = result == :exit_success ? 0 : 1
            break
          end
          response = if result.is_a?(Hash) && result["method"]
                       result.merge("jsonrpc" => "2.0")
                     elsif request.key?("id")
                       { "jsonrpc" => "2.0", "id" => request["id"], "result" => result }
                     end
        rescue ArgumentError => error
          response = { "jsonrpc" => "2.0", "id" => request["id"],
                       "error" => { "code" => -32601, "message" => error.message } } if request.key?("id")
        end
        next unless response
        write_frame(output, output_lock, response)
      end
      workers.each(&:join)
      exit_code
    rescue StandardError
      4
    end

    def self.write_frame(output, lock, message)
      body = JSON.generate(message)
      lock.synchronize do
        output.write("Content-Length: #{body.bytesize}\r\n\r\n#{body}")
        output.flush
      end
    end
  end
end
