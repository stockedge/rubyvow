# frozen_string_literal: true

require "json"
require "tmpdir"
require "uri"
require "pathname"
require "thread"
require "digest"
require "ripper"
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
        @epochs = Hash.new(0)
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
          @lock.synchronize do
            @epochs.keys.each { |uri| @epochs[uri] += 1 }
            @documents.clear
            @versions.clear
          end
          @shutdown_requested = true
          nil
        when "textDocument/didOpen"
          reservation = reserve_notification(method, params)
          publish_reserved(reservation) if reservation
        when "textDocument/didChange"
          reservation = reserve_notification(method, params)
          publish_reserved(reservation) if reservation
        when "textDocument/didClose"
          uri = params.fetch("textDocument").fetch("uri")
          @lock.synchronize do
            @epochs[uri] += 1
            @documents.delete(uri)
            @versions[uri] = Float::INFINITY
          end
          { "method" => "textDocument/publishDiagnostics", "params" => { "uri" => uri, "diagnostics" => [] } }
        when "workspace/didChangeWatchedFiles", "workspace/didChangeConfiguration"
          refresh_open_documents
        when "textDocument/hover"
          doc = current_document(params.dig("textDocument", "uri"))
          return nil unless doc
          { "contents" => { "kind" => "markdown", "value" => hover_content(doc, params['position']) } }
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

      # Reserve document state on the input thread before analysis is queued.
      # The returned generation prevents work from an older open/change from
      # committing after a close, reopen, or newer change.
      def reserve_notification(method, params)
        item = params.fetch('textDocument')
        uri = item.fetch('uri')
        version = item.fetch('version', 0).to_i
        reservation = if method == 'textDocument/didOpen'
                        { text: item.fetch('text'), epoch: reserve_open(uri, item.fetch('text'), version) }
                      elsif method == 'textDocument/didChange'
                        reserve_change(uri, version, params.fetch('contentChanges'))
                      end
        return nil unless reservation
        reservation.merge(uri: uri, version: version)
      rescue KeyError, TypeError, ArgumentError
        nil
      end

      def publish_reserved(reservation)
        notification = publish(reservation.fetch(:uri), reservation.fetch(:text), reservation.fetch(:version), reservation.fetch(:epoch))
        return nil unless notification
        delivered = @lock.synchronize do
          next false unless @epochs[reservation.fetch(:uri)] == reservation.fetch(:epoch)
          yield notification if block_given?
          true
        end
        notification if delivered
      end

      private

      def analyze(path, text, uri)
        return @analyzer.call(path, text) if @analyzer
        RubyVow::Core.check(path, source_path: linked_source_path(uri))
      end

      def linked_source_path(uri)
        source_path = uri_to_path(uri).to_s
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
        linked_buffer = if linked
                          @lock.synchronize do
                            @documents.find do |document_uri, _document|
                              begin
                                File.expand_path(uri_to_path(document_uri).to_s) == File.expand_path(linked)
                              rescue StandardError
                                false
                              end
                            end&.last
                          end
                        end
        material = {
          'checker_digest' => RubyVow::Core.checker_digest,
          'environment_digest' => RubyVow::Core.environment_digest,
          'lockfiles' => lockfiles,
          'linked_source_digest' => source_dependency,
          'linked_open_buffer_digest' => linked_buffer && Digest::SHA256.hexdigest(linked_buffer.fetch(:text).to_s)
        }
        Digest::SHA256.hexdigest(JSON.generate(material))
      rescue StandardError
        nil
      end

      def linked_source_unsaved?(uri)
        linked = linked_source_path(uri)
        return false unless linked
        open_source = @lock.synchronize do
          @documents.find do |document_uri, _document|
            begin
              File.expand_path(uri_to_path(document_uri).to_s) == File.expand_path(linked)
            rescue StandardError
              false
            end
          end&.last
        end
        open_source && File.binread(linked) != open_source.fetch(:text).to_s
      rescue StandardError
        false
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

      def reserve_open(uri, text, version)
        @lock.synchronize do
          @epochs[uri] += 1
          @versions[uri] = version
          @documents[uri] = { text: text, version: version, status: 'ANALYZING' }
          @epochs[uri]
        end
      end

      def reserve_change(uri, version, changes)
        @lock.synchronize do
          previous = @documents[uri]
          next nil unless previous && version > previous.fetch(:version).to_i
          text = apply_content_changes(previous.fetch(:text), changes)
          next nil unless text
          @epochs[uri] += 1
          @versions[uri] = version
          @documents[uri] = { text: text, version: version, status: 'ANALYZING' }
          { text: text, epoch: @epochs[uri] }
        end
      rescue KeyError, TypeError, ArgumentError, EncodingError
        nil
      end

      def apply_content_changes(original, changes)
        raise ArgumentError, 'contentChanges must be a nonempty array' unless changes.is_a?(Array) && !changes.empty?
        text = original.dup
        changes.each do |change|
          raise ArgumentError, 'content change must be an object' unless change.is_a?(Hash)
          replacement = change.fetch('text')
          raise ArgumentError, 'content change text must be a string' unless replacement.is_a?(String)
          if change.key?('range')
            range = change.fetch('range')
            start_byte = position_byte_offset(text, range.fetch('start'))
            end_byte = position_byte_offset(text, range.fetch('end'))
            raise ArgumentError, 'invalid content change range' unless start_byte && end_byte && start_byte <= end_byte
            text = text.byteslice(0, start_byte).to_s + replacement + text.byteslice(end_byte..).to_s
          else
            text = replacement.dup
          end
        end
        text
      end

      def position_byte_offset(text, position)
        return nil unless position.is_a?(Hash)
        line_number = Integer(position.fetch('line'))
        character = Integer(position.fetch('character'))
        return nil if line_number.negative? || character.negative?
        line_start = 0
        line = 0
        while line < line_number
          newline = text.b.index("\n".b, line_start)
          return nil unless newline
          line_start = newline + 1
          line += 1
        end
        newline = text.b.index("\n".b, line_start)
        line_end = newline || text.bytesize
        content_end = line_end
        content_end -= 1 if content_end > line_start && text.getbyte(content_end - 1) == 13
        content = text.byteslice(line_start...content_end).to_s.force_encoding(Encoding::UTF_8)
        return nil unless content.valid_encoding?
        used = 0
        offset = 0
        content.each_char do |char|
          return line_start + offset if used == character
          used += char.encode('UTF-16LE').bytesize / 2
          offset += char.bytesize
          return nil if used > character
        end
        return line_start + offset if used == character
        nil
      end

      def publish(uri, text, version, epoch)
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
          if linked_source_unsaved?(uri)
            report = stale_report('ANALYSIS_INPUTS_CHANGED', 'linked source has unsaved editor changes; save it before analyzing this contract')
            status = 'STALE'
            message = report.fetch('errors').first.fetch('message')
            diagnostics = [stale_diagnostic(message)]
            next
          elsif freshness_before.nil? || freshness_after.nil? || freshness_before != freshness_after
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
        @lock.synchronize do
          if @epochs[uri] == epoch && @versions[uri] == version.to_i
            @documents[uri] = { text: text, version: version, status: status, message: message,
                                report: RubyVow::Consumers.stringify(report),
                                diagnostics: diagnostics,
                                freshness: freshness_after,
                                inspection: JSON.pretty_generate(RubyVow::Consumers.stringify(report)) }
            { "method" => "textDocument/publishDiagnostics", "params" => { "uri" => uri, "diagnostics" => diagnostics } }
          else
            nil
          end
        end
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
        return nil unless freshness_before && freshness_before == workspace_fingerprint(uri)
        normalized = if coverage && coverage.fetch('valid')
                       coverage.fetch('report')
                     else
                       # A plain Ruby file has no RubyVow target to verify. Its
                       # syntax repair can still be checked by the parser, but
                       # only when Core reports precisely that expected case.
                       # Any other coverage failure remains fail-closed.
                       no_target = report[:errors] || report['errors']
                       return nil unless Array(no_target).length == 1 &&
                         (no_target.first[:code] || no_target.first['code']).to_s == 'NO_VERIFIED_TARGET' &&
                         Array(report[:obligations] || report['obligations']).empty?
                       RubyVow::Consumers.stringify(report)
                     end
        errors = Array(normalized["errors"])
        return nil if errors.any? { |error| error.is_a?(Hash) && error["code"].to_s == "RUBY_SYNTAX" }
        return nil if defined?(Prism) && !Prism.parse(text).success?
        { "status" => normalized["status"].to_s }
      rescue StandardError
        nil
      end

      def definition(params)
        uri = params.dig("textDocument", "uri")
        document = @lock.synchronize { @documents[uri] }
        return nil unless document
        selected = token_at(document.fetch(:text), params.fetch("position"))
        return nil unless selected
        name = selected.fetch(:text)
        receiver = selected[:receiver]
        # Open buffers are authoritative, including this document and unsaved
        # sidecars. Disk is only a fallback for paths not currently open.
        sources = @lock.synchronize { @documents.map { |doc_uri, doc| [doc_uri, doc.fetch(:text)] } }
        source_paths = sources.filter_map { |doc_uri, _| canonical_path(uri_path(doc_uri)) }
        @roots.each do |root|
          next unless File.directory?(root)
          Dir.glob(File.join(root, "**", "*.{rb,rbv,rbvs}")).sort.each do |path|
            next unless File.file?(path)
            real_path = canonical_path(path)
            next unless real_path && inside_roots?(real_path)
            file_uri = path_to_uri(real_path)
            next if source_paths.include?(real_path)
            begin
              sources << [file_uri, File.binread(path).force_encoding(Encoding::UTF_8)]
            rescue SystemCallError
              next
            end
          end
        end
        candidates = sources.flat_map { |source_uri, text| definition_sites(source_uri, text, name, receiver) }
        location = candidates.compact.min_by { |site| site[:rank] }&.fetch(:location)
        location ? [location] : nil
      end

      # Ripper supplies lexical tokens without loading or running workspace code.
      # That excludes identifiers in comments and strings and preserves Ruby's
      # punctuation-bearing method names.
      def token_at(text, position)
        line_no = position.fetch("line").to_i
        lines = text.lines
        line = lines[line_no]
        return nil unless line
        byte = self.class.byte_index_for_utf16(line.chomp, position.fetch("character").to_i)
        tokens = Ripper.lex(text)
        row = tokens.select { |(loc, type, _value, _state)| loc[0] == line_no + 1 && %i[on_ident on_const on_op].include?(type) }
        token = row.find do |(loc, _type, value, _state)|
          start = loc[1]
          finish = start + value.bytesize
          value.match?(/\A[\p{Alnum}_!?=]+\z/u) && byte >= start && byte < finish
        end
        return nil unless token
        prefix = line.byteslice(0, token[0][1]).to_s.force_encoding(Encoding::UTF_8)
        receiver = prefix[/([\p{Alnum}_:]+)(?:\.|#|::)\s*\z/u, 1]
        { text: token[2], line: line_no, byte: token[0][1], receiver: receiver }
      rescue EncodingError, ArgumentError
        nil
      end

      def definition_sites(uri, text, name, receiver = nil)
        tokens = Ripper.lex(text)
        sites = []
        tokens.each_with_index do |token, index|
          loc, type, value = token
          if type == :on_kw && value == "def"
            cursor = index + 1
            cursor += 1 while tokens[cursor] && tokens[cursor][1] == :on_sp
            if tokens[cursor] && tokens[cursor][2] == "self"
              cursor += 1
              cursor += 1 while tokens[cursor] && tokens[cursor][1] == :on_sp
              cursor += 1 if tokens[cursor] && tokens[cursor][1] == :on_period
              cursor += 1 while tokens[cursor] && tokens[cursor][1] == :on_sp
            end
            method = tokens[cursor]
            sites << make_site(uri, method[0], method[2], text, 0) if method && method[2] == name && %i[on_ident on_op on_const].include?(method[1])
          elsif type == :on_ident && value == "spec"
            source_line = text.lines[loc[0] - 1].to_s.chomp
            if (match = source_line.match(/\bspec\s+([\p{Alnum}_:]+)[.#]#{Regexp.escape(name)}(?=\s|\z)/u)) && (!receiver || match[1] == receiver)
              method_byte = source_line[0...(match.begin(0) + match[0].rindex(name))].to_s.bytesize
              sites << make_site(uri, [loc[0], method_byte], name, text, 1)
            end
          end
        end
        sites
      rescue EncodingError, ArgumentError
        []
      end

      def make_site(uri, location, name, text, rank)
        return nil unless name
        line_no, byte = location
        line = text.lines[line_no - 1].to_s.chomp
        char = self.class.utf16_column(line, byte)
        { rank: rank, location: { "uri" => uri, "range" => { "start" => { "line" => line_no - 1, "character" => char },
          "end" => { "line" => line_no - 1, "character" => char + name.encode("UTF-16LE").bytesize / 2 } } } }
      end

      def canonical_path(path)
        File.realpath(path) if path
      rescue SystemCallError
        nil
      end

      def inside_roots?(path)
        roots = @roots.empty? ? [File.dirname(path)] : @roots
        roots.any? do |root|
          real_root = canonical_path(root)
          real_root && (path == real_root || path.start_with?(real_root + File::SEPARATOR))
        end
      end

      def hover_content(document, position = nil)
        report = document.fetch(:report, {})
        selected = position && token_at(document.fetch(:text), position)
        method_name = selected && selected.fetch(:text)
        receiver = selected && selected[:receiver]
        obligations = Array(report["obligations"] || report[:obligations]).map { |item| RubyVow::Consumers.stringify(item) }
        named = lambda do |item|
          subject = item["target"] || item["method"] || item["name"] || item["id"]
          matches_name = subject.to_s.match?(/(?:#|\.|::)#{Regexp.escape(method_name)}(?:\z|[(:])/) || subject.to_s == method_name
          matches_name && (!receiver || subject.to_s.include?(receiver))
        end
        obligations = obligations.select { |item| named.call(item) } if method_name
        lines = method_name ? ["RubyVow method: `#{method_name}`", "", "RubyVow status: `#{document[:status]}`"] : ["RubyVow status: `#{document[:status]}`", "", document[:message].to_s]
        contracts = report["contracts"] || report[:contracts] || report["contract"] || report[:contract]
        contracts = contracts.is_a?(Array) ? contracts : (contracts.nil? ? nil : [contracts])
        contracts = contracts.select { |entry| named.call(RubyVow::Consumers.stringify(entry)) } if contracts && method_name
        contracts ||= obligations.filter_map { |item| { "id" => item["id"], "claim" => item["claim"] } if item["claim"] }
        lines << "" << "Contracts: `#{contracts.empty? ? 'not present for this method' : JSON.generate(contracts)}`"
        effects = report["effects"] || report[:effects] || report["observed_effects"] || report[:observed_effects]
        declared_effects = report["declared_effects"] || report[:declared_effects]
        effect_details = obligations.filter_map { |item| item["effects"] || item["declared_effects"] || item["observed_effects"] }.first
        effect_details ||= JSON.generate({ declared: declared_effects, observed: effects }) if !method_name && (effects || declared_effects)
        effect_details ||= "not reported for this method" if method_name && (effects || declared_effects)
        effect_details ||= "not reported"
        lines << "" << "Effects: `#{effect_details}`"
        scopes = obligations.filter_map { |item| item["scope"] || item["proof_scope"] }.uniq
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
      input.binmode if input.respond_to?(:binmode)
      output.binmode if output.respond_to?(:binmode)
      loop do
        frame = read_frame(input)
        break unless frame
        request = JSON.parse(frame.force_encoding(Encoding::UTF_8))
        response = nil
        unless request.is_a?(Hash) && request["jsonrpc"] == "2.0" && request["method"].is_a?(String) &&
               (!request.key?("id") || request["id"].nil? || request["id"].is_a?(String) || request["id"].is_a?(Integer))
          response = { "jsonrpc" => "2.0", "id" => request.is_a?(Hash) ? request["id"] : nil,
                       "error" => { "code" => -32600, "message" => "Invalid Request" } }
          write_frame(output, output_lock, response)
          next
        end
        nullable_params = %w[shutdown exit initialized].include?(request["method"])
        if request.key?("params") && !request["params"].is_a?(Hash) && !(nullable_params && request["params"].nil?)
          response = { "jsonrpc" => "2.0", "id" => request["id"],
                       "error" => { "code" => -32602, "message" => "Invalid params" } } if request.key?("id")
          write_frame(output, output_lock, response) if response
          next
        end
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
            reservation = server.reserve_notification(request.fetch("method"), request["params"] || {})
            next unless reservation
            workers << Thread.new(reservation) do |reserved|
              begin
                server.publish_reserved(reserved) do |notification|
                  write_frame(output, output_lock, notification.merge("jsonrpc" => "2.0"))
                end
              rescue StandardError
                # Notifications have no request id, so worker failures have no response frame.
              end
            end
            next
          end
          result = server.handle(request.fetch("method"), request["params"] || {})
          # Arrays returned for a request (definition/codeAction) are the
          # request's JSON-RPC result. Only notification handlers use an array
          # to publish several independent notifications.
          if result.is_a?(Array) && !request.key?("id")
            result.each { |notification| write_frame(output, output_lock, notification.merge("jsonrpc" => "2.0")) }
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
          if request.key?("id")
            code = error.message.start_with?("unsupported LSP method:") ? -32601 : -32602
            response = { "jsonrpc" => "2.0", "id" => request["id"],
                         "error" => { "code" => code, "message" => error.message } }
          end
        rescue KeyError, TypeError
          response = { "jsonrpc" => "2.0", "id" => request["id"],
                       "error" => { "code" => -32602, "message" => "Invalid params" } } if request.key?("id")
        rescue StandardError
          response = { "jsonrpc" => "2.0", "id" => request["id"],
                       "error" => { "code" => -32603, "message" => "Internal error" } } if request.key?("id")
        end
        next unless response
        write_frame(output, output_lock, response)
      end
      workers.each(&:join)
      exit_code
    rescue StandardError
      4
    end

    def self.read_frame(input)
      headers = {}
      first = true
      loop do
        line = input.gets
        return nil if first && line.nil?
        raise ArgumentError, "truncated JSON-RPC headers" unless line
        first = false
        line = line.b
        break if line == "\r\n" || line == "\n"
        raise ArgumentError, "malformed JSON-RPC header" unless line.end_with?("\n") && line.include?(":")
        name, value = line.sub(/\r?\n\z/n, "").split(":", 2)
        key = name.downcase
        raise ArgumentError, "duplicate JSON-RPC header: #{name}" if headers.key?(key)
        headers[key] = value.strip
      end
      raw_length = headers["content-length"]
      raise ArgumentError, "missing Content-Length" unless raw_length && raw_length.match?(/\A\d+\z/)
      length = Integer(raw_length, 10)
      raise ArgumentError, "invalid Content-Length" if length.negative?
      if (content_type = headers["content-type"]) && !content_type.match?(/\Aapplication\/vscode-jsonrpc(?:\s*;\s*charset=utf-?8)?\z/i)
        raise ArgumentError, "unsupported Content-Type"
      end
      body = input.read(length)
      raise ArgumentError, "truncated JSON-RPC frame" unless body && body.bytesize == length
      body.b
    end

    def self.write_frame(output, lock, message)
      body = JSON.generate(message).encode(Encoding::UTF_8).b
      lock.synchronize do
        output.write("Content-Length: #{body.bytesize}\r\n\r\n".b + body)
        output.flush
      end
    end
  end
end
