# frozen_string_literal: true

require "json"
require "digest"
require "fileutils"
require "pathname"
require "prism"
require_relative "frontend/source"

module RubyVow
  module Build
    module_function

    def build(inputs:, output:)
      raise ArgumentError, "build needs at least one source file" if inputs.empty?
      destination = File.expand_path(output)
      raise ArgumentError, "build output already exists" if File.exist?(destination) || File.symlink?(destination)
      parent = File.dirname(destination)
      raise ArgumentError, "build output parent must exist" unless File.directory?(parent)

      records = inputs.map { |path| input_record(path) }
      paths = records.map { |entry| entry.fetch(:relative_output) }
      path_keys = paths.map(&:downcase)
      raise ArgumentError, "build output paths collide" unless path_keys.uniq.length == path_keys.length
      raise ArgumentError, "build output path collides with rubyvow-map.json" if paths.include?("rubyvow-map.json")
      raise ArgumentError, "build output collides with an input" if records.any? { |entry| File.expand_path(entry.fetch(:relative_output), destination) == entry.fetch(:source_path) }
      declared = Hash.new { |hash, name| hash[name] = [] }
      records.each do |entry|
        bytes, = erase(entry.fetch(:source_path), entry.fetch(:bytes), entry.fetch(:relative_output))
        parsed = Prism.parse(bytes)
        class_names(parsed.value).each do |name, line|
          declared[name] << { source: entry.fetch(:source_label), line: line }
        end
      end
      duplicate = declared.find { |_name, locations| locations.map { |location| location.fetch(:source) }.uniq.length > 1 }
      if duplicate
        places = duplicate.last.map { |location| "#{location.fetch(:source)}:#{location.fetch(:line)}" }.uniq.sort
        raise ArgumentError, "constant #{duplicate.first} would be loaded from multiple inputs (#{places.join(', ')})"
      end

      stage = "#{destination}.stage-#{Process.pid}-#{Thread.current.object_id}"
      raise ArgumentError, "build stage already exists" if File.exist?(stage)
      FileUtils.mkdir(stage)
      begin
        maps = []
        records.sort_by { |entry| entry.fetch(:relative_output) }.each do |entry|
          bytes, line_map, diagnostics = erase(entry.fetch(:source_path), entry.fetch(:bytes), entry.fetch(:relative_output))
          target = File.join(stage, entry.fetch(:relative_output))
          FileUtils.mkdir_p(File.dirname(target))
          File.binwrite(target, bytes)
          maps << { "source" => entry.fetch(:source_label), "source_digest" => entry.fetch(:digest),
                    "output" => entry.fetch(:relative_output), "output_digest" => Digest::SHA256.hexdigest(bytes),
                    "line_map" => line_map, "diagnostics" => diagnostics }
        end
        map_path = File.join(stage, "rubyvow-map.json")
        File.binwrite(map_path, JSON.pretty_generate({ "schema" => 1, "files" => maps }) + "\n")
        File.rename(stage, destination)
      rescue StandardError
        FileUtils.rm_rf(stage) if File.exist?(stage)
        raise
      end
      { schema: 1, status: "BUILT", command: "build", output: destination,
        files: records.length, map: File.join(destination, "rubyvow-map.json"), verified: false }
    end

    def input_record(path)
      source_path = File.realpath(path)
      raise ArgumentError, "build input is not a regular file" unless File.file?(source_path)
      bytes = File.binread(source_path)
      extension = File.extname(source_path)
      raise ArgumentError, "build accepts .rb or .rbv sources" unless %w[.rb .rbv].include?(extension)
      relative = File.basename(source_path).sub(/\.rbv\z/, ".rb")
      { source_path: source_path, source_label: File.basename(source_path), bytes: bytes,
        digest: Digest::SHA256.hexdigest(bytes), relative_output: relative }
    end

    def erase(path, bytes, output_path, rewrite_unchecked: true)
      extension = File.extname(path)
      return [bytes, identity_line_map(bytes), location_diagnostic(bytes, identity_line_map(bytes))] if extension == ".rb"
      source = bytes.dup.force_encoding(Encoding::UTF_8)
      raise ArgumentError, "#{File.basename(path)} is not valid UTF-8" unless source.valid_encoding?

      marker = Frontend::Source.version_marker(source)
      unless marker
        parsed = Prism.parse(source)
        unless parsed.success?
          frontend = Frontend::Source.new(path, source).parse
          first = frontend.errors.first
          detail = first ? "#{first[:code]} at #{first[:line]}:#{first[:column]}: #{first[:message]}" : parsed.errors.first.message
          raise ArgumentError, detail
        end
        line_map = identity_line_map(bytes)
        return [bytes, line_map, location_diagnostic(source, line_map)]
      end
      dialect = marker.fetch(:version)
      unless Frontend::Source::DIALECTS.include?(dialect)
        raise ArgumentError, "Unsupported RubyVow dialect #{dialect} at line #{marker.fetch(:line)}"
      end
      if (feature_error = Frontend::Source.dialect_feature_error(source, dialect))
        raise ArgumentError, "#{feature_error.fetch(:code)} at #{feature_error.fetch(:line)}:#{feature_error.fetch(:column)}: #{feature_error.fetch(:message)}"
      end

      lines = source.lines
      token_by_line = Prism.lex(source).value.map(&:first).group_by { |token| token.location.start_line }
      data_end_line = token_by_line.values.flatten.find { |token| token.type == :__END__ }&.location&.start_line
      scope_by_line = scope_context_by_line(lines.length, token_by_line)
      remove = {}
      replace = {}
      record_declarations = []
      exception_declarations = []
      diagnostics = []
      lines.each_with_index do |line, zero_index|
        line_number = zero_index + 1
        if data_end_line && line_number >= data_end_line
          break
        end
        if line_number == marker.fetch(:line)
          remove[line_number] = true
          next
        end
        tokens = Array(token_by_line[line_number]).reject { |token| %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type) }
        first = tokens.first
        next unless first && first.location.start_column == line.index(/\S/).to_i
        scope = scope_by_line.fetch(line_number, [])
        text = line.strip
        if first.type == :IDENTIFIER && %w[verified total typed checked].include?(first.value)
          match = text.match(/\A(verified|total|typed|checked)\s+def\s+(self\.)?([a-zA-Z_]\w*[!?=]?)\((.*?)\)\s*->\s*([\w:?|\[\], ]+)\s*\z/)
          multiline_match = text.match(/\A(verified|total|typed|checked)\s+def\s+(self\.)?([a-zA-Z_]\w*[!?=]?)\(\s*\z/)
          class_match = text.match(/\Averified\s+class\s+([A-Z]\w*(?:::[A-Z]\w*)*)(?:\[[^\]]+\])?\s*\z/)
          if multiline_match && multiline_match[1] == first.value
            newline = line.end_with?("\r\n") ? "\r\n" : "\n"
            indent = line[0...line.index(/\S/)]
            receiver = multiline_match[2] ? "self." : ""
            replace[line_number] = "#{indent}def #{receiver}#{multiline_match[3]}(#{newline}"
            signature_end = zero_index + 1
            closed = false
            while signature_end < lines.length
              signature_line = lines[signature_end]
              signature_number = signature_end + 1
              stripped_signature = signature_line.strip
              if (closing = stripped_signature.match(/\A\)\s*->\s*[^#]+?\s*(?:#.*)?\z/))
                closing_indent = signature_line[0...signature_line.index(/\S/)]
                replace[signature_number] = "#{closing_indent})#{signature_line.end_with?("\r\n") ? "\r\n" : "\n"}"
                closed = true
                break
              end
              if stripped_signature.empty? || stripped_signature.start_with?("#")
                signature_end += 1
                next
              end
              code, comment = signature_line.chomp.split(/(?=\s+#)/, 2)
              parameter = code.match(/\A(\s*)([a-z_]\w*)\s*:\s*(.+)\z/)
              raise ArgumentError, "unsupported multiline typed parameter at line #{signature_number}" unless parameter
              type_text = parameter[3].strip
              comma = type_text.end_with?(",")
              type_text = type_text.delete_suffix(",").strip
              raise ArgumentError, "unsupported multiline typed parameter at line #{signature_number}" if type_text.empty?
              suffix = comma ? "," : ""
              ending = signature_line.end_with?("\r\n") ? "\r\n" : (signature_line.end_with?("\n") ? "\n" : "")
              rendered = "#{parameter[1]}#{parameter[2]}:#{suffix}#{comment}#{ending}"
              replace[signature_number] = rendered
              signature_end += 1
            end
            raise ArgumentError, "unterminated multiline typed signature at line #{line_number}" unless closed
            cursor = signature_end + 1
            cursor = erase_method_clauses(lines, token_by_line, cursor, remove, line_number)
            raise ArgumentError, "method at line #{line_number} has no closing end" if cursor >= lines.length
          elsif match && match[1] == first.value
            params = match[4].split(",").reject { |item| item.strip.empty? }.map do |item|
              parameter = item.strip.match(/\A([a-z_]\w*)\s*:\s*.+\z/) or raise ArgumentError, "unsupported typed parameter at line #{line_number}"
              "#{parameter[1]}:"
            end
            receiver = match[2] ? "self." : ""
            newline = line.end_with?("\r\n") ? "\r\n" : "\n"
            replace[line_number] = "#{line[0...line.index(/\S/)]}def #{receiver}#{match[3]}(#{params.join(', ')})#{newline}"
            cursor = erase_method_clauses(lines, token_by_line, zero_index + 1, remove, line_number)
            raise ArgumentError, "method at line #{line_number} has no closing end" if cursor >= lines.length
          elsif class_match
            newline = line.end_with?("\r\n") ? "\r\n" : "\n"
            replace[line_number] = "#{line[0...line.index(/\S/)]}class #{class_match[1]}#{newline}"
          else
            raise ArgumentError, "unsupported RubyVow declaration at line #{line_number}"
          end
        elsif class_scope?(scope) && first.type == :INSTANCE_VARIABLE && text.match?(/\A@[a-z_]\w*\s*:\s*[A-Z]\w*(?:\[[^\]]+\])?\??\s*\z/)
          remove[line_number] = true
        elsif class_scope?(scope) && first.type == :IDENTIFIER && %w[invariant model].include?(first.value) &&
              text.match?(/\A(?:invariant\s+.+|model\s+[a-z_]\w*\s*->\s*.+?\s*=\s*.+)\z/)
          remove[line_number] = true
        elsif scope.empty? && declaration_line?(first.value, text)
          if first.value == "record"
            match = text.sub(/\s+#.*\z/, "").match(/\Arecord\s+([A-Z]\w*)\s*\((.*)\)\z/)
            raise ArgumentError, "malformed record declaration at line #{line_number}" unless match
            fields = match[2].split(",", -1).map do |field|
              field_match = field.strip.match(/\A([a-z_]\w*)\s*:\s*\S(?:.*\S)?\z/)
              raise ArgumentError, "malformed record field at line #{line_number}" unless field_match
              field_match[1]
            end
            name = match[1]
            reserved = %w[BasicObject Class Data Exception FalseClass Float Hash Integer Kernel Module NilClass Object Regexp StandardError String Symbol TrueClass]
            raise ArgumentError, "record #{name} conflicts with a Ruby core constant" if reserved.include?(name)
            raise ArgumentError, "record #{name} has duplicate fields" unless fields.uniq.length == fields.length
            record_declarations << { name: name, fields: fields, line: line_number }
          elsif first.value == "exception"
            match = text.sub(/\s+#.*\z/, "").match(/\Aexception\s+([A-Z]\w*(?:::[A-Z]\w*)*)\z/)
            raise ArgumentError, "malformed exception declaration at line #{line_number}" unless match
            exception_declarations << { name: match[1], line: line_number }
          end
          remove[line_number] = true
        end
      end

      output_lines = []
      line_map = []
      lines.each_with_index do |line, index|
        number = index + 1
        next if remove[number]
        rendered = replace.fetch(number, line)
        output_lines << rendered
        line_map << { "generated_line" => output_lines.length, "source_line" => number }
      end
      output = output_lines.join
      output = rewrite_typed_static_calls(output, source) if marker
      output = rewrite_unchecked_blocks(output) if rewrite_unchecked
      parsed_output = Prism.parse(output)
      unless parsed_output.success?
        first = parsed_output.errors.first
        raise ArgumentError, "erased output is not valid Ruby at #{first.location.start_line}:#{first.location.start_column}: #{first.message}"
      end
      if (hole = implementation_hole(parsed_output.value))
        raise ArgumentError, "IMPLEMENT_HOLE at #{hole.location.start_line}:#{hole.location.start_column}: unimplemented hole is not executable"
      end
      unless record_declarations.empty? && exception_declarations.empty?
        output, line_map = prepend_declared_runtime(output, line_map, record_declarations, exception_declarations,
                                                     class_names(parsed_output.value).map(&:first))
      end
      diagnostics.concat(location_diagnostic(output, line_map))
      [output, line_map, diagnostics]
    end

    def erase_method_clauses(lines, token_by_line, cursor, remove, header_line)
      while cursor < lines.length && lines[cursor].strip != "end"
        clause_text = lines[cursor].strip
        if clause_text.empty? || clause_text.start_with?("#")
          cursor += 1
          next
        end
        clause_word = clause_text[/\A[a-z_]+/]
        clause_tokens = Array(token_by_line[cursor + 1]).reject { |token| %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type) }
        if Frontend::Source.effect_row_directive?(clause_text) && clause_tokens.first&.type == :IDENTIFIER &&
           %w[needs reads writes fails nondeterministic yields].include?(clause_tokens.first.value)
          unless effect_clause?(clause_word, clause_text)
            raise ArgumentError, "malformed #{clause_word} effect clause at line #{cursor + 1}"
          end
          remove[cursor + 1] = true
          cursor += 1
          next
        end
        directive_shape = if %w[pure no_raise].include?(clause_word)
                            clause_tokens.length == 1
                          else
                            clause_tokens.length > 1 && !%i[EQUAL LPAREN DOT].include?(clause_tokens[1].type)
                          end
        if %w[pure requires ensures ensures_commit ensures_rollback decreases ensures_on no_raise proof modifies assume].include?(clause_word) &&
           clause_tokens.first&.type == :IDENTIFIER && clause_tokens.first.value == clause_word && directive_shape
          remove[cursor + 1] = true
          cursor += 1
          balance = contract_parenthesis_balance(clause_tokens)
          if balance.positive? && !contract_closes_before_end?(lines, token_by_line, cursor, balance)
            raise ArgumentError, "unterminated parenthesized contract expression at line #{header_line}"
          end
          previous_tokens = clause_tokens
          while balance.positive? && cursor < lines.length && lines[cursor].strip != "end"
            continuation_tokens = Array(token_by_line[cursor + 1]).reject do |token|
              %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type)
            end
            if !continuation_tokens.empty? && !contract_continuation_tokens?(previous_tokens, continuation_tokens)
              raise ArgumentError, "unterminated parenthesized contract expression at line #{cursor}"
            end
            balance += contract_parenthesis_balance(continuation_tokens)
            remove[cursor + 1] = true unless continuation_tokens.empty?
            previous_tokens = continuation_tokens unless continuation_tokens.empty?
            cursor += 1
          end
          raise ArgumentError, "unterminated parenthesized contract expression at line #{header_line}" if balance.positive?
        else
          # Extension clauses precede the Ruby body. Once executable Ruby
          # starts, keyword-like identifiers belong to that body.
          break
        end
      end
      raise ArgumentError, "method at line #{header_line} has no closing end" if cursor >= lines.length
      cursor
    end

    def contract_parenthesis_balance(tokens)
      tokens.reduce(0) do |balance, token|
        case token.type
        when :PARENTHESIS_LEFT_PARENTHESES, :PARENTHESIS_LEFT_GROUPING, :PARENTHESIS_LEFT then balance + 1
        when :PARENTHESIS_RIGHT then balance - 1
        else balance
        end
      end
    end

    def contract_closes_before_end?(lines, token_by_line, cursor, balance)
      while cursor < lines.length
        text = lines[cursor].strip
        return false if text == "end" || text.match?(/\A(?:pure|no_raise|requires|ensures|ensures_commit|ensures_rollback|decreases|ensures_on|needs|reads|writes|fails)\b/)
        tokens = Array(token_by_line[cursor + 1]).reject do |token|
          %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type)
        end
        balance += contract_parenthesis_balance(tokens)
        return true if balance <= 0
        cursor += 1
      end
      false
    end

    def contract_continuation_tokens?(previous_tokens, following_tokens)
      previous = previous_tokens.last
      following = following_tokens.first
      return true unless previous && following
      return true if %i[PARENTHESIS_LEFT_PARENTHESES PARENTHESIS_LEFT_GROUPING PARENTHESIS_LEFT].include?(previous.type)
      operator_values = %w[&& || and or == != < > <= >= + - * / % ** & | ^ << >> , . ? :]
      operator_values.include?(previous.value.to_s) || operator_values.include?(following.value.to_s) || following.value.to_s == ')'
    end

    # Runtime implementations for top-level RubyVow declarations. Every
    # generated line maps back to the source declaration that requested it.
    def prepend_declared_runtime(output, line_map, records, exceptions, existing_constants)
      duplicate_record = records.group_by { |declaration| declaration.fetch(:name) }.find { |_name, entries| entries.length > 1 }
      raise ArgumentError, "duplicate record declaration #{duplicate_record.first}" if duplicate_record
      duplicate_exception = exceptions.group_by { |declaration| declaration.fetch(:name) }.find { |_name, entries| entries.length > 1 }
      raise ArgumentError, "duplicate exception declaration #{duplicate_exception.first}" if duplicate_exception

      record_names = records.map { |declaration| declaration.fetch(:name) }
      exception_names = exceptions.map { |declaration| declaration.fetch(:name) }
      unless records.empty? || (defined?(Data) && Data.respond_to?(:define))
        raise ArgumentError, "CRuby Data.define is unavailable for immutable RubyVow records"
      end
      collision = (record_names + exception_names).find { |name| existing_constants.include?(name) }
      raise ArgumentError, "declared runtime constant #{collision} collides with a Ruby class or module" if collision
      collision = record_names.find { |name| exception_names.include?(name) }
      raise ArgumentError, "record #{collision} collides with a declared exception" if collision

      builtins = %w[ArgumentError TypeError RangeError RuntimeError StandardError NoMethodError ZeroDivisionError]
      custom_exceptions = exception_names.reject { |name| builtins.include?(name) }
      invalid = custom_exceptions.find { |name| !name.match?(/\A[A-Z]\w*\z/) }
      raise ArgumentError, "custom exception #{invalid.inspect} is outside the simple declared-exception runtime subset" if invalid
      builtin_collision = (record_names + custom_exceptions).find { |name| Object.const_defined?(name, false) }
      raise ArgumentError, "declared runtime constant #{builtin_collision} collides with an existing Ruby constant" if builtin_collision

      mapped_lines = []
      records.sort_by { |declaration| declaration.fetch(:name) }.each do |declaration|
        runtime = "#{declaration.fetch(:name)} = Data.define(#{declaration.fetch(:fields).map { |field| ":#{field}" }.join(', ')})"
        mapped_lines << [runtime, declaration.fetch(:line)]
      end
      exceptions.sort_by { |declaration| declaration.fetch(:name) }.each do |declaration|
        next if builtins.include?(declaration.fetch(:name))
        mapped_lines << ["class #{declaration.fetch(:name)} < StandardError", declaration.fetch(:line)]
        mapped_lines << ["end", declaration.fetch(:line)]
      end
      return [output, line_map] if mapped_lines.empty?

      offset = mapped_lines.length
      newline = output.include?("\r\n") ? "\r\n" : "\n"
      runtime = mapped_lines.map(&:first).join(newline) + newline
      output_lines = output.lines
      header_count = output_lines.take_while { |line| line.strip.empty? || line.lstrip.start_with?("#") }.length
      header = output_lines.first(header_count).join
      body = output_lines.drop(header_count).join
      separator = !header.empty? && !header.end_with?("\n", "\r")
      runtime_start_line = header.count("\n") + (separator ? 2 : 1)
      insertion = (separator ? newline : "") + runtime
      runtime_map = mapped_lines.each_with_index.map do |(_text, source_line), index|
        { "generated_line" => runtime_start_line + index, "source_line" => source_line }
      end
      shifted_map = line_map.map do |entry|
        generated_line = entry.fetch("generated_line")
        generated_line += offset if generated_line >= runtime_start_line
        entry.merge("generated_line" => generated_line)
      end
      [header + insertion + body, (runtime_map + shifted_map).sort_by { |entry| entry.fetch("generated_line") }]
    end

    # Typed RubyVow method headers declare keyword parameters, while the
    # dialect body commonly uses the concise positional form for same-class
    # calls (for example `bump(x)`). Convert only calls that resolve to a
    # declared static method in the same class. Public method definitions keep
    # their keyword ABI, and unrelated/dynamic Ruby calls remain untouched.
    def rewrite_typed_static_calls(output, source)
      frontend = Frontend::Source.new('build.rbv', source).parse
      return output unless frontend.errors.empty?
      signatures = frontend.methods.select { |method| method[:singleton] }.group_by do |method|
        [method[:class_name], method[:name]]
      end
      return output if signatures.empty?

      parsed = Prism.parse(output)
      return output unless parsed.success?
      replacements = []
      walk = lambda do |node, current_class, singleton_scope|
        if node.is_a?(Prism::ClassNode) && node.constant_path.is_a?(Prism::ConstantReadNode)
          current_class = node.constant_path.name.to_s
          singleton_scope = false
        elsif node.is_a?(Prism::DefNode)
          singleton_scope = node.receiver.is_a?(Prism::SelfNode)
        elsif node.is_a?(Prism::CallNode) && singleton_scope && current_class &&
              (node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode) ||
               node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name.to_s == current_class)
          candidates = signatures[[current_class, node.name.to_s]]
          args = node.arguments&.arguments || []
          if candidates && candidates.length == 1 && args.length == candidates.first[:params].length &&
             args.none? { |argument| argument.is_a?(Prism::SplatNode) || argument.is_a?(Prism::KeywordHashNode) }
            params = candidates.first[:params].map { |parameter| parameter[:name] }
            next unless params.length == args.length
            params.zip(args).each do |name, argument|
              replacements << [argument.location.start_offset, "#{name}: "]
            end
          end
        end
        node.child_nodes.compact.each { |child| walk.call(child, current_class, singleton_scope) } if node.respond_to?(:child_nodes)
      end
      walk.call(parsed.value, nil, false)
      return output if replacements.empty?
      bytes = output.b
      replacements.sort_by(&:first).reverse_each do |start_offset, rendered|
        bytes[start_offset...start_offset] = rendered.b
      end
      bytes.force_encoding(output.encoding)
    end

    # `unchecked do` is a dialect marker. `nil.then` yields exactly one nil,
    # matching a zero-argument yield-through helper while keeping `break`,
    # `return`, and implicit `it` behavior in the original block.
    def rewrite_unchecked_blocks(output)
      parsed = Prism.parse(output)
      replacements = []
      walk = lambda do |node|
        return unless node.respond_to?(:child_nodes)
        if node.is_a?(Prism::CallNode) && node.name == :unchecked && node.receiver.nil? && node.block
          if node.arguments && !node.arguments.arguments.empty?
            raise ArgumentError, "unchecked block does not accept arguments"
          end
          replacements << node.message_loc
        end
        node.child_nodes.compact.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      return output if replacements.empty?

      rewritten = output.b
      replacements.sort_by { |location| -location.start_offset }.each do |location|
        rewritten[location.start_offset...location.end_offset] = "nil.then".b
      end
      rewritten.force_encoding(output.encoding)
    end

    # `implement` is executable Ruby syntax after erasure, so a syntax check
    # alone would accidentally ship the unresolved method call. Inspect the
    # erased AST: comments, strings, and a method named `implement` are not
    # holes, while a bare call remains one.
    def implementation_hole(root)
      found = nil
      walk = lambda do |node|
        return if found || !node.respond_to?(:child_nodes)
        if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :implement
          found = node
          return
        end
        node.child_nodes.compact.each { |child| walk.call(child) }
      end
      walk.call(root)
      found
    end

    def declaration_line?(token_value, text)
      case token_value
      when "type", "newtype" then text.match?(/\A(?:type|newtype)\s+[A-Z]\w*\s*=/)
      when "record" then text.match?(/\Arecord\s+[A-Z]\w*\s*\(/)
      when "exception" then text.match?(/\Aexception\s+[A-Z]\w*(?:::[A-Z]\w*)*\s*\z/)
      else false
      end
    end

    def effect_clause?(word, text)
      clause = text.sub(/\s+#.*\z/, "")
      return clause.strip == 'nondeterministic' if word == 'nondeterministic'
      return clause.match?(/\Ayields\s+(?:once|at_most_once|many)\z/) if word == 'yields'
      return false unless clause.match?(/\A#{word}\s+/)
      arguments = clause.sub(/\A#{word}\s+/, "")
      return true if arguments == "none"
      names = arguments.split(',', -1).map(&:strip)
      names.none?(&:empty?) && !names.include?('none') && names.all? { |name| name.match?(Frontend::Source::EFFECT_NAME) }
    end

    def class_scope?(stack)
      stack.any? { |scope| %i[class module].include?(scope) } && stack.all? { |scope| %i[class module].include?(scope) }
    end

    def scope_context_by_line(line_count, tokens_by_line)
      stack = []
      scopes = {}
      (1..line_count).each do |line_number|
        tokens = Array(tokens_by_line[line_number]).reject { |token| %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type) }
        scopes[line_number] = stack.dup
        first = tokens.first
        control_block = tokens.any? { |token| %i[KEYWORD_IF KEYWORD_UNLESS KEYWORD_CASE KEYWORD_BEGIN KEYWORD_WHILE KEYWORD_UNTIL KEYWORD_FOR].include?(token.type) }
        tokens.each do |token|
          case token.type
          when :KEYWORD_END then stack.pop unless stack.empty?
          when :KEYWORD_CLASS then stack << :class
          when :KEYWORD_MODULE then stack << :module
          when :KEYWORD_DEF then stack << :def unless endless_method_header?(tokens)
          when :KEYWORD_IF, :KEYWORD_UNLESS, :KEYWORD_CASE, :KEYWORD_BEGIN, :KEYWORD_WHILE, :KEYWORD_UNTIL, :KEYWORD_FOR
            stack << :block if token.equal?(first)
          when :KEYWORD_DO
            stack << :block unless control_block
          end
        end
      end
      scopes
    end

    def endless_method_header?(tokens)
      depth = 0
      tokens.each do |token|
        case token.type
        when :LPAREN then depth += 1
        when :RPAREN then depth -= 1 if depth.positive?
        when :EQUAL then return true if depth.zero?
        end
      end
      false
    end

    def class_names(root)
      names = []
      constant_path_name = lambda do |path|
        case path
        when Prism::ConstantReadNode
          path.name.to_s
        when Prism::ConstantPathNode
          return nil if path.parent && !constant_path_name.call(path.parent)
          parent = path.parent ? constant_path_name.call(path.parent) : nil
          [parent, path.name].compact.join("::")
        end
      end
      walk = lambda do |node, scope|
        return unless scope
        if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
          path = node.constant_path
          raw_name = constant_path_name.call(path)
          if raw_name
            absolute = path.location.slice.start_with?("::")
            qualified = if absolute || path.is_a?(Prism::ConstantPathNode)
                          raw_name
                        else
                          (scope + [raw_name]).join("::")
                        end
            names << [qualified, path.location.start_line]
            nested_scope = qualified.split("::")
            walk.call(node.body, nested_scope) if node.body
            node.child_nodes.compact.each do |child|
              next if child.equal?(node.body) || child.equal?(path)
              walk.call(child, scope)
            end
            return
          else
            node.child_nodes.compact.each do |child|
              next if child.equal?(node.constant_path)
              walk.call(child, nil)
            end
            return
          end
        elsif node.is_a?(Prism::ConstantWriteNode)
          names << [(scope + [node.name.to_s]).join("::"), node.location.start_line]
        elsif node.is_a?(Prism::ConstantPathWriteNode)
          path = constant_path_name.call(node.target)
          names << [path, node.location.start_line] if path
        elsif node.class.name.match?(/\APrism::Constant(?:Path)?(?:And|Or|Operator)WriteNode\z/)
          path = node.respond_to?(:target) ? constant_path_name.call(node.target) : (scope + [node.name.to_s]).join("::")
          names << [path, node.location.start_line] if path
        end
        node.child_nodes.compact.each { |child| walk.call(child, scope) } if node.respond_to?(:child_nodes)
      end
      walk.call(root, [])
      names
    end

    def location_diagnostic(source, line_map = nil)
      parsed = Prism.parse(source)
      return [] unless parsed.success?

      location_sensitive = false
      line_sensitive = false
      source_lines = line_map.to_h { |entry| [entry.fetch("generated_line"), entry.fetch("source_line")] } if line_map
      walk = lambda do |node|
        return if (location_sensitive && line_sensitive) || !node.respond_to?(:child_nodes)
        if node.is_a?(Prism::SourceFileNode) ||
           (node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[__dir__ require_relative].include?(node.name))
          location_sensitive = true
        elsif node.is_a?(Prism::SourceLineNode)
          generated_line = node.location.start_line
          original_line = source_lines && source_lines[generated_line]
          line_sensitive = true if original_line && original_line != generated_line
        end
        node.child_nodes.compact.each { |child| walk.call(child) }
      end
      walk.call(parsed.value)
      diagnostics = []
      diagnostics << { "code" => "FILE_LOCATION_CHANGED", "message" => "__FILE__, __dir__, or require_relative may behave differently in the generated output" } if location_sensitive
      diagnostics << { "code" => "LINE_NUMBER_CHANGED", "message" => "__LINE__ may evaluate differently in the generated output" } if line_sensitive
      diagnostics
    rescue StandardError
      []
    end

    def identity_line_map(bytes)
      count = bytes.split(/\r\n|\n|\r/, -1).length - (bytes.end_with?("\n", "\r") ? 1 : 0)
      (1..count).map { |line| { "generated_line" => line, "source_line" => line } }
    end
  end
end
