# frozen_string_literal: true

require 'prism'
require_relative '../analysis/enums'

module RubyVow
  module Frontend
    class Source
      attr_reader :path, :source

      def initialize(path, source, source_path: nil)
        @path = path
        @source = source.dup.force_encoding(Encoding::UTF_8)
        @source_path = source_path
      end

      def parse
        errors = []
        enum_declarations = {}
        unless File.extname(path) == '.rb'
          begin
            enum_declarations = Analysis::Enums.parse(source)
          rescue ArgumentError => e
            errors << { code: 'INVALID_ENUM', message: e.message, line: 1, column: 0 }
          end
        end
        unless source.valid_encoding?
          return Result.new([], [{ code: 'INVALID_UTF8', message: 'RubyVow source must be UTF-8', line: 1, column: 0 }])
        end
        return parse_comment_contracts(errors) if File.extname(path) == '.rb'
        return parse_sidecar_contracts(errors) if File.extname(path) == '.rbvs'
        unless (marker_line = version_marker_line)
          # An unmarked .rbv is ordinary Ruby. Never feed it to the extension
          # parser: that could reinterpret a future Ruby keyword as RubyVow.
          parsed = Prism.parse(source)
          return Result.new([], []) if parsed.success?

          if unmarked_extension_syntax?
            return Result.new([], [{ code: 'RUBYVOW_VERSION_REQUIRED',
              message: 'RubyVow extension syntax requires a leading # rubyvow: 1 marker',
              line: extension_syntax_line || 1, column: 0 }])
          end
          return Result.new([], parsed.errors.map { |e| { code: 'RUBY_SYNTAX', message: e.message,
            line: e.location.start_line, column: e.location.start_column } })
        end
        methods = []
        lines = source.lines
        @types = parse_type_declarations(lines, errors)
        records = parse_record_declarations(lines, errors, enum_declarations)
        @records = records
        exceptions = parse_exception_declarations(lines, errors)
        @exceptions = exceptions
        @specfuns = parse_specfuns(lines, errors)
        i = 0
        klass = nil
        while i < lines.length
          line = lines[i]
          if (m = line.match(/^\s*class\s+([A-Z]\w*(?:::[A-Z]\w*)*)\s*(?:#.*)?$/))
            klass = m[1]
          elsif line.match?(/^\s*end\s*(?:#.*)?$/)
            klass = nil if klass
          end
          if (m = line.match(/^\s*(verified|total)\s+def\s+(self\.)?([a-zA-Z_]\w*[!?=]?)\((.*?)\)\s*->\s*([\w:?\[\], ]+)\s*$/))
            method, next_i, err = read_method(lines, i, m, klass)
            methods << method if method
            errors << err if err
            i = next_i
          end
          i += 1
        end
        duplicates = methods.group_by { |m| m[:target] }.select { |_target, defs| defs.length > 1 }.keys
        duplicates.each do |target|
          line_no = methods.select { |m| m[:target] == target }.last[:header_line]
          errors << { code: 'DUPLICATE_TARGET', message: "Multiple contracts or definitions for #{target}", line: line_no, column: 0 }
        end
        Result.new(methods.reject { |m| duplicates.include?(m[:target]) }, errors, enum_declarations, records, exceptions)
      end

      private

      # The version directive may follow a shebang and Ruby magic comments,
      # but it must remain in the leading comment block. This keeps ordinary
      # Ruby source opaque and makes the opt-in unambiguous.
      def version_marker_line
        lines = source.lines
        index = 0
        index += 1 if lines[index]&.start_with?('#!')
        while index < lines.length && magic_comment?(lines[index])
          index += 1
        end
        marker = lines[index]
        return index + 1 if marker&.match?(/\A[ \t]*# rubyvow: 1[ \t]*(?:\r?\n)?\z/)
        nil
      end

      def magic_comment?(line)
        line.match?(/\A[ \t]*#.*(?:coding|encoding|frozen_string_literal|warn_indent|shareable_constant_value)[ \t]*:/i)
      end

      def unmarked_extension_syntax?
        tokens = Prism.lex(source).value.map(&:first)
        tokens.each_with_index.any? do |token, index|
          next false unless token.type == :IDENTIFIER && %w[verified total typed checked].include?(token.value)
          following = tokens[(index + 1)..].find { |candidate| !%i[IGNORED_NEWLINE COMMENT].include?(candidate.type) }
          following&.type == :KEYWORD_DEF && following.location.start_line == token.location.start_line
        end
      rescue StandardError
        false
      end

      def extension_syntax_line
        token = Prism.lex(source).value.map(&:first).find do |candidate|
          candidate.type == :IDENTIFIER && %w[verified total typed checked].include?(candidate.value)
        end
        token&.location&.start_line
      rescue StandardError
        nil
      end

      def parse_type_declarations(lines, errors)
        types = {}
        method_body_lines = frontend_method_body_lines(lines)
        lines.each_with_index do |line, index|
          next if method_body_lines.include?(index)
          m = line.strip.match(/\A(type|newtype)\s+([A-Z]\w*)\s*=\s*([A-Z]\w*)(?:\s+where\s+(.+))?\z/)
          next unless m
          kind, name, base, refinement = m.captures
          if types.key?(name)
            errors << { code: 'DUPLICATE_TYPE', message: "Duplicate type declaration #{name}", line: index + 1, column: 0 }
          else
            types[name] = { kind: kind, base: base, refinement: refinement, line: index + 1 }
          end
        end
        types.each do |name, definition|
          next if definition[:base] == 'Integer' || types.key?(definition[:base])
          errors << { code: 'UNKNOWN_TYPE', message: "Unknown base type #{definition[:base]} for #{name}", line: definition[:line], column: 0 }
        end
        types.each_key do |name|
          seen = []
          current = name
          while (definition = types[current])
            if seen.include?(current)
              errors << { code: 'CYCLIC_TYPE', message: "Cyclic type declaration involving #{current}", line: types[name][:line], column: 0 }
              break
            end
            seen << current
            current = definition[:base]
          end
        end
        types
      end

      # Immutable records use an explicit, ordered field declaration. The
      # frontend retains field types so downstream lowering cannot infer a
      # record layout from constructor use sites.
      def parse_record_declarations(lines, errors, enum_declarations)
        records = {}
        method_body_lines = frontend_method_body_lines(lines)
        lines.each_with_index do |line, index|
          text = line.strip
          next if method_body_lines.include?(index)
          next unless text.match?(/\Arecord\b/)
          match = text.match(/\Arecord\s+([A-Z]\w*)\s*\((.*)\)\z/)
          unless match
            errors << { code: 'INVALID_RECORD', message: 'Expected record Name(field: Type, ...)', line: index + 1, column: 0 }
            next
          end
          name, field_text = match.captures
          if records.key?(name) || (@types || {}).key?(name) || enum_declarations.key?(name)
            errors << { code: 'DUPLICATE_TYPE', message: "Duplicate type declaration #{name}", line: index + 1, column: 0 }
            next
          end
          fields = field_text.split(',').map do |item|
            field = item.strip.match(/\A([a-z_]\w*)\s*:\s*([A-Z]\w*(?:::[A-Z]\w*)*\??)\z/)
            field && { name: field[1], type: field[2] }
          end
          unless !fields.empty? && fields.all?
            errors << { code: 'INVALID_RECORD', message: 'Record fields must be named and typed', line: index + 1, column: 0 }
            next
          end
          names = fields.map { |field| field[:name] }
          unless names.uniq.length == names.length
            errors << { code: 'DUPLICATE_RECORD_FIELD', message: "Duplicate field in #{name}", line: index + 1, column: 0 }
            next
          end
          records[name] = fields
        end
        records.each do |name, fields|
          fields.each do |field|
            base = field[:type].delete_suffix('?')
            next if %w[Integer Bool].include?(base) || (@types || {}).key?(base)
            declaration = lines.index { |line| line.strip.start_with?("record #{name}(", "record #{name} (") }
            errors << { code: 'UNKNOWN_TYPE', message: "Unknown field type #{field[:type]} for #{name}.#{field[:name]}", line: declaration.to_i + 1, column: 0 }
          end
        end
        records
      end

      # Match the frontend's supported method boundary rule so declaration
      # scans do not reinterpret Ruby body expressions such as `record = x`.
      # Top-level malformed record declarations still reach the diagnostic
      # path regardless of their indentation.
      def frontend_method_body_lines(lines)
        body_lines = {}
        lines.each_with_index do |line, index|
          next unless line.match?(/^\s*(?:verified|total)\s+def\s+(?:self\.)?[a-zA-Z_]\w*[!?=]?\s*\(/)
          close = ((index + 1)...lines.length).find { |cursor| lines[cursor].strip == 'end' }
          next unless close
          ((index + 1)...close).each { |cursor| body_lines[cursor] = true }
        end
        body_lines
      end

      def parse_exception_declarations(lines, errors)
        exceptions = {}
        method_body_lines = frontend_method_body_lines(lines)
        lines.each_with_index do |line, index|
          next if method_body_lines.include?(index)
          text = line.strip
          next unless text.match?(/\Aexception\b/)
          match = text.match(/\Aexception\s+([A-Z]\w*(?:::[A-Z]\w*)*)\z/)
          unless match
            errors << { code: 'INVALID_EXCEPTION', message: 'Expected exception Name', line: index + 1, column: 0 }
            next
          end
          name = match[1]
          if exceptions.key?(name)
            errors << { code: 'DUPLICATE_EXCEPTION', message: "Duplicate exception declaration #{name}", line: index + 1, column: 0 }
          else
            exceptions[name] = { name: name, line: index + 1 }
          end
        end
        exceptions
      end

      def parse_specfuns(lines, errors)
        functions = {}
        method_body_lines = frontend_method_body_lines(lines)
        lines.each_with_index do |line, index|
          next if method_body_lines.include?(index)
          match = line.strip.match(/\Aspecfun\s+([a-z_]\w*[!?]?)\((.*?)\)\s*->\s*(Integer|Bool)\s*\z/)
          next unless match
          name, params_text, result_type = match.captures
          if functions.key?(name)
            errors << { code: 'DUPLICATE_SPECFUN', message: "Duplicate specfun #{name}", line: index + 1, column: 0 }
            next
          end
          params = params_text.split(',').reject { |p| p.strip.empty? }.map do |item|
            p = item.strip.match(/\A([a-z_]\w*)\s*:\s*Integer\z/)
            p && p[1]
          end
          expression = lines[index + 1]&.strip
          close = lines[index + 2]&.strip
          unless params.all? && expression && close == 'end'
            errors << { code: 'INVALID_SPECFUN', message: 'specfun requires Integer parameters, one expression, and end', line: index + 1, column: 0 }
            next
          end
          functions[name] = { params: params, return_type: result_type, body: expression, line: index + 1 }
        end
        functions
      end

      def parse_sidecar_contracts(errors)
        implementation_path = @source_path || path.sub(/\.rbvs\z/, '.rb')
        unless File.file?(implementation_path)
          return Result.new([], [{ code: 'SOURCE_NOT_FOUND', message: "No implementation Ruby source found at #{implementation_path}", line: 1, column: 0 }])
        end
        impl = File.read(implementation_path, encoding: 'UTF-8')
        parsed = Prism.parse(impl)
        unless parsed.success?
          return Result.new([], parsed.errors.map { |e| { code: 'RUBY_SYNTAX', message: e.message, line: e.location.start_line, column: e.location.start_column } })
        end
        defs = []
        walk_defs(parsed.value, nil, defs)
        methods = []
        lines = source.lines
        lines.each_with_index do |line, ix|
          spec = line.match(/^\s*spec\s+([A-Z]\w*(?:::[A-Z]\w*)*[.#][a-zA-Z_]\w*[!?=]?)\s*$/)
          next unless spec
          target = spec[1]
          j = ix + 1
          while j < lines.length && lines[j].strip.empty?; j += 1; end
          sig = lines[j]&.match(/^\s*(verified|total)\s+\((.*?)\)\s*->\s*([\w:?\[\], ]+)\s*$/)
          unless sig
            errors << { code: 'INVALID_SIDECAR', message: 'Expected a verified typed signature after spec target', line: j + 1, column: 0 }
            next
          end
          mode, params_text, return_type = sig.captures
          clauses = []
          j += 1
          while j < lines.length && lines[j].strip != 'end'
            text = lines[j].strip
            if (c = text.match(/\A(requires|ensures)\s+(.+)\z/))
              clauses << { kind: c[1], text: c[2], line: j + 1 }
            elsif text == 'pure'
              clauses << { kind: 'pure', text: '', line: j + 1 }
            elsif !text.empty? && !text.start_with?('#')
              errors << { code: 'UNSUPPORTED_CLAUSE', message: "Unsupported sidecar clause: #{text}", line: j + 1, column: 0 }
            end
            j += 1
          end
          params = params_text.split(',').map do |item|
            m = item.strip.match(/\A([a-z_]\w*)\s*:\s*([A-Z]\w*(?:::[A-Z]\w*)*\??)\z/)
            m && { name: m[1], type: m[2] }
          end
          definition = defs.find { |d| d[:target] == target }
          unless definition
            errors << { code: 'TARGET_NOT_FOUND', message: "No implementation for #{target}", line: ix + 1, column: 0 }
            next
          end
          unless params.all? && params.all? { |p| p[:type] == 'Integer' } && return_type.strip == 'Integer'
            errors << { code: 'UNSUPPORTED_TYPES', message: 'The initial verification kernel supports Integer parameters and results', line: j + 1, column: 0 }
            next
          end
          body = definition[:body]
          unless body && Prism.parse(body).success? && Prism.parse(body).value.statements.body.length == 1
            errors << { code: 'UNSUPPORTED_BODY', message: 'Expected one supported expression in implementation body', line: definition[:line], column: 0 }
            next
          end
          methods << { mode: mode, target: target, name: definition[:name], class_name: definition[:class_name], singleton: definition[:singleton],
                       params: params, return_type: return_type.strip, clauses: clauses, body: body.strip,
                       body_line: definition[:line] + 1, header_line: j + 1 }
        end
        duplicates = methods.group_by { |m| m[:target] }.select { |_target, defs| defs.length > 1 }.keys
        duplicates.each do |target|
          line_no = methods.select { |m| m[:target] == target }.last[:header_line]
          errors << { code: 'DUPLICATE_TARGET', message: "Multiple contracts or definitions for #{target}", line: line_no, column: 0 }
        end
        Result.new(methods.reject { |m| duplicates.include?(m[:target]) }, errors)
      end

      def parse_comment_contracts(errors)
        parsed = Prism.parse(source)
        unless parsed.success?
          return Result.new([], parsed.errors.map { |e| { code: 'RUBY_SYNTAX', message: e.message, line: e.location.start_line, column: e.location.start_column } })
        end
        comments = parsed.comments.to_h { |c| [c.location.start_line, c.slice] }
        contracts = []
        comments.keys.sort.each do |line_no|
          first = comments[line_no].match(/^\s*#\s*@vow\s+(verified|total)\s+\((.*?)\)\s*->\s*([\w:?\[\], ]+)\s*$/)
          next unless first
          clauses = []
          cursor = line_no + 1
          while comments[cursor]&.match(/^\s*#\s*@/)
            content = comments[cursor].sub(/^\s*#\s*@/, '').strip
            if content == 'pure'
              clauses << { kind: 'pure', text: '', line: cursor }
            elsif (c = content.match(/\A(requires|ensures)\s+(.+)\z/))
              clauses << { kind: c[1], text: c[2], line: cursor }
            else
              errors << { code: 'UNKNOWN_CLAUSE', message: "Unrecognized comment contract clause #{content.split.first}", line: cursor, column: 0 }
            end
            cursor += 1
          end
          contracts << { line: line_no, mode: first[1], params: first[2], return_type: first[3].strip, clauses: clauses }
        end
        defs = []
        walk_defs(parsed.value, nil, defs)
        methods = contracts.filter_map do |contract|
          def_line = (contract[:line] + 1..source.lines.length).find do |ln|
            source.lines[ln - 1]&.match?(/^\s*def\s/)
          end
          definition = defs.find { |d| d[:line] == def_line }
          unless definition
            errors << { code: 'ORPHAN_ANNOTATION', message: 'Comment contract is not attached to a method definition', line: contract[:line], column: 0 }
            next
          end
          params = contract[:params].split(',').map do |item|
            p = item.strip.match(/\A([a-z_]\w*)\s*:\s*([A-Z]\w*(?:::[A-Z]\w*)*\??)\z/)
            p && { name: p[1], type: p[2] }
          end
          unless params.all? && params.all? { |p| p[:type] == 'Integer' } && contract[:return_type] == 'Integer'
            errors << { code: 'UNSUPPORTED_TYPES', message: 'The initial verification kernel supports Integer parameters and results', line: contract[:line], column: 0 }
            next
          end
          body = definition[:body]
          unless body
            errors << { code: 'UNSUPPORTED_BODY', message: 'Expected a nonempty method body', line: def_line, column: 0 }
            next
          end
          body_parse = Prism.parse(body)
          unless body_parse.success? && body_parse.value.statements.body.length == 1
            errors << { code: 'UNSUPPORTED_BODY', message: 'Expected one supported expression in method body', line: def_line, column: 0 }
            next
          end
          {
            mode: contract[:mode], target: definition[:target], name: definition[:name], class_name: definition[:class_name],
            singleton: definition[:singleton], params: params, return_type: contract[:return_type], clauses: contract[:clauses],
            body: body.strip, body_line: def_line + 1, header_line: contract[:line]
          }
        end
        duplicates = methods.group_by { |m| m[:target] }.select { |_target, defs| defs.length > 1 }.keys
        duplicates.each do |target|
          line_no = methods.select { |m| m[:target] == target }.last[:header_line]
          errors << { code: 'DUPLICATE_TARGET', message: "Multiple contracts or definitions for #{target}", line: line_no, column: 0 }
        end
        Result.new(methods.reject { |m| duplicates.include?(m[:target]) }, errors)
      end

      def walk_defs(node, klass, out)
        return unless node.respond_to?(:child_nodes)
        current = klass
        if node.is_a?(Prism::ClassNode)
          current = node.constant_path&.location&.slice
        end
        if node.is_a?(Prism::DefNode)
          body = node.body
          body_text = body&.location&.slice
          singleton = node.receiver.is_a?(Prism::SelfNode)
          out << { name: node.name.to_s, class_name: current, singleton: singleton,
                   target: [current, singleton ? '.' : '#', node.name].compact.join,
                   line: node.location.start_line, body: body_text }
        end
        node.child_nodes.compact.each { |child| walk_defs(child, current, out) }
      end

      def read_method(lines, start, header, klass)
        mode, singleton, name, params_text, return_type = header.captures
        params = params_text.split(',').map do |item|
          m = item.strip.match(/\A([a-z_]\w*)\s*:\s*([A-Z]\w*(?:::[A-Z]\w*)*\??)\z/)
          return [nil, start, err('UNSUPPORTED_PARAMETERS', 'Only required typed keyword parameters are supported', start, 0)] unless m
          { name: m[1], type: m[2] }
        end
        supported = ->(type) { %w[Integer Integer? Bool].include?(type) || @types&.key?(type.delete_suffix('?')) || @records&.key?(type.delete_suffix('?')) }
        if params.any? { |p| !supported.call(p[:type]) } || !supported.call(return_type.strip)
          declared_names = @types&.keys || []
          all_names = params.map { |p| p[:type].delete_suffix('?') } + [return_type.strip.delete_suffix('?')]
          unknown = all_names.find { |type| type != 'Integer' && !declared_names.include?(type) }
          if unknown
            return [nil, start, err('UNKNOWN_TYPE', "Unknown method type #{unknown}", start, 0)]
          end
          return [nil, start, err('UNSUPPORTED_TYPES', 'The verification kernel supports Integer and Bool parameters and results', start, 0)]
        end
        clauses = []
        body = []
        i = start + 1
        while i < lines.length
          text = lines[i].strip
          if text == 'end'
            break
          elsif (c = text.match(/\A(requires|ensures|ensures_commit|ensures_rollback|decreases|fails)\s+(.+)\z/))
            clauses << { kind: c[1], text: c[2], line: i + 1 }
          elsif (c = text.match(/\Aensures_on\s+([A-Z]\w*(?:::[A-Z]\w*)*)\s*,\s*(.+)\z/))
            clauses << { kind: 'ensures_on', exception: c[1], text: c[2], line: i + 1 }
          elsif text == 'no_raise'
            clauses << { kind: 'no_raise', text: '', line: i + 1 }
          elsif text.match?(/\Aensuers\b/)
            return [nil, i, err('UNKNOWN_CLAUSE', "Unrecognized contract clause #{text.split.first}", i, 0)]
          elsif text == 'pure'
            clauses << { kind: 'pure', text: '', line: i + 1 }
          elsif text.empty? || text.start_with?('#')
            # Ignore blank and comment lines in the method body.
          else
            raw_body_line = lines[i]
            body << { text: text, line: i + 1, column: raw_body_line.bytesize - raw_body_line.lstrip.bytesize }
          end
          i += 1
        end
        return [nil, i, err('UNCLOSED_METHOD', 'Method has no closing end', start, 0)] if i >= lines.length
        allowed = %w[requires ensures ensures_commit ensures_rollback decreases fails ensures_on no_raise]
        bad = clauses.find { |c| !allowed.include?(c[:kind]) && c[:kind] != 'pure' }
        return [nil, i, err('UNSUPPORTED_CLAUSE', "Unsupported clause #{bad[:kind]}", bad[:line] - 1, 0)] if bad
        return [nil, i, err('CONTRADICTORY_EXIT_DECLARATION', 'no_raise cannot be combined with fails', start, 0)] if clauses.any? { |c| c[:kind] == 'no_raise' } && clauses.any? { |c| c[:kind] == 'fails' }
        exception_only = clauses.any? { |c| c[:kind] == 'fails' } && clauses.any? { |c| c[:kind] == 'ensures_on' }
        return [nil, i, err('MISSING_ENSURES', 'A verified method needs ensures or a complete exception-only contract', start, 0)] unless clauses.any? { |c| c[:kind] == 'ensures' } || exception_only
        if exception_only
          failures = clauses.select { |c| c[:kind] == 'fails' }.flat_map { |c| c[:text].split(',').map(&:strip) }
          exception_posts = clauses.select { |c| c[:kind] == 'ensures_on' }.map { |c| c[:exception] }
          missing = failures - exception_posts
          extra = exception_posts - failures
          return [nil, i, err('MISSING_EXCEPTION_POST', "Missing ensures_on for #{missing.join(', ')}", start, 0)] unless missing.empty?
          return [nil, i, err('UNDECLARED_EXCEPTION', "ensures_on names undeclared exception #{extra.first}", start, 0)] unless extra.empty?
        end
                if body.length != 1
          target = [klass, singleton ? '.' : '#', name].compact.join
          method = { mode: mode, target: target, name: name, class_name: klass, singleton: !!singleton,
                     params: params, return_type: return_type.strip, types: @types || {}, records: @records || {}, exceptions: @exceptions || {}, specfuns: @specfuns || {},
                     clauses: clauses, body: body.map { |part| part[:text] }.join("\n"), body_line: body.first&.dig(:line),
                     header_line: start + 1, unsupported_body: true }
          return [method, i, err('UNSUPPORTED_BODY', 'Expected one expression as the method body', start, 0)]
        end
        # Prism parses the Ruby body independently. Contract expressions are parsed by
        # the restricted RubyVow expression parser, never evaluated as Ruby.
        parsed = Prism.parse(body.first[:text])
        if !parsed.success?
          syntax_error = parsed.errors.first
          return [nil, i, err('RUBY_SYNTAX', syntax_error.message, body.first[:line] - 1,
                              body.first.fetch(:column, 0) + syntax_error.location.start_offset)]
        end
        target = [klass, singleton ? '.' : '#', name].compact.join
        [
          { mode: mode, target: target, name: name, class_name: klass, singleton: !!singleton,
            params: params, return_type: return_type.strip, types: @types || {}, records: @records || {}, exceptions: @exceptions || {}, specfuns: @specfuns || {}, clauses: clauses, body: body.first[:text],
            body_line: body.first[:line], header_line: start + 1 }, i, nil
        ]
      end

      def err(code, message, line_index, column)
        { code: code, message: message, line: line_index + 1, column: column }
      end
    end

    Result = Struct.new(:methods, :errors, :enums, :records, :exceptions)
  end
end
