# frozen_string_literal: true

require 'prism'
require_relative '../analysis/enums'
require_relative '../analysis/types'
require_relative '../analysis/state_machine'

module RubyVow
  module Frontend
    class Source
      DIALECTS = %w[1 1.1 1.2 2.0].freeze
      DIALECT_LEVEL = { '1' => 0, '1.1' => 1, '1.2' => 2, '2.0' => 3 }.freeze

      attr_reader :path, :source, :dialect

      def self.version_marker(source)
        lines = source.to_s.lines
        index = 0
        index += 1 if lines[index]&.start_with?('#!')
        index += 1 while index < lines.length && magic_comment?(lines[index])
        line = lines[index]
        match = line&.match(/\A[ \t]*# rubyvow:[ \t]*([^ \t\r\n]+)[ \t]*(?:\r?\n)?\z/)
        match && { line: index + 1, version: match[1] }
      end

      def self.magic_comment?(line)
        line.match?(/\A[ \t]*#.*(?:coding|encoding|frozen_string_literal|warn_indent|shareable_constant_value)[ \t]*:/i)
      end

      # Recognize only a directive-shaped leading clause, not Ruby operations
      # such as `reads = value`, `reads(:key)`, or `object.reads`.
      def self.effect_row_directive?(text)
        normalized = text.to_s.sub(/\s+#.*\z/, '').strip
        if (nondeterministic = normalized.match(/\Anondeterministic(?:\s+(.*))?\z/))
          argument = nondeterministic[1].to_s.lstrip
          return !argument.match?(/\A[=.(|&+*\/%^~<>-]/)
        end
        match = text.to_s.sub(/\s+#.*\z/, '').strip.match(/\A(?:needs|reads|writes|fails|yields)(?:\s+(.*))?\z/)
        return false unless match
        argument = match[1].to_s.lstrip
        !argument.match?(/\A[=.(|&+*\/%^~<>-]/)
      end

      def self.dialect_feature_error(source, dialect)
        level = DIALECT_LEVEL[dialect]
        return { code: 'RUBYVOW_DIALECT_UNSUPPORTED', message: "Unsupported RubyVow dialect #{dialect}", line: 1, column: 0 } unless level

        required = []
        tokens = Prism.lex(source).value.map(&:first)
        data_end = tokens.find { |token| token.type == :__END__ }&.location&.start_line
        tokens = tokens.take_while { |token| !data_end || token.location.start_line < data_end }
        method_lines = method_body_lines(tokens)
        tokens.each_with_index do |token, index|
          next unless token.type == :IDENTIFIER
          line = source.lines[token.location.start_line - 1].to_s.strip
          word = token.value
          need = if word == 'enum' && !method_lines.include?(token.location.start_line) && line.match?(/\Aenum\b/)
                   '1.1'
                 elsif word == 'verified' && tokens[(index + 1)..]&.find { |item| !%i[IGNORED_NEWLINE COMMENT].include?(item.type) }&.type == :KEYWORD_CLASS
                   '1.1'
                 elsif word == 'ghost' && line.match?(/\Aghost\s+[a-z_]\w*\s*=/)
                   '1.1'
                 elsif word == 'invariant' && !method_lines.include?(token.location.start_line) && line.match?(/\Ainvariant\s+.+/)
                   '1.1'
                 elsif word == 'machine' && !method_lines.include?(token.location.start_line) && line.match?(/\Amachine\b/)
                   '1.2'
                 elsif %w[ensures_commit ensures_rollback].include?(word) && line.match?(/\A(?:ensures_commit|ensures_rollback)\b/)
                   '1.2'
                 elsif word == 'linear' && line.match?(/(?:\A|:\s*)linear\s+[A-Z]\w*/)
                   '2.0'
                 elsif %w[owned readonly immutable].include?(word) &&
                       line.match?(/(?:\A|:\s*)(?:owned|readonly|immutable|linear)\s+[A-Z]\w*/)
                   '1.2'
                 elsif word == 'borrow' && line.match?(/\Aborrow\s+(?:mut\s+)?[a-z_]\w*/)
                   '1.2'
                 elsif word == 'record' && !method_lines.include?(token.location.start_line) && line.match?(/\Arecord\s+[A-Z]\w*\s*\(/)
                   '2.0'
                 elsif word == 'model' && !method_lines.include?(token.location.start_line) && line.match?(/\Amodel\s+[a-z_]\w*\s*->/)
                   '2.0'
                 elsif word == 'nondeterministic' && line.match?(/\Anondeterministic\s*(?:#.*)?\z/) &&
                       extension_clause_line?(source, token.location.start_line)
                   '1.2'
                 elsif word == 'yields' && line.match?(/\Ayields\s+(?:once|at_most_once|many)\s*(?:#.*)?\z/) &&
                       extension_clause_line?(source, token.location.start_line)
                   '1.2'
                 end
          required << [need, token.location.start_line, token.location.start_column] if need
        end
        needed = required.find { |version, _line, _column| DIALECT_LEVEL.fetch(version) > level }
        return nil unless needed

        version, line, column = needed
        { code: 'RUBYVOW_DIALECT_REQUIRED', message: "This RubyVow syntax requires dialect #{version} or later (selected #{dialect})", line: line, column: column }
      rescue StandardError
        { code: 'RUBYVOW_DIALECT_UNVERIFIABLE', message: 'RubyVow dialect feature scan failed', line: 1, column: 0 }
      end

      def self.method_body_lines(tokens)
        lines = {}
        in_method = false
        tokens.each do |token|
          next if %i[COMMENT NEWLINE IGNORED_NEWLINE].include?(token.type)
          if token.type == :KEYWORD_DEF
            in_method = true
          elsif token.type == :KEYWORD_END && in_method
            in_method = false
          elsif in_method
            lines[token.location.start_line] = true
          end
        end
        lines
      end

      def self.extension_clause_line?(source, line_number)
        lines = source.lines[0...line_number]
        active = false
        body_started = false
        signature_complete = false
        lines.each do |line|
          stripped = line.strip
          if stripped.match?(/\A(?:verified|total|checked|typed)\s+def\b/)
            active = true
            body_started = false
            signature_complete = stripped.include?('->')
          elsif active && stripped == 'end'
            active = false
          elsif active && !signature_complete && stripped.include?('->')
            signature_complete = true
          elsif active && !body_started && !stripped.empty? && !stripped.start_with?('#') &&
                signature_complete &&
                !stripped.match?(/\A(?:pure|nondeterministic|yields\b|no_raise|(?:needs|reads|writes|fails)\b|(?:requires|ensures|ensures_commit|ensures_rollback|decreases)\b|ensures_on\b|proof\b)/)
            body_started = true
          end
        end
        active && !body_started
      end

      def initialize(path, source, source_path: nil)
        @path = path
        @source = source.dup.force_encoding(Encoding::UTF_8)
        @source_path = source_path
      end

      def parse
        errors = []
        marker = self.class.version_marker(source)
        @dialect = marker && marker[:version]
        enum_declarations = {}
        unless source.valid_encoding?
          return Result.new([], [{ code: 'INVALID_UTF8', message: 'RubyVow source must be UTF-8', line: 1, column: 0 }])
        end
        return parse_comment_contracts(errors) if File.extname(path) == '.rb'
        return parse_sidecar_contracts(errors) if File.extname(path) == '.rbvs'
        unless marker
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
        unless DIALECTS.include?(dialect)
          return Result.new([], [{ code: 'RUBYVOW_DIALECT_UNSUPPORTED', message: "Unsupported RubyVow dialect #{dialect}", line: marker[:line], column: 0 }])
        end
        if (feature_error = self.class.dialect_feature_error(source, dialect))
          return Result.new([], [feature_error])
        end
        @source_lines = source.lines
        @line_start_offsets = [0]
        @source_lines.each { |line| @line_start_offsets << @line_start_offsets.last + line.bytesize }
        @tokens_by_line = Prism.lex(source).value.map(&:first).group_by { |token| token.location.start_line }
        all_tokens = @tokens_by_line.values.flatten.sort_by { |token| token.location.start_offset }
        @data_end_line = all_tokens.find { |token| token.type == :__END__ }&.location&.start_line
        @opaque_lexical_ranges = lexical_opaque_ranges(all_tokens)
        @lexically_masked_source = mask_lexical_ranges
        @masked_lines = @lexically_masked_source.lines
        begin
          enum_declarations = Analysis::Enums.parse(lexically_masked_source)
        rescue ArgumentError => e
          errors << { code: 'INVALID_ENUM', message: e.message, line: 1, column: 0 }
        end
        methods = []
        lines = @source_lines
        scan_lines = lexically_masked_lines(lines)
        @types = parse_type_declarations(scan_lines, errors)
        records = parse_record_declarations(scan_lines, errors, enum_declarations)
        @records = records
        @verified_class_names = scan_lines.filter_map do |line|
          match = line.match(/^\s*verified\s+class\s+([A-Z]\w*(?:::[A-Z]\w*)*)\b(?:\s*<\s*[A-Z]\w*(?:::[A-Z]\w*)*)?\s*(?:#.*)?$/)
          match && match[1]
        end.uniq
        exceptions = parse_exception_declarations(scan_lines, errors)
        @exceptions = exceptions
        machines = Analysis::StateMachine.parse(lexically_masked_source, errors: errors)
        @specfuns = parse_specfuns(scan_lines, errors)
        i = 0
        klass = nil
        while i < scan_lines.length
          line = scan_lines[i]
          if (m = line.match(/^\s*(?:verified\s+)?class\s+([A-Z]\w*(?:::[A-Z]\w*)*)\s*(?:<\s*[A-Z]\w*(?:::[A-Z]\w*)*)?\s*(?:#.*)?$/))
            klass = m[1]
          elsif line.match?(/^\s*end\s*(?:#.*)?$/)
            klass = nil if klass
          end
          m, header_end, header_error = method_header_at(scan_lines, i)
          if header_error
            errors << header_error
          elsif m
            method, next_i, err = read_method(lines, i, m, klass, header_end: header_end)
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
        Result.new(methods.reject { |m| duplicates.include?(m[:target]) }, errors, enum_declarations, records, exceptions, machines)
      end

      private

      # The version directive may follow a shebang and Ruby magic comments,
      # but it must remain in the leading comment block. This keeps ordinary
      # Ruby source opaque and makes the opt-in unambiguous.
      def magic_comment?(line)
        self.class.magic_comment?(line)
      end

      # Keep line based extension grammars from treating heredoc, string,
      # regular expression, and __END__ data as declarations. Prism supplies
      # the lexical boundaries while preserving every original line number.
      def lexically_masked_lines(lines)
        @masked_lines || lines
      end

      def lexically_masked_source
        @lexically_masked_source || source
      end

      def opaque_lexical_line?(number)
        original = @source_lines&.[](number - 1).to_s
        masked = @masked_lines&.[](number - 1).to_s
        !original.strip.empty? && masked.strip.empty?
      end

      # Keep code around a literal on the same line (for example an ensures
      # clause) while blanking literal bytes. A line wide mask can silently
      # erase a real clause or method header.
      def lexical_opaque_ranges(tokens)
        ranges = []
        literal_stack = []
        heredoc_stack = []
        tokens.each do |token|
          type = token.type
          if %i[STRING_BEGIN REGEXP_BEGIN].include?(type)
            literal_stack << [token.location.start_offset, token.location.start_line]
          elsif %i[STRING_END REGEXP_END].include?(type)
            start_offset, start_line = literal_stack.pop
            if start_offset && token.location.end_line > start_line
              ranges << [start_offset, token.location.end_offset]
            end
          elsif type == :HEREDOC_START
            # Heredocs have their own stack: their end token must never pop a
            # surrounding percent literal or interpolated quoted string.
            heredoc_stack << token.location.start_line
          elsif type == :HEREDOC_END
            start_line = heredoc_stack.pop
            if start_line && start_line < token.location.start_line
              first_body_offset = @line_start_offsets[start_line] || source.bytesize
              ranges << [first_body_offset, token.location.end_offset]
            end
          end
        end
        ranges
      end

      def mask_lexical_ranges
        bytes = source.bytes
        ranges = @opaque_lexical_ranges.dup
        if @data_end_line
          end_offset = @line_start_offsets[@data_end_line - 1] || source.bytesize
          ranges << [end_offset, bytes.length]
        end
        ranges.each do |start_offset, end_offset|
          (start_offset...end_offset).each do |offset|
            bytes[offset] = 32 unless [10, 13].include?(bytes[offset])
          end
        end
        bytes.pack('C*').force_encoding(Encoding::UTF_8)
      end

      def source_code_line?(number)
        !(@data_end_line && number >= @data_end_line) && !opaque_lexical_line?(number)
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
          next unless line.match?(/^\s*(?:verified|total)\s+def\s+(?:self\.)?[a-zA-Z_]\w*[!?=]?(?:\[[^\]]+\])?\s*\(/)
          close = ((index + 1)...lines.length).find { |cursor| lines[cursor].strip == 'end' }
          next unless close
          ((index + 1)...close).each { |cursor| body_lines[cursor] = true }
        end
        body_lines
      end

      def method_header_at(lines, start)
        first = lines[start].to_s
        start_column = first.bytesize - first.lstrip.bytesize
        prefix = first.match(/^\s*(verified|total)\s+def\s+(?:self\.)?[a-zA-Z_]\w*[!?=]?(?:\[[^\]]+\])?\s*\(/)
        return [nil, nil, nil] unless prefix || first.match?(/^\s*(verified|total)\s+def\b/)

        depth = 0
        opened = false
        parts = []
        last = start
        (start...lines.length).each do |index|
          line = lines[index].to_s
          break if index > start && line.match?(/^\s*(?:end|verified\s+def|total\s+def)\b/)

          parts << line.strip
          line.each_char do |character|
            if character == '('
              depth += 1
              opened = true
            elsif character == ')' && opened
              depth -= 1
              if depth.zero?
                last = index
                normalized = parts.join(' ')
                match = normalized.match(/^\s*(?<mode>verified|total)\s+def\s+(?<singleton>self\.)?(?<name>[a-zA-Z_]\w*[!?=]?)(?:\[(?<generic_parameters>[^\]]+)\])?\((?<parameters>.*?)\)\s*->\s*(?<return_type>[\w:?\[\], ]+)\s*$/)
                return [match, last, nil] if match

                return [nil, nil, err('MALFORMED_METHOD_SIGNATURE', 'Expected a typed method signature with a return type on the closing parameter line', start, start_column)]
              end
            end
          end
          last = index
        end

        [nil, nil, err('MALFORMED_METHOD_SIGNATURE', 'Unclosed or malformed typed method parameter list', start, start_column)]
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
        impl = File.binread(implementation_path).force_encoding(Encoding::UTF_8)
        parsed = Prism.parse(impl)
        unless parsed.success?
          result = Result.new([], parsed.errors.map { |e| { code: 'RUBY_SYNTAX', message: e.message, line: e.location.start_line, column: e.location.start_column } })
          result.implementation_source = impl
          return result
        end
        defs = []
        walk_defs(parsed.value, nil, defs)
        inline = self.class.new(implementation_path, impl).parse
        errors.concat(Array(inline.errors))
        inline_targets = Array(inline.methods).map { |method| method[:target] }.uniq
        methods = []
        lines = source.lines
        lines.each_with_index do |line, ix|
          next unless line.match?(/^\s*spec\b/)
          spec = line.match(/^\s*spec\s+([A-Z]\w*(?:::[A-Z]\w*)*[.#][a-zA-Z_]\w*[!?=]?)\s*$/)
          unless spec
            errors << { code: 'INVALID_SIDECAR_TARGET',
                        message: 'Sidecar target must be a fully qualified constant with # or . method kind',
                        line: ix + 1, column: 0 }
            next
          end
          target = spec[1]
          j = ix + 1
          while j < lines.length && lines[j].strip.empty?; j += 1; end
          sig = lines[j]&.match(/^\s*(verified|total)\s+\((.*?)\)\s*->\s*(.+?)\s*$/)
          unless sig
            errors << { code: 'INVALID_SIDECAR', message: 'Expected a verified typed signature after spec target', line: j + 1, column: 0 }
            next
          end
          mode, params_text, return_type = sig.captures
          if inline_targets.include?(target)
            errors << { code: 'DUPLICATE_CONTRACT_SOURCE',
                        message: "#{target} has both implementation comments and a .rbvs contract", line: ix + 1, column: 0 }
          end
          clauses = []
          j += 1
          while j < lines.length && lines[j].strip != 'end'
            clause_line = j + 1
            text, j, closed = logical_contract_text(lines, j)
            text = text.strip
            unless closed
              errors << { code: 'UNTERMINATED_CONTRACT_EXPRESSION', message: 'Parenthesized contract expression is not closed', line: clause_line, column: 0 }
            end
            if text == 'pure'
              clauses << { kind: 'pure', text: '', line: clause_line }
            elsif (c = parse_effect_clause(text, clause_line, errors))
              clauses << c
            elsif (c = text.match(/\A(requires|ensures)\s+(.+)\z/))
              clauses << { kind: c[1], text: c[2], line: clause_line }
            elsif !text.empty? && !text.start_with?('#')
              errors << { code: 'UNSUPPORTED_CLAUSE', message: "Unsupported sidecar clause: #{text}", line: clause_line, column: 0 }
            end
            j += 1
          end
          validate_pure_effect_rows(clauses, errors)
          known_types = contract_type_declarations
          params = parse_contract_parameters(params_text)
          parsed_return = parse_type_annotation(return_type.strip)
          target_parts = target.match(/\A(.+)([.#])([^.#]+)\z/)
          target_class, separator, target_name = target_parts.captures
          wants_singleton = separator == '.'
          dynamic_matches = defs.select do |definition|
            definition[:dynamic_definition] && definition[:class_name] == target_class &&
              definition[:name] == target_name
          end
          unless dynamic_matches.empty?
            code = dynamic_matches.any? { |definition| definition[:dynamic_receiver] } ?
              'DYNAMIC_METHOD_RECEIVER' : 'DYNAMIC_METHOD_DEFINITION'
            errors << { code: code,
                        message: 'Implementation target is created in a dynamic or conditionally executed scope',
                        line: ix + 1, column: 0 }
            next
          end
          matches = defs.select do |definition|
            !definition[:dynamic_definition] && definition[:class_name] == target_class && definition[:name] == target_name &&
              definition[:singleton] == wants_singleton
          end
          if matches.empty?
            same_name = defs.any? do |definition|
              definition[:class_name] == target_class && definition[:name] == target_name
            end
            code = if same_name
                     'TARGET_METHOD_KIND_MISMATCH'
                   else
                     'TARGET_NOT_FOUND'
                   end
            detail = if same_name
                       'Implementation method kind differs from the .rbvs target'
                     else
                       "No implementation for #{target}"
                     end
            errors << { code: code, message: detail, line: ix + 1, column: 0 }
            next
          elsif matches.length > 1
            errors << { code: 'DUPLICATE_IMPLEMENTATION_TARGET',
                        message: "Multiple implementation definitions match #{target}", line: ix + 1, column: 0 }
            next
          end
          definition = matches.first
          unless params.all? && parsed_return && parsed_return[:ownership].nil?
            errors << { code: 'INVALID_TYPE_ANNOTATION', message: 'Expected a supported named, nullable, or generic type annotation', line: j + 1, column: 0 }
            next
          end
          unless definition[:params].is_a?(Array) && definition[:params] == params.map { |parameter| parameter[:name] }
            errors << { code: 'SIDECAR_PARAMETER_MISMATCH',
                        message: "Parameter names or order differ from implementation #{target}", line: j + 1, column: 0 }
            next
          end
          unknown = (params.map { |p| p[:type] } + [parsed_return[:type]]).find do |type|
            !Analysis::Types.known_type?(type, known_types)
          end
          if unknown
            errors << { code: 'UNKNOWN_TYPE', message: "Unknown method type #{unknown}", line: j + 1, column: 0 }
            next
          end
          body = definition[:body]
          body_parse = body && Prism.parse(body)
          unless body_parse&.success? && body_parse.value.statements.body.length == 1 || yield_body_valid?(body)
            errors << { code: 'UNSUPPORTED_BODY', message: 'Expected one supported expression in implementation body', line: definition[:line], column: 0 }
            next
          end
          methods << { mode: mode, target: target, name: definition[:name], class_name: definition[:class_name], singleton: definition[:singleton],
                       params: params, return_type: parsed_return[:type], return_ownership: parsed_return[:ownership], types: known_types,
                       clauses: clauses, body: body.strip,
                       body_line: definition[:line] + 1, header_line: j + 1, sidecar: true }
        end
        duplicates = methods.group_by { |m| m[:target] }.select { |_target, defs| defs.length > 1 }.keys
        duplicates.each do |target|
          line_no = methods.select { |m| m[:target] == target }.last[:header_line]
          errors << { code: 'DUPLICATE_TARGET', message: "Multiple contracts or definitions for #{target}", line: line_no, column: 0 }
        end
        result = Result.new(methods.reject { |m| duplicates.include?(m[:target]) }, errors)
        result.implementation_source = impl
        result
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
            clause_line = cursor
            content, cursor, closed = logical_comment_contract_text(comments, cursor)
            content = content.strip
            unless closed
              errors << { code: 'UNTERMINATED_CONTRACT_EXPRESSION', message: 'Parenthesized contract expression is not closed', line: clause_line, column: 0 }
            end
            if content == 'pure'
              clauses << { kind: 'pure', text: '', line: clause_line }
            elsif (c = parse_effect_clause(content, clause_line, errors))
              clauses << c
            elsif (c = content.match(/\A(requires|ensures)\s+(.+)\z/))
              clauses << { kind: c[1], text: c[2], line: clause_line }
            else
              errors << { code: 'UNKNOWN_CLAUSE', message: "Unrecognized comment contract clause #{content.split.first}", line: clause_line, column: 0 }
            end
            cursor += 1
          end
          validate_pure_effect_rows(clauses, errors)
          contracts << { line: line_no, end_line: cursor - 1, mode: first[1], params: first[2], return_type: first[3].strip, clauses: clauses }
        end
        defs, lexical_scopes = comment_contract_definitions(parsed.value)
        methods = contracts.filter_map do |contract|
          contract_scope = lexical_scopes.select do |scope|
            scope[:start_line] <= contract[:line] && contract[:line] <= scope[:end_line]
          end.sort_by { |scope| [scope[:start_line], -scope[:end_line]] }.map { |scope| scope[:node].object_id }
          adjacent = defs.select do |definition|
            definition[:line] == contract[:end_line] + 1 && definition[:scope] == contract_scope
          end
          unless adjacent.one?
            errors << { code: 'ORPHAN_ANNOTATION', message: 'Comment contract is not attached to a method definition', line: contract[:line], column: 0 }
            next
          end
          definition = adjacent.first
          known_types = contract_type_declarations
          params = parse_contract_parameters(contract[:params])
          parsed_return = parse_type_annotation(contract[:return_type])
          unless params.all? && params.map { |parameter| parameter[:name] } == definition[:parameter_names]
            errors << { code: 'ANNOTATION_SIGNATURE_MISMATCH', message: 'Comment contract parameter names must match the adjacent Ruby method signature in order', line: contract[:line], column: 0 }
            next
          end
          unless parsed_return && parsed_return[:ownership].nil?
            errors << { code: 'INVALID_TYPE_ANNOTATION', message: 'Expected a supported named, nullable, or generic type annotation', line: contract[:line], column: 0 }
            next
          end
          unknown = (params.map { |p| p[:type] } + [parsed_return[:type]]).find do |type|
            !Analysis::Types.known_type?(type, known_types)
          end
          if unknown
            errors << { code: 'UNKNOWN_TYPE', message: "Unknown method type #{unknown}", line: contract[:line], column: 0 }
            next
          end
          body = definition[:body]
          unless body
            errors << { code: 'UNSUPPORTED_BODY', message: 'Expected a nonempty method body', line: definition[:line], column: 0 }
            next
          end
          body_parse = Prism.parse(body)
          unless body_parse.success? && body_parse.value.statements.body.length == 1 || yield_body_valid?(body)
            errors << { code: 'UNSUPPORTED_BODY', message: 'Expected one supported expression in method body', line: definition[:line], column: 0 }
            next
          end
          {
            mode: contract[:mode], target: definition[:target], name: definition[:name], class_name: definition[:class_name],
            singleton: definition[:singleton], params: params, return_type: parsed_return[:type], return_ownership: parsed_return[:ownership],
            types: known_types, clauses: contract[:clauses],
            body: body.strip, body_line: definition[:line] + 1, header_line: contract[:line]
          }
        end
        duplicates = methods.group_by { |m| m[:target] }.select { |_target, defs| defs.length > 1 }.keys
        duplicates.each do |target|
          line_no = methods.select { |m| m[:target] == target }.last[:header_line]
          errors << { code: 'DUPLICATE_TARGET', message: "Multiple contracts or definitions for #{target}", line: line_no, column: 0 }
        end
        Result.new(methods.reject { |m| duplicates.include?(m[:target]) }, errors)
      end

      # Comments are not nodes in Prism's AST. Attach them only to a method
      # immediately following the complete annotation block in the same lexical
      # scope, so a distant or nested definition cannot inherit a contract.
      def comment_contract_definitions(root)
        definitions = []
        scopes = []
        walk = lambda do |node, scope_path, klass|
          return unless node.respond_to?(:child_nodes)
          current_class = klass
          if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
            current_class = node.constant_path&.location&.slice
          end
          if lexical_scope_node?(node)
            location = node.location
            scopes << { node: node, start_line: location.start_line, end_line: location.end_line }
          end
          if node.is_a?(Prism::DefNode)
            singleton = node.receiver.is_a?(Prism::SelfNode)
            definitions << { node: node, line: node.location.start_line,
                             scope: scope_path.map(&:object_id), parameter_names: ruby_parameter_names(node),
                             name: node.name.to_s, class_name: current_class, singleton: singleton,
                             target: [current_class, singleton ? '.' : '#', node.name].compact.join,
                             body: node.body&.location&.slice }
          end
          nested_path = lexical_scope_node?(node) ? scope_path + [node] : scope_path
          node.child_nodes.compact.each { |child| walk.call(child, nested_path, current_class) }
        end
        walk.call(root, [], nil)
        [definitions, scopes]
      end

      def lexical_scope_node?(node)
        node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode) ||
          node.is_a?(Prism::SingletonClassNode) || node.is_a?(Prism::DefNode) ||
          node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode)
      end

      def ruby_parameter_names(definition)
        parameters = definition.parameters
        return [] unless parameters
        nodes = parameters.child_nodes.compact
        supported = nodes.all? do |node|
          node.is_a?(Prism::RequiredParameterNode) || node.is_a?(Prism::RequiredKeywordParameterNode)
        end
        return [:unsupported_signature] unless supported
        nodes.map { |node| node.name.to_s }
      end

      def walk_defs(node, klass, out, singleton_scope: nil, dynamic_scope: false)
        return unless node.respond_to?(:child_nodes)
        if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
          constant = constant_node_name(node.constant_path)
          current = qualify_sidecar_constant(constant, klass)
          node.child_nodes.compact.each do |child|
            walk_defs(child, current, out, dynamic_scope: dynamic_scope)
          end
          return
        end
        if node.is_a?(Prism::SingletonClassNode)
          target = sidecar_singleton_target(node.expression, klass)
          node.child_nodes.compact.each do |child|
            next if child.equal?(node.expression)
            walk_defs(child, klass, out, singleton_scope: target, dynamic_scope: dynamic_scope)
          end
          return
        end
        if node.is_a?(Prism::DefNode)
          receiver = node.receiver
          if receiver.is_a?(Prism::SelfNode)
            definition_class = klass
            singleton = true
          elsif (explicit_class = constant_node_name(receiver))
            definition_class = qualify_sidecar_constant(explicit_class, klass)
            singleton = true
          elsif receiver || singleton_scope == :dynamic
            out << { name: node.name.to_s, class_name: klass, singleton: nil,
                     dynamic_receiver: true, dynamic_definition: true,
                     params: ruby_parameter_names(node),
                     line: node.location.start_line, body: node.body&.location&.slice }
            return
          elsif singleton_scope
            definition_class = singleton_scope
            singleton = true
          else
            definition_class = klass
            singleton = false
          end
          parameters = ruby_parameter_names(node)
          out << { name: node.name.to_s, class_name: definition_class, singleton: singleton,
                   target: [definition_class, singleton ? '.' : '#', node.name].compact.join,
                   params: parameters, dynamic_definition: dynamic_scope,
                   dynamic_receiver: dynamic_scope &&
                     ((receiver && !receiver.is_a?(Prism::SelfNode) && !constant_node_name(receiver)) || singleton_scope == :dynamic),
                   line: node.location.start_line, body: node.body&.location&.slice }
          node.child_nodes.compact.each do |child|
            walk_defs(child, klass, out, singleton_scope: singleton_scope, dynamic_scope: true)
          end
          return
        end
        # Only statically nested declaration containers are traversed. A `def`
        # nested in a method, block, or conditional would be created at runtime
        # and cannot serve as a stable sidecar target without loading the file.
        declaration_container = node.is_a?(Prism::ProgramNode) || node.is_a?(Prism::StatementsNode) ||
          node.is_a?(Prism::BeginNode)
        node.child_nodes.compact.each do |child|
          walk_defs(child, klass, out, singleton_scope: singleton_scope,
            dynamic_scope: dynamic_scope || !declaration_container)
        end
      end

      def constant_node_name(node)
        case node
        when Prism::ConstantReadNode
          node.name.to_s
        when Prism::ConstantPathNode
          return "::#{node.name}" if node.parent.nil?
          parent = constant_node_name(node.parent)
          name = node.name.to_s
          return nil unless parent && !name.empty?
          "#{parent}::#{name}"
        else
          nil
        end
      end

      def qualify_sidecar_constant(name, lexical_scope)
        return lexical_scope unless name
        absolute = name.start_with?('::')
        normalized = name.sub(/\A::/, '')
        return normalized if absolute || normalized.include?('::')
        lexical_scope ? "#{lexical_scope}::#{normalized}" : normalized
      end

      def sidecar_singleton_target(expression, lexical_scope)
        return lexical_scope || :dynamic if expression.is_a?(Prism::SelfNode)
        name = constant_node_name(expression)
        return qualify_sidecar_constant(name, lexical_scope) if name
        :dynamic
      end

      def split_type_list(text)
        parts = []
        depth = 0
        start = 0
        text.to_s.each_char.with_index do |char, index|
          depth += 1 if char == '['
          depth -= 1 if char == ']'
          if char == ',' && depth.zero?
            parts << text[start...index]
            start = index + 1
          end
        end
        parts << text[start..]
        parts.reject { |part| part.strip.empty? }
      end

      def parse_type_annotation(text)
        match = text.to_s.strip.match(/\A(?:(owned|readonly|immutable)\s+)?(.+)\z/)
        return nil unless match
        type = match[2].strip
        return nil unless Analysis::Types.parse_type(type)
        { ownership: match[1], type: type }
      end

      def parse_contract_parameters(text, allow_ownership: false)
        split_type_list(text).map do |item|
          match = item.strip.match(/\A([a-z_]\w*)\s*:\s*(.+)\z/)
          next nil unless match
          annotation = parse_type_annotation(match[2])
          next nil unless annotation
          next nil if annotation[:ownership] && !allow_ownership
          { name: match[1], type: annotation[:type], ownership: annotation[:ownership] }
        end
      end

      def parse_generic_parameters(text, line_index)
        return { parameters: [], error: nil } if text.nil?
        parameters = split_type_list(text).map do |item|
          match = item.strip.match(/\A([A-Z]\w*)(?:\s*:\s*([A-Z]\w*(?:::[A-Z]\w*)*))?\z/)
          next nil unless match
          next nil if %w[Integer Bool String Unit].include?(match[1])
          { name: match[1], constraint: match[2] }
        end
        return { parameters: [], error: err('INVALID_GENERIC_PARAMETER', 'Expected method type parameters as T or T: Service', line_index, 0) } if parameters.empty? || parameters.any?(&:nil?)
        { parameters: parameters, error: nil }
      end

      # Symbol is admitted only as a scalar leaf in ownership graph types.
      # The expression proof backend does not assign Symbol an SMT sort, so
      # this must not widen ordinary verification's known scalar types.
      def known_ownership_type?(type, declarations)
        return true if Analysis::Types.known_type?(type, declarations)
        node = Analysis::Types.parse_type(type)
        return false unless node
        case node[:kind]
        when :nullable
          known_ownership_type_node?(node[:inner], declarations)
        when :generic
          arity = { 'Array' => 1, 'Hash' => 2 }[node[:name]]
          arity && node[:args].length == arity && node[:args].all? do |argument|
            known_ownership_type_node?(argument, declarations)
          end
        when :name
          node[:name] == 'Symbol'
        when :nil
          true
        else
          false
        end
      end

      def known_ownership_type_node?(node, declarations)
        Analysis::Types.known_type?(Analysis::Types.format_type(node), declarations) ||
          (node[:kind] == :name && node[:name] == 'Symbol') ||
          (node[:kind] == :nullable && known_ownership_type_node?(node[:inner], declarations)) ||
          (node[:kind] == :generic &&
            { 'Array' => 1, 'Hash' => 2 }.fetch(node[:name], nil) == node[:args].length &&
            node[:args].all? { |argument| known_ownership_type_node?(argument, declarations) })
      end

      def contract_type_declarations
        known = (@types || {}).merge(@records || {})
        Array(@verified_class_names).each { |name| known[name] ||= { kind: 'class' } }
        known
      end

      def read_method(lines, start, header, klass, header_end: start)
        mode = header[:mode]
        singleton = header[:singleton]
        name = header[:name]
        params_text = header[:parameters]
        return_type = header[:return_type]
        generic_result = parse_generic_parameters(header[:generic_parameters], start)
        return [nil, start, generic_result[:error]] if generic_result[:error]
        generic_parameters = generic_result[:parameters]
        service_constraints = generic_parameters.filter_map { |parameter| parameter[:constraint] }.uniq
        params = parse_contract_parameters(params_text, allow_ownership: true)
        return [nil, start, err('UNSUPPORTED_PARAMETERS', 'Only required typed keyword parameters are supported', start, 0)] unless params.all?
        header_location = { line: start + 1, column: lines[start].bytesize - lines[start].lstrip.bytesize,
                            end_line: header_end + 1, end_column: lines[header_end].to_s.chomp.bytesize }
        parameter_locations = params.filter_map do |parameter|
          parameter_name = parameter.fetch(:name)
          found = (start..header_end).find do |index|
            lines[index].to_s.match?(/\b#{Regexp.escape(parameter_name)}\s*:/)
          end
          next unless found
          match = lines[found].to_s.match(/\b#{Regexp.escape(parameter_name)}\s*:/)
          { name: parameter_name, line: found + 1, column: match.begin(0) }
        end
        parsed_return = parse_type_annotation(return_type.strip)
        return [nil, start, err('INVALID_TYPE_ANNOTATION', 'Return type annotation is malformed', start, 0)] unless parsed_return
        known_types = (@types || {}).merge(@records || {})
        Array(@verified_class_names).each { |name| known_types[name] ||= { kind: 'class' } }
        generic_parameters.each { |parameter| known_types[parameter[:name]] = { kind: 'typevar', constraint: parameter[:constraint] } }
        unknown_parameter = params.find do |parameter|
          known = if parameter[:ownership]
                    known_ownership_type?(parameter[:type], known_types)
                  else
                    Analysis::Types.known_type?(parameter[:type], known_types)
                  end
          !known
        end
        unknown = unknown_parameter&.dig(:type)
        unknown ||= parsed_return[:type] unless Analysis::Types.known_type?(parsed_return[:type], known_types)
        if unknown
          return [nil, start, err('UNKNOWN_TYPE', "Unknown method type #{unknown}", start, 0)]
        end
        supported_ownership = lambda do |type, ownership = nil|
          base = type.to_s.delete_suffix('?').split('[', 2).first
          return true unless ownership
          DIALECT_LEVEL.fetch(@dialect, -1) >= DIALECT_LEVEL['1.2'] &&
            (%w[Integer Bool String Array Hash].include?(base) || @types&.key?(base) || @records&.key?(base) || @verified_class_names&.include?(base))
        end
        if params.any? { |p| !supported_ownership.call(p[:type], p[:ownership]) } ||
           !supported_ownership.call(parsed_return[:type], parsed_return[:ownership])
          return [nil, start, err('UNSUPPORTED_TYPES', 'The verification kernel supports Integer and Bool parameters and results', start, 0)]
        end
        clauses = []
        contract_error = nil
        body = []
        body_control_depth = 0
        i = header_end + 1
        while i < lines.length
          if @data_end_line && i + 1 >= @data_end_line
            break
          end
          unless source_code_line?(i + 1)
            text = lines[i].strip
            body << { text: text, line: i + 1,
                      column: lines[i].bytesize - lines[i].lstrip.bytesize } unless text.empty?
            i += 1
            next
          end
          text = lines[i].strip
          line_delta = ruby_block_delta(text)
          if body_control_depth.positive?
            body_control_depth += line_delta
            body.last[:text] << "\n#{text}"
          elsif text == 'end'
            break
          elsif line_delta.positive?
            raw_body_line = lines[i]
            body << { text: text, line: i + 1, column: raw_body_line.bytesize - raw_body_line.lstrip.bytesize }
            body_control_depth = line_delta
          elsif body.empty? && self.class.effect_row_directive?(text)
            c = parse_effect_clause(text, i + 1, effect_errors = [])
            return [nil, i, effect_errors.first] if effect_errors.any?
            clauses << c if c
          elsif text.match?(/\A(?:requires|ensures|ensures_commit|ensures_rollback|decreases|ensures_on)\b/)
            clause_line = i + 1
            text, clause_end, closed = logical_contract_text(lines, i)
            text = text.strip
            unless closed
              contract_error ||= err('UNTERMINATED_CONTRACT_EXPRESSION', 'Parenthesized contract expression is not closed', i, 0)
            end
            if (c = text.match(/\A(requires|ensures|ensures_commit|ensures_rollback|decreases)\s+(.+)\z/))
              clauses << { kind: c[1], text: c[2], line: clause_line }
            elsif (c = text.match(/\Aensures_on\s+([A-Z]\w*(?:::[A-Z]\w*)*)\s*,\s*(.+)\z/))
              clauses << { kind: 'ensures_on', exception: c[1], text: c[2], line: clause_line }
            else
              raw_body_line = lines[i]
              body << { text: text, line: clause_line, column: raw_body_line.bytesize - raw_body_line.lstrip.bytesize }
            end
            i = clause_end
          elsif text == 'no_raise'
            clauses << { kind: 'no_raise', text: '', line: i + 1 }
          elsif text.match?(/\Aensuers\b/)
            return [nil, i, err('UNKNOWN_CLAUSE', "Unrecognized contract clause #{text.split.first}", i, 0)]
          elsif text == 'pure'
            clauses << { kind: 'pure', text: '', line: i + 1 }
          elsif (proof = text.match(/\Aproof\s+lean\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+)\z/))
            if clauses.any? { |clause| clause[:kind] == 'proof' }
              return [nil, i, err('DUPLICATE_PROOF_DECLARATION', 'A method may declare only one explicit Lean proof', i, 0)]
            end
            clauses << { kind: 'proof', backend: 'lean', theorem: proof[1], line: i + 1 }
          elsif text.match?(/\Aproof\b/)
            return [nil, i, err('INVALID_PROOF_DECLARATION', 'Expected proof lean Namespace.theorem', i, 0)]
          elsif text.empty? || text.start_with?('#')
            # Ignore blank and comment lines in the method body.
          else
            raw_body_line = lines[i]
            body << { text: text, line: i + 1, column: raw_body_line.bytesize - raw_body_line.lstrip.bytesize }
          end
          i += 1
        end
        return [nil, i, err('UNCLOSED_METHOD', 'Method has no closing end', start, 0)] if i >= lines.length
        allowed = %w[requires ensures ensures_commit ensures_rollback decreases fails ensures_on no_raise needs reads writes nondeterministic yields proof]
        bad = clauses.find { |c| !allowed.include?(c[:kind]) && c[:kind] != 'pure' }
        return [nil, i, err('UNSUPPORTED_CLAUSE', "Unsupported clause #{bad[:kind]}", bad[:line] - 1, 0)] if bad
        if clauses.any? { |clause| clause[:kind] == 'proof' } && !%w[verified total].include?(mode)
          return [nil, i, err('PROOF_MODE_UNSUPPORTED', 'Explicit Lean proofs are supported only for verified or total methods', start, 0)]
        end
        validate_pure_effect_rows(clauses, pure_errors = [])
        return [nil, i, pure_errors.first] if pure_errors.any?
        return [nil, i, err('CONTRADICTORY_EXIT_DECLARATION', 'no_raise cannot be combined with fails', start, 0)] if clauses.any? { |c| c[:kind] == 'no_raise' } && clauses.any? { |c| c[:kind] == 'fails' && c[:text] != 'none' }
        exception_only = clauses.any? { |c| c[:kind] == 'fails' && c[:text] != 'none' } && clauses.any? { |c| c[:kind] == 'ensures_on' }
        return [nil, i, err('MISSING_ENSURES', 'A verified method needs ensures or a complete exception-only contract', start, 0)] unless contract_error || clauses.any? { |c| c[:kind] == 'ensures' } || exception_only
        if exception_only
          failures = clauses.select { |c| c[:kind] == 'fails' && c[:text] != 'none' }.flat_map { |c| c[:text].split(',').map(&:strip) }
          exception_posts = clauses.select { |c| c[:kind] == 'ensures_on' }.map { |c| c[:exception] }
          missing = failures - exception_posts
          extra = exception_posts - failures
          return [nil, i, err('MISSING_EXCEPTION_POST', "Missing ensures_on for #{missing.join(', ')}", start, 0)] unless missing.empty?
          return [nil, i, err('UNDECLARED_EXCEPTION', "ensures_on names undeclared exception #{extra.first}", start, 0)] unless extra.empty?
        end
        if body.length != 1
          complete_body = body.map { |part| part[:text] }.join("\n")
          complete_parse = Prism.parse(complete_body)
          if clauses.any? { |clause| clause[:kind] == 'yields' } || yield_body_valid?(complete_body) || unchecked_body_valid?(complete_body) || control_flow_body_valid?(complete_body)
            target = [klass, singleton ? '.' : '#', name].compact.join
            return [{ mode: mode, target: target, name: name, class_name: klass, singleton: !!singleton,
                      params: params, return_type: return_type.strip, return_ownership: parsed_return&.dig(:ownership),
                      types: @types || {}, records: @records || {}, exceptions: @exceptions || {}, specfuns: @specfuns || {},
                      clauses: clauses, body: complete_body, body_line: body.first&.dig(:line),
                      header_line: start + 1, header_end_line: header_end + 1,
                      header_location: header_location, parameter_locations: parameter_locations,
                      type_parameters: generic_parameters, service_constraints: service_constraints,
                      unsupported_body: true, control_flow_supported: true }, i, nil]
          end
          target = [klass, singleton ? '.' : '#', name].compact.join
          method = { mode: mode, target: target, name: name, class_name: klass, singleton: !!singleton,
                     params: params, return_type: return_type.strip, return_ownership: parsed_return&.dig(:ownership), types: @types || {}, records: @records || {}, exceptions: @exceptions || {}, specfuns: @specfuns || {},
                     clauses: clauses, body: body.map { |part| part[:text] }.join("\n"), body_line: body.first&.dig(:line),
                     header_line: start + 1, header_end_line: header_end + 1,
                     header_location: header_location, parameter_locations: parameter_locations,
                     type_parameters: generic_parameters, service_constraints: service_constraints,
                     unsupported_body: true }
          return [method, i, err('UNSUPPORTED_BODY', 'Expected one expression as the method body', start, 0)]
        end
        # Prism parses the Ruby body independently. Contract expressions are parsed by
        # the restricted RubyVow expression parser, never evaluated as Ruby.
        parsed = Prism.parse(body.first[:text])
        if !parsed.success? && !yield_body_valid?(body.first[:text]) && !unchecked_body_valid?(body.first[:text])
          syntax_error = parsed.errors.first
          return [nil, i, err('RUBY_SYNTAX', syntax_error.message, body.first[:line] - 1,
                              body.first.fetch(:column, 0) + syntax_error.location.start_offset)]
        end
        target = [klass, singleton ? '.' : '#', name].compact.join
        [
          { mode: mode, target: target, name: name, class_name: klass, singleton: !!singleton,
            params: params, return_type: return_type.strip, return_ownership: parsed_return&.dig(:ownership), types: @types || {}, records: @records || {}, exceptions: @exceptions || {}, specfuns: @specfuns || {}, clauses: clauses, body: body.first[:text],
            body_line: body.first[:line], header_line: start + 1, header_end_line: header_end + 1,
            header_location: header_location, parameter_locations: parameter_locations,
            type_parameters: generic_parameters, service_constraints: service_constraints }, i, contract_error
        ]
      end

      def ruby_block_delta(text)
        tokens = Prism.lex(text).value.map(&:first)
        openers = %i[KEYWORD_IF KEYWORD_UNLESS KEYWORD_CASE KEYWORD_BEGIN KEYWORD_WHILE KEYWORD_UNTIL KEYWORD_FOR KEYWORD_DO KEYWORD_DEF KEYWORD_CLASS KEYWORD_MODULE]
        tokens.count { |token| openers.include?(token.type) } - tokens.count { |token| token.type == :KEYWORD_END }
      rescue StandardError
        0
      end

      def err(code, message, line_index, column)
        { code: code, message: message, line: line_index + 1, column: column }
      end

      def prism_tree_contains_yield?(node)
        return false unless node.respond_to?(:child_nodes)
        return true if node.is_a?(Prism::YieldNode)
        node.child_nodes.compact.any? { |child| prism_tree_contains_yield?(child) }
      end

      def yield_body_valid?(body)
        parsed = Prism.parse("def __rubyvow_yield_probe__\n#{body}\nend")
        parsed.success? && prism_tree_contains_yield?(parsed.value)
      end

      # Keep structured exits available to the verification checker while
      # continuing to reject arbitrary multi-statement method bodies. The
      # checker performs a second, typed lowering before it can emit evidence.
      def control_flow_body_valid?(body)
        parsed = Prism.parse(body.to_s)
        return false unless parsed.success?
        nodes = parsed.value.statements.body
        return false if nodes.empty?
        contains_control = nodes.any? { |node| node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode) || node.is_a?(Prism::ReturnNode) || node.is_a?(Prism::BeginNode) }
        return false unless contains_control
        return false unless nodes.length == 1 || nodes.all? { |node| node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode) || node.is_a?(Prism::ReturnNode) || node.is_a?(Prism::LocalVariableWriteNode) || node.is_a?(Prism::BeginNode) }
        expression_valid = lambda do |node|
          require_relative '../ir/expression'
          IR::Expression.new(node.location.slice)
          true
        rescue IR::ParseError
          false
        end
        sequence_valid = nil
        sequence_valid = lambda do |body_nodes, allow_sequence|
          list = Array(body_nodes)
          next false if list.empty?
          next false if !allow_sequence && list.length > 1
          list.all? do |node|
            case node
            when Prism::IfNode, Prism::UnlessNode
              consequent = node.statements&.body || []
              clause = node.is_a?(Prism::UnlessNode) ? node.else_clause : node.subsequent
              alternative = if clause.is_a?(Prism::ElseNode)
                              clause.statements&.body || []
                            elsif clause
                              [clause]
                            else
                              []
                            end
              expression_valid.call(node.predicate) &&
                (consequent.empty? || sequence_valid.call(consequent, false)) &&
                (alternative.empty? || sequence_valid.call(alternative, false))
            when Prism::ReturnNode
              arguments = node.arguments&.arguments || []
              arguments.length == 1 && expression_valid.call(arguments.first)
            when Prism::LocalVariableWriteNode
              expression_valid.call(node.value)
            when Prism::BeginNode
              true
            else
              expression_valid.call(node)
            end
          end
        end
        sequence_valid.call(nodes, true)
      rescue StandardError
        false
      end

      def unchecked_body_valid?(body)
        parsed = Prism.parse("def __rubyvow_unchecked_probe__\n#{body}\nend")
        return false unless parsed.success?
        found = false
        walk = lambda do |node|
          return if found || !node.respond_to?(:child_nodes)
          found = true if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :unchecked && node.block
          node.child_nodes.compact.each { |child| walk.call(child) }
        end
        walk.call(parsed.value)
        found
      rescue StandardError
        false
      end

      EFFECT_NAME = /\A[A-Za-z_]\w*(?:::[A-Za-z_]\w*)*\z/

      def validate_pure_effect_rows(clauses, errors)
        yield_rows = clauses.select { |clause| clause[:kind] == 'yields' }
        if yield_rows.length > 1
          errors << { code: 'INVALID_EFFECT_ROW', message: 'A method may declare only one yields row', line: yield_rows[1][:line], column: 0 }
        end
        return unless clauses.any? { |c| c[:kind] == 'pure' } &&
                      clauses.any? { |c| (%w[needs reads writes fails].include?(c[:kind]) && c[:text] != 'none') || (c[:kind] == 'nondeterministic' && c[:text] == '') }
        line = clauses.find { |c| c[:kind] == 'pure' }[:line]
        errors << { code: 'CONTRADICTORY_PURE_EFFECT', message: 'pure cannot be combined with nonempty effect rows', line: line, column: 0 }
      end

      def parse_effect_clause(text, line, errors)
        text = text.sub(/\s+#.*\z/, '').rstrip
        return nil unless self.class.effect_row_directive?(text)
        if text.match?(/\Ayields\b/)
          match = text.match(/\Ayields\s+(once|at_most_once|many)\z/)
          unless match
            errors << { code: 'INVALID_EFFECT_ROW', message: 'yields requires once, at_most_once, or many', line: line, column: 0 }
            return nil
          end
          return { kind: 'yields', text: match[1], line: line }
        end
        return { kind: 'nondeterministic', text: '', line: line } if text.strip == 'nondeterministic'
        if text.match?(/\Anondeterministic\s+/)
          errors << { code: 'INVALID_EFFECT_ROW', message: 'nondeterministic takes no arguments', line: line, column: 0 }
          return nil
        end
        match = text.match(/\A(needs|reads|writes|fails)(?:\s+(.*))?\z/)
        return nil unless match
        kind, raw = match.captures
        value = raw.to_s.strip
        if value.empty?
          errors << { code: 'INVALID_EFFECT_ROW', message: "#{kind} requires none or a comma-separated name list", line: line, column: 0 }
          return nil
        end
        names = value.split(',', -1).map(&:strip)
        valid = names.none?(&:empty?) && (names == ['none'] || (!names.include?('none') && names.all? { |name| name.match?(EFFECT_NAME) }))
        unless valid
          errors << { code: 'INVALID_EFFECT_ROW', message: "Malformed #{kind} effect row", line: line, column: 0 }
          return nil
        end
        { kind: kind, text: names.join(','), line: line }
      end

      # Parentheses make an expression clause one logical clause across
      # physical lines. Prism tokens preserve lexical boundaries, so a `)`
      # inside a string or comment cannot close the expression.
      def logical_contract_text(lines, start_index)
        text = lines[start_index].to_s.strip
        balance = contract_parenthesis_balance(text)
        finish = start_index
        return [text, finish, true] unless balance.positive?
        return [text, finish, false] unless contract_closes_before_end?(lines, start_index, balance)
        while balance.positive? && finish + 1 < lines.length
          following = lines[finish + 1].to_s
          break if following.strip == 'end'
          break if finish > start_index && !contract_continuation?(text, following.strip)
          finish += 1
          part = following.strip
          text = join_contract_fragments(text, part)
          balance += contract_parenthesis_balance(part)
        end
        [text, finish, balance <= 0]
      end

      def logical_comment_contract_text(comments, start_line)
        first = comments.fetch(start_line).sub(/^\s*#\s*@/, '').strip
        text = first
        balance = contract_parenthesis_balance(first)
        finish = start_line
        return [text, finish, true] unless balance.positive?
        while balance.positive?
          raw = comments[finish + 1]
          break unless raw&.match?(/^\s*#(?:\s|$)/)
          part = raw.sub(/^\s*#\s?/, '').strip
          break if part.start_with?('@')
          break if finish > start_line && !contract_continuation?(text, part)
          finish += 1
          text = join_contract_fragments(text, part)
          balance += contract_parenthesis_balance(part)
        end
        [text, finish, balance <= 0]
      end

      def contract_closes_before_end?(lines, start_index, balance)
        index = start_index + 1
        while index < lines.length
          text = lines[index].to_s.strip
          return false if text == 'end' || text.match?(/\A(?:pure|no_raise|requires|ensures|ensures_commit|ensures_rollback|decreases|ensures_on|needs|reads|writes|fails)\b/)
          balance += contract_parenthesis_balance(text)
          return true if balance <= 0
          index += 1
        end
        false
      end

      def contract_parenthesis_balance(text)
        Prism.lex(text.to_s).value.reduce(0) do |balance, (token, _state)|
          case token.type
          when :PARENTHESIS_LEFT_PARENTHESES, :PARENTHESIS_LEFT_GROUPING, :PARENTHESIS_LEFT then balance + 1
          when :PARENTHESIS_RIGHT then balance - 1
          else balance
          end
        end
      rescue StandardError
        0
      end

      def join_contract_fragments(left, right)
        left = left.rstrip
        separator = left.end_with?('(') || right.start_with?(')') ? '' : ' '
        "#{left}#{separator}#{right}"
      end

      def contract_continuation?(previous, following)
        previous_tokens = Prism.lex(previous.to_s).value.map(&:first).reject { |token| %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type) }
        following_tokens = Prism.lex(following.to_s).value.map(&:first).reject { |token| %i[NEWLINE IGNORED_NEWLINE COMMENT EOF].include?(token.type) }
        return true if previous_tokens.empty? || following_tokens.empty?
        previous_token = previous_tokens.last
        following_token = following_tokens.first
        open_paren = %i[PARENTHESIS_LEFT_PARENTHESES PARENTHESIS_LEFT_GROUPING PARENTHESIS_LEFT].include?(previous_token.type)
        starts_operator = %w[&& || and or == != < > <= >= + - * / % ** & | ^ << >> , . ? : )].include?(following_token.value.to_s)
        ends_operator = %w[&& || and or == != < > <= >= + - * / % ** & | ^ << >> , . ? :].include?(previous_token.value.to_s)
        open_paren || starts_operator || ends_operator
      rescue StandardError
        false
      end
    end

    Result = Struct.new(:methods, :errors, :enums, :records, :exceptions, :machines) do
      attr_accessor :implementation_source
    end
  end
end
