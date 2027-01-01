# frozen_string_literal: true

require 'digest'
require 'json'
require 'prism'
require_relative 'ownership'
require_relative '../frontend/source'

module RubyVow
  module Analysis
    # Derives the bounded ownership event IR from a parsed RubyVow method body.
    # It deliberately accepts only literal graph construction, local moves,
    # explicit drop, and lexical borrow blocks. Everything else is UNKNOWN.
    module SourceOwnership
      module_function
      UnsupportedSource = Class.new(StandardError)
      KNOWN_EXCEPTION_CLASSES = %w[Exception StandardError RuntimeError ArgumentError TypeError
                                   IndexError KeyError NameError NoMethodError ZeroDivisionError].freeze

      def analyze(method:, source:, path:)
        unless File.extname(path) == '.rbv' && source.is_a?(String) && method.is_a?(Hash)
          return unknown('OWNERSHIP_SOURCE_CONTEXT', 'expected a parsed .rbv method and its original source bytes')
        end
        marker = Frontend::Source.version_marker(source) if source.valid_encoding?
        unless marker && %w[1.2 2.0].include?(marker[:version])
          return unknown('OWNERSHIP_DIALECT', 'source-derived ownership requires the leading RubyVow 1.2 marker')
        end
        body = method_body_from_source(source, method)
        unless body.is_a?(String) && !body.empty?
          return unknown('OWNERSHIP_METHOD_BODY', 'could not recover a complete method body from the parsed source')
        end
        parameters = Array(method[:params]).map { |param| "#{param[:name]}:" }.join(', ')
        normalized_body = normalize_move_arguments(body)
        wrapped = "def __rubyvow_ownership_probe(#{parameters});\n#{normalized_body}\nend\n"
        parsed = Prism.parse(wrapped)
        return unknown('OWNERSHIP_RUBY_PARSE', parsed.errors.first.message) unless parsed.success?

        body_nodes = parsed.value.statements.body.first&.body&.body || []
        classes = verified_class_fields(source)
        tracked_names = owned_names(body_nodes, method, classes)
        parameter_events = ownership_parameter_events(method, classes)
        owned_callees = owned_callees(source, method, path)
        paths = lower_sequence(body_nodes, tracked_names, classes, owned_callees)
        return unknown('OWNERSHIP_UNSUPPORTED_SOURCE', 'method body is outside the ownership subset') unless paths
        paths = paths.map { |events| parameter_events + events }
        outcomes = paths.map { |events| Ownership.analyze('events' => events) }
        status = if outcomes.any? { |item| item['status'] == 'REFUTED' }
                   'REFUTED'
                 elsif outcomes.any? { |item| item['status'] != 'TESTED' }
                   'UNKNOWN'
                 else
                   'TESTED'
                 end
        {
          'schema' => 1, 'kind' => 'rubyvow_source_ownership', 'status' => status,
          'complete' => false,
          'assumptions' => Array(method[:params]).filter_map do |param|
            { 'parameter' => param[:name].to_s, 'ownership' => param[:ownership] } if param[:ownership]
          end,
          'source_derived' => true, 'target' => method[:target],
          'source_digest' => Digest::SHA256.hexdigest(source.b),
          'body_digest' => Digest::SHA256.hexdigest(body.b),
          'path_count' => outcomes.length,
          'obligations' => outcomes.flat_map { |item| item['obligations'] },
          'errors' => outcomes.flat_map { |item| item['errors'] }
        }
      rescue UnsupportedSource => error
        unknown('OWNERSHIP_UNSUPPORTED_SOURCE', error.message)
      rescue StandardError => error
        unknown('OWNERSHIP_SOURCE_ANALYSIS_ERROR', "#{error.class}: #{error.message}")
      end

      def applicable?(method:, source:, path:)
        return false unless File.extname(path) == '.rbv' && method.is_a?(Hash)
        return true if Array(method[:params]).any? { |param| %w[owned readonly immutable].include?(param[:ownership]) }
        body = method_body_from_source(source, method)
        return false unless body
        Prism.lex(body).value.map(&:first).any? do |token|
          token.type == :IDENTIFIER && %w[owned readonly immutable borrow move deep_copy drop].include?(token.value)
        end
      rescue StandardError
        false
      end

      def lower_sequence(nodes, tracked_names, classes, owned_callees)
        paths = [[]]
        nodes.each do |node|
          alternatives = lower_node(node, tracked_names, classes, owned_callees)
          return nil unless alternatives
          paths = paths.product(alternatives).map { |left, right| left + right }
          return unsupported('ownership branch expansion exceeds 64 paths') if paths.length > 64
        end
        paths
      end

      def method_body_from_source(source, method)
        header_line = method[:header_line]
        return nil unless header_line.is_a?(Integer) && header_line.positive?
        lines = source.lines
        header = lines[header_line - 1].to_s
        match = header.match(/\A\s*(?:verified|total)\s+def\s+(self\.)?([a-zA-Z_]\w*[!?=]?)\s*\(/)
        return nil unless match && match[2] == method[:name].to_s && (!!match[1]) == (method[:singleton] == true)
        expected_target = [method[:class_name], method[:singleton] ? '.' : '#', method[:name]].compact.join
        return nil unless method[:target] == expected_target
        index = header_line
        clause = /\A\s*(?:requires|ensures|ensures_commit|ensures_rollback|decreases|fails|ensures_on|no_raise|pure)\b/
        index += 1 while index < lines.length && (lines[index].strip.empty? || lines[index].lstrip.start_with?('#') || lines[index].match?(clause))
        return nil if index >= lines.length
        tail = lines[index..].join
        stack = [:method]
        tokens = Prism.lex(tail).value.map(&:first)
        openers = %i[KEYWORD_IF KEYWORD_UNLESS KEYWORD_CASE KEYWORD_BEGIN KEYWORD_WHILE KEYWORD_UNTIL
                     KEYWORD_FOR KEYWORD_DEF KEYWORD_CLASS KEYWORD_MODULE KEYWORD_DO_BLOCK]
        tokens.each do |token|
          if openers.include?(token.type)
            stack << token.type
          elsif token.type == :KEYWORD_END
            stack.pop
            if stack.empty?
              return lines[index, token.location.start_line - 1].join
            end
          end
        end
        nil
      rescue StandardError
        nil
      end

      def lower_node(node, tracked_names, classes, owned_callees)
        case node
        when Prism::LocalVariableWriteNode
          value = node.value
          name = node.name.to_s
          if (literal = graph_literal(value, classes))
            [[{ 'op' => 'construct', 'name' => name, 'value' => literal }]]
          elsif value.is_a?(Prism::CallNode) && value.name == :deep_copy &&
                value.receiver.nil? && value.arguments&.arguments&.length == 1 &&
                value.arguments.arguments.first.is_a?(Prism::LocalVariableReadNode)
            source_name = value.arguments.arguments.first.name.to_s
            return unsupported('deep_copy source is not established as owned or borrowed') unless tracked_names.include?(source_name)
            [[{ 'op' => 'deep_copy', 'from' => source_name, 'to' => name }]]
          elsif value.is_a?(Prism::LocalVariableReadNode)
            if tracked_names.include?(value.name.to_s) && tracked_names.include?(name)
              [[{ 'op' => 'move', 'from' => value.name.to_s, 'to' => name }]]
            else
              [[]]
            end
          elsif value.is_a?(Prism::CallNode) && value.name == :[] && value.receiver.is_a?(Prism::LocalVariableReadNode)
            return [[]] unless tracked_names.include?(value.receiver.name.to_s) && tracked_names.include?(name)
            key = value.arguments&.arguments&.first
            part = literal_scalar(key)
            return unsupported('nested alias needs a literal key') if part == :__unsupported__ || part.nil?
            [[{ 'op' => 'alias', 'from' => value.receiver.name.to_s, 'path' => [part], 'name' => name }]]
          else
            unsupported("assignment to #{name} is not a literal construction or local move")
          end
        when Prism::CallNode
          lower_call(node, tracked_names, classes, owned_callees)
        when Prism::ReturnNode
          args = node.arguments&.arguments || []
          return unsupported('ownership return accepts at most one value') if args.length > 1
          alternatives = args.empty? ? [[]] : lower_node(args.first, tracked_names, classes, owned_callees)
          return nil unless alternatives
          alternatives.map { |events| events + [{ 'op' => 'return' }] }
        when Prism::LocalVariableReadNode
          tracked_names.include?(node.name.to_s) ? [[{ 'op' => 'read', 'name' => node.name.to_s }]] : [[]]
        when Prism::IfNode, Prism::UnlessNode
          return unsupported('ownership branch condition is not a pure local or boolean literal') unless condition_supported?(node.predicate)
          branches = [lower_sequence(node.statements&.body || [], tracked_names, classes, owned_callees)]
          alternative = node.subsequent
          branches << if alternative.is_a?(Prism::ElseNode)
                        lower_sequence(alternative.statements&.body || [], tracked_names, classes, owned_callees)
                      elsif alternative.is_a?(Prism::IfNode) || alternative.is_a?(Prism::UnlessNode)
                        lower_node(alternative, tracked_names, classes, owned_callees)
                      else
                        [[]]
                      end
          return nil if branches.any?(&:nil?)
          branches.flatten(1)
        when Prism::BeginNode
          body = lower_sequence(node.statements&.body || [], tracked_names, classes, owned_callees)
          return nil unless body
          rescue_clause = node.rescue_clause
          ensure_clause = node.ensure_clause
          return body unless rescue_clause || ensure_clause
          return unsupported('ownership rescue else and multiple rescue clauses are not supported') if
            node.else_clause || (rescue_clause && rescue_clause.subsequent)
          rescue_classes = rescue_clause ? lower_rescue_classes(rescue_clause) : nil
          return nil if rescue_clause && !rescue_classes
          rescue_paths = rescue_clause ? lower_sequence(rescue_clause.statements&.body || [], tracked_names, classes, owned_callees) : nil
          ensure_paths = ensure_clause ? lower_sequence(ensure_clause.statements&.body || [], tracked_names, classes, owned_callees) : nil
          return nil if rescue_clause && !rescue_paths
          return nil if ensure_clause && !ensure_paths
          return unsupported('ownership rescue and ensure bodies must each have one path') if
            (rescue_paths && rescue_paths.length != 1) || (ensure_paths && ensure_paths.length != 1)
          body.map do |events|
            [{ 'op' => 'rescue_scope', 'events' => events,
               'rescue_classes' => rescue_classes, 'rescue_events' => rescue_paths&.first,
               'ensure_events' => ensure_paths&.first }]
          end
        when Prism::IntegerNode, Prism::StringNode, Prism::SymbolNode, Prism::TrueNode,
             Prism::FalseNode, Prism::NilNode
          [[]]
        when Prism::StatementsNode
          lower_sequence(node.body, tracked_names, classes, owned_callees)
        else
          unsupported("unsupported ownership AST node #{node.class}")
        end
      end

      def lower_call(node, tracked_names, classes, owned_callees)
        if node.name == :borrow
          return lower_borrow(node, tracked_names, classes, owned_callees)
        end
        args = node.arguments&.arguments || []
        if (transfer = move_argument(node, args, owned_callees, tracked_names))
          return [[transfer]]
        end
        if node.receiver.nil? && %i[drop].include?(node.name) && args.length == 1 && args.first.is_a?(Prism::LocalVariableReadNode)
          return unsupported('drop target is not established as owned by this source subset') unless tracked_names.include?(args.first.name.to_s)
          return [[{ 'op' => 'drop', 'name' => args.first.name.to_s }]]
        end
        if node.receiver.nil? && node.name == :raise
          exception = raised_exception(args)
          return unsupported('raise class is dynamic or unsupported by the ownership subset') unless exception
          return [[{ 'op' => 'raise', 'exception' => exception }]]
        end
        if node.name == :[]= && node.receiver.is_a?(Prism::LocalVariableReadNode)
          return unsupported('write target is not established as owned or borrowed by this source subset') unless tracked_names.include?(node.receiver.name.to_s)
          return [[{ 'op' => 'write', 'name' => node.receiver.name.to_s }]]
        end
        if node.name == :[] && node.receiver.is_a?(Prism::LocalVariableReadNode)
          return unsupported('read target is not established as owned or borrowed by this source subset') unless tracked_names.include?(node.receiver.name.to_s)
          # A read through an owner or loan view is checked by the graph IR.
          return [[{ 'op' => 'read', 'name' => node.receiver.name.to_s }]]
        end
        unsupported("unrecognized call #{node.name}")
      end

      def raised_exception(args)
        return nil if args.empty?
        first = args.first
        return 'RuntimeError' if first.is_a?(Prism::StringNode)
        name = exception_constant(first)
        return name if name
        if first.is_a?(Prism::CallNode) && first.name == :new && first.receiver.is_a?(Prism::ConstantReadNode)
          return exception_constant(first.receiver)
        end
        nil
      end

      def lower_rescue_classes(clause)
        exceptions = clause.exceptions || []
        return ['StandardError'] if exceptions.empty?
        names = exceptions.map { |item| exception_constant(item) }
        return nil if names.empty? || names.any?(&:nil?)
        names
      end

      def exception_constant(node)
        return nil unless node.is_a?(Prism::ConstantReadNode)
        name = node.name.to_s
        KNOWN_EXCEPTION_CLASSES.include?(name) ? name : nil
      end

      def lower_borrow(node, tracked_names, classes, owned_callees)
        args = node.arguments&.arguments || []
        mode = 'shared'
        source = args.first
        if source.is_a?(Prism::CallNode) && source.name == :mut
          mode = 'mutable'
          source = source.arguments&.arguments&.first
        end
        unless source.is_a?(Prism::LocalVariableReadNode) && node.block.is_a?(Prism::BlockNode)
          return unsupported('borrow requires a local owner and a lexical do/end or brace block')
        end
        return unsupported('borrow source is not established as owned by this source subset') unless tracked_names.include?(source.name.to_s)
        parameters = node.block.parameters&.parameters&.requireds || []
        unless parameters.length == 1 && node.block.parameters.parameters.optionals.empty? && node.block.parameters.parameters.rest.nil?
          return unsupported('borrow block needs exactly one required view parameter')
        end
        view = parameters.first.name.to_s
        body_nodes = node.block.body&.body || []
        if body_nodes.any? { |item| escapes_view?(item, view) }
          return [[{ 'op' => 'borrow_scope', 'from' => source.name.to_s, 'mode' => mode,
                     'loan' => "loan_#{node.location.start_offset}", 'as' => view,
                     'events' => [{ 'op' => 'capture', 'name' => view }] }]]
        end
        events = lower_sequence(body_nodes, tracked_names, classes, owned_callees)
        return nil unless events
        if body_nodes.last.is_a?(Prism::LocalVariableReadNode) && body_nodes.last.name.to_s == view
          # Returning the view from the borrow block is an escape.
          events = events.map { |items| items + [{ 'op' => 'capture', 'name' => view }] }
        end
        events.map do |items|
          [{ 'op' => 'borrow_scope', 'from' => source.name.to_s, 'mode' => mode,
             'loan' => "loan_#{node.location.start_offset}", 'as' => view, 'events' => items }]
        end
      end

      def move_argument(node, args, owned_callees, tracked_names)
        return nil if node.receiver || args.empty?
        target = owned_callees.find { |callee, _params| callee.end_with?("##{node.name}") }
        return nil unless target
        owned_parameters = target.last
        keyword_hash = args.find { |argument| argument.is_a?(Prism::KeywordHashNode) }
        return nil unless keyword_hash
        moved = keyword_hash.elements.filter_map do |entry|
          next unless entry.is_a?(Prism::AssocNode) && entry.key.is_a?(Prism::SymbolNode)
          value = entry.value
          next unless value.is_a?(Prism::CallNode) && value.name == :__rubyvow_move__
          inner = value.arguments&.arguments || []
          source = inner.one? ? inner.first : nil
          unless owned_parameters.include?(entry.key.unescaped.to_s) && source.is_a?(Prism::LocalVariableReadNode) && tracked_names.include?(source.name.to_s)
            return unsupported('move argument must target a same-source verified owned parameter and a tracked owner')
          end
          { 'op' => 'move_out', 'from' => source.name.to_s }
        end
        return nil if moved.empty?
        return unsupported('one call may move exactly one tracked owner in this subset') unless moved.one?
        moved.first
      end

      def owned_callees(source, method, path)
        parsed = Frontend::Source.new(path, source).parse
        parsed.methods.each_with_object({}) do |candidate, result|
          next unless candidate[:class_name] == method[:class_name]
          next unless %w[verified total].include?(candidate[:mode])
          parameters = Array(candidate[:params]).select { |param| param[:ownership] == 'owned' }.map { |param| param[:name].to_s }
          next if parameters.empty?
          result[candidate[:target].to_s] = parameters
        end
      end

      def normalize_move_arguments(body)
        tokens = Prism.lex(body).value.map(&:first)
        edits = tokens.each_with_index.filter_map do |token, index|
          next unless token.type == :IDENTIFIER && token.value == 'move'
          previous = tokens[0...index].reverse.find { |item| !%i[COMMENT NEWLINE IGNORED_NEWLINE].include?(item.type) }
          following = tokens[(index + 1)..].find { |item| !%i[COMMENT NEWLINE IGNORED_NEWLINE].include?(item.type) }
          next unless %i[PARENTHESIS_LEFT COMMA LABEL].include?(previous&.type) && following&.type == :IDENTIFIER
          [token.location.start_offset, following.location.end_offset, "__rubyvow_move__(#{following.value})"]
        end
        edits.reverse_each do |start, finish, replacement|
          body = body.byteslice(0, start).to_s + replacement + body.byteslice(finish..).to_s
        end
        body
      end

      def graph_literal(node, classes)
        case node
        when Prism::HashNode
          return nil unless node.elements.all? { |entry| entry.is_a?(Prism::AssocNode) }
          node.elements.to_h do |entry|
            key = literal_scalar(entry.key)
            value = graph_literal(entry.value, classes)
            value = literal_scalar(entry.value) if value.nil?
            return nil if key == :__unsupported__ || key.nil? || value == :__unsupported__
            [key.to_s, value]
          end
        when Prism::ArrayNode
          node.elements.map do |entry|
            value = graph_literal(entry, classes)
            value = literal_scalar(entry) if value.nil?
            return nil if value == :__unsupported__
            value
          end
        when Prism::CallNode
          return nil unless node.name == :new && node.receiver.is_a?(Prism::ConstantReadNode)
          class_name = node.receiver.name.to_s
          fields = classes[class_name]
          return nil unless fields && !fields.empty?
          args = node.arguments&.arguments || []
          return nil unless args.length == 1 && args.first.is_a?(Prism::KeywordHashNode)
          values = {}
          args.first.elements.each do |entry|
            return nil unless entry.is_a?(Prism::AssocNode) && entry.key.is_a?(Prism::SymbolNode)
            value = graph_literal(entry.value, classes)
            value = literal_scalar(entry.value) if value.nil?
            return nil if value == :__unsupported__
            values[entry.key.unescaped.to_s] = value
          end
          return nil unless values.keys.sort == fields.keys.sort
          return nil unless fields.all? { |name, type| field_value_matches?(values[name], type, classes) }
          values
        else
          nil
        end
      end

      def field_value_matches?(value, type, classes)
        text = type.to_s.delete_suffix('?')
        base = text.split('[', 2).first
        return true if value.nil? && type.end_with?('?')
        return value.is_a?(Integer) if base == 'Integer'
        return value == true || value == false if base == 'Bool'
        return value.is_a?(Array) if base == 'Array'
        return value.is_a?(Hash) if base == 'Hash'
        fields = classes[base]
        fields && value.is_a?(Hash) && fields.keys.sort == value.keys.sort &&
          fields.all? { |name, field_type| field_value_matches?(value[name], field_type, classes) }
      end

      def literal_scalar(node)
        case node
        when Prism::IntegerNode then node.value
        when Prism::StringNode then node.unescaped
        when Prism::SymbolNode then node.unescaped.to_sym
        when Prism::TrueNode then true
        when Prism::FalseNode then false
        when Prism::NilNode then nil
        else
          :__unsupported__
        end
      end

      def escapes_view?(node, view)
        nested_block_capture = node.is_a?(Prism::CallNode) && node.block &&
          contains_local?(node.block, view)
        returned_view = node.is_a?(Prism::ReturnNode) && contains_local?(node, view)
        stored_view = node.class.name.end_with?('WriteNode') &&
          node.respond_to?(:value) && contains_local?(node.value, view) &&
          !node.is_a?(Prism::LocalVariableWriteNode)
        nested_block_capture || returned_view || stored_view ||
          node.child_nodes.compact.any? { |child| escapes_view?(child, view) }
      end

      def contains_local?(node, name)
        (node.is_a?(Prism::LocalVariableReadNode) && node.name.to_s == name) ||
          node.child_nodes.compact.any? { |child| contains_local?(child, name) }
      end

      def condition_supported?(node)
        node.is_a?(Prism::LocalVariableReadNode) || node.is_a?(Prism::TrueNode) || node.is_a?(Prism::FalseNode)
      end

      def owned_names(nodes, method, classes)
        names = Array(method[:params]).filter_map do |param|
          param[:name].to_s if %w[owned readonly immutable].include?(param[:ownership])
        end
        writes = []
        visit = lambda do |node|
          if node.is_a?(Prism::LocalVariableWriteNode)
            value = node.value
            if !graph_literal(value, classes).nil?
              names << node.name.to_s
            end
            writes << [node.name.to_s, value]
          elsif node.is_a?(Prism::CallNode) && node.name == :borrow && node.block.is_a?(Prism::BlockNode)
            parameters = node.block.parameters&.parameters&.requireds || []
            names.concat(parameters.map { |item| item.name.to_s })
          end
          node.child_nodes.compact.each { |child| visit.call(child) }
        end
        nodes.each { |node| visit.call(node) }
        loop do
          before = names.length
          writes.each do |target, value|
            source_name = if value.is_a?(Prism::LocalVariableReadNode)
                            value.name.to_s
                          elsif value.is_a?(Prism::CallNode) && value.name == :[] && value.receiver.is_a?(Prism::LocalVariableReadNode)
                            value.receiver.name.to_s
                          elsif value.is_a?(Prism::CallNode) && value.name == :deep_copy &&
                                value.arguments&.arguments&.one? && value.arguments.arguments.first.is_a?(Prism::LocalVariableReadNode)
                            value.arguments.arguments.first.name.to_s
                          end
            names << target if source_name && names.include?(source_name) && !names.include?(target)
          end
          break if names.length == before
        end
        names.uniq
      end

      def ownership_parameter_events(method, classes)
        Array(method[:params]).filter_map do |param|
          mode = param[:ownership]
          next unless %w[owned readonly immutable].include?(mode)
          shape = type_shape(param[:type], classes)
          return unsupported("cannot establish a reference graph for #{mode} parameter #{param[:name]}") unless shape
          opaque_shape = %w[Array Hash].include?(param[:type].to_s.split('[', 2).first)
          if mode == 'owned'
            { 'op' => 'owned_parameter', 'name' => param[:name].to_s, 'declared_owned' => true,
              'opaque_shape' => opaque_shape, 'value' => shape }
          else
            { 'op' => 'readonly_parameter', 'name' => param[:name].to_s, 'mode' => mode,
              'opaque_shape' => opaque_shape, 'value' => shape }
          end
        end
      end

      def type_shape(type, classes, visiting = [])
        text = type.to_s.sub(/\A(?:owned|readonly|immutable)\s+/, '').delete_suffix('?')
        base, generic = text.split('[', 2)
        return [] if base == 'Array'
        return {} if base == 'Hash'
        return nil if visiting.include?(base)
        fields = classes[base]
        return nil unless fields && !fields.empty?
        fields.to_h do |name, field_type|
          child = type_shape(field_type, classes, visiting + [base])
          child = 0 if child.nil? && field_type.delete_suffix('?') == 'Integer'
          child = false if child.nil? && field_type.delete_suffix('?') == 'Bool'
          child = nil if child.nil? && field_type.end_with?('?')
          return nil if child.nil? && !field_type.end_with?('?')
          [name, child]
        end
      end

      def verified_class_fields(source)
        classes = {}
        current = nil
        source.lines.each do |line|
          if (match = line.match(/^\s*verified\s+class\s+([A-Z]\w*(?:::[A-Z]\w*)*)\s*(?:#.*)?$/))
            current = match[1]
            classes[current] ||= {}
            next
          end
          next unless current
          if (match = line.match(/^\s*@([a-z_]\w*)\s*:\s*([A-Z]\w*(?:::[A-Z]\w*)*(?:\[.*\])?\??)\s*$/))
            classes[current][match[1]] = match[2]
          elsif line.match?(/^\s*end\s*(?:#.*)?$/)
            current = nil
          end
        end
        classes
      end

      def unsupported(message)
        raise UnsupportedSource, message
      end

      def unknown(code, message)
        { 'schema' => 1, 'kind' => 'rubyvow_source_ownership', 'status' => 'UNKNOWN',
          'complete' => false, 'source_derived' => true, 'obligations' => [],
          'errors' => [{ 'code' => code, 'message' => message }] }
      end
      private_class_method :lower_sequence, :method_body_from_source, :lower_node, :lower_call, :lower_borrow,
                           :move_argument, :owned_callees, :normalize_move_arguments, :owned_names,
                           :graph_literal, :literal_scalar, :field_value_matches?, :escapes_view?, :contains_local?, :condition_supported?,
                           :owned_names, :ownership_parameter_events, :type_shape, :verified_class_fields, :unsupported, :unknown
    end
  end
end
