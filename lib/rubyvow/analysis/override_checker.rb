# frozen_string_literal: true

require 'prism'
require_relative 'types'

module RubyVow
  module Analysis
    module OverrideChecker
      module_function

      # Resolve only constant-path inheritance. Dynamic superclass expressions
      # cannot be used to establish a verified override safely.
      def check(source, parsed_methods)
        source = source.to_s
        tree = Prism.parse(sanitize_verified_headers(source, parsed_methods))
        return [diagnostic('OVERRIDE_SOURCE_UNPARSEABLE', 1)] unless tree.value

        classes = []
        definitions = []
        walk = lambda do |node, nesting, current_class|
          return unless node.respond_to?(:type)

          if node.is_a?(Prism::ModuleNode)
            name = resolve_path(node.constant_path, nesting)
            walk.call(node.body, name ? nesting + [name] : nesting, current_class)
          elsif node.is_a?(Prism::ClassNode)
            name = resolve_path(node.constant_path, nesting)
            parent_path = node.superclass&.location&.slice&.strip
            entry = { name: name, parent: nil, parent_text: parent_path, nesting: nesting.dup,
                      line: node.location.start_line }
            classes << entry if name
            walk.call(node.body, name ? nesting + [name] : nesting, name)
          elsif node.is_a?(Prism::DefNode)
            definitions << { line: node.location.start_line, name: node.name.to_s,
                             singleton: node.receiver.is_a?(Prism::SelfNode), owner: current_class,
                             parameters: node.parameters,
                             body_node: node.body }
          elsif node.respond_to?(:compact_child_nodes)
            node.compact_child_nodes.each { |child| walk.call(child, nesting, current_class) }
          end
        end
        tree.value.compact_child_nodes.each { |node| walk.call(node, [], nil) }

        declared_names = classes.map { |entry| entry[:name] }.compact
        classes.each do |entry|
          entry[:parent] = resolve_text_path(entry[:parent_text], entry[:nesting], declared_names)
        end

        parsed_methods = Array(parsed_methods)
        by_name = {}
        classes.each do |entry|
          existing = by_name[entry[:name]]
          if existing && existing[:parent] && entry[:parent] && existing[:parent] != entry[:parent]
            return [diagnostic('OVERRIDE_INHERITANCE_AMBIGUOUS', entry[:line],
                               "Conflicting superclass declarations for #{entry[:name]}")]
          end
          by_name[entry[:name]] ||= entry
          by_name[entry[:name]][:parent] ||= entry[:parent]
          by_name[entry[:name]][:parent_text] ||= entry[:parent_text]
        end

        definitions.each do |definition|
          method = parsed_methods.find do |candidate|
            contract_definition_line(candidate) == definition[:line] &&
              candidate[:name].to_s == definition[:name] &&
              !!candidate[:singleton] == definition[:singleton]
          end
          definition[:typed] = method&.dup
          if definition[:typed]
            body_source = definition[:body_node]&.location&.slice
            attach_closed_effect_evidence(definition[:typed], definition[:parameters], body_source)
          end
        end
        by_owner_name = definitions.group_by do |definition|
          [definition[:owner], definition[:name], definition[:singleton]]
        end
        errors = []

        definitions.each do |definition|
          next unless definition[:owner]

          child_class = by_name[definition[:owner]]
          next unless child_class
          diagnostic_line = contract_diagnostic_line(definition[:typed], definition[:line])
          if child_class[:parent_text] && child_class[:parent].nil?
            next unless definition[:typed]
            errors << diagnostic('OVERRIDE_INHERITANCE_AMBIGUOUS', diagnostic_line,
                                 "Cannot resolve superclass for #{definition[:owner]}")
            next
          end
          ancestor = find_ancestor_definition(child_class, definition, by_name, by_owner_name)
          if ancestor == :ambiguous
            next unless definition[:typed]
            errors << diagnostic('OVERRIDE_INHERITANCE_AMBIGUOUS', diagnostic_line,
                                 "Cannot resolve superclass chain for #{definition[:owner]}")
            next
          end
          next unless ancestor

          base_method = ancestor[:typed]
          child_method = definition[:typed]
          next if child_method.nil? && base_method.nil?
          if child_method.nil? || base_method.nil?
            errors << diagnostic('OVERRIDE_TYPE_UNAVAILABLE', diagnostic_line,
              "Cannot establish typed substitutability for #{definition[:owner]}##{definition[:name]}")
            next
          end
          declarations = child_method[:types] || base_method[:types] || {}
          Types.override_errors(base_method, child_method, declarations).each do |code|
            errors << diagnostic(code, diagnostic_line,
              "Override #{definition[:owner]}::#{definition[:name]} is not substitutable for #{ancestor[:owner]}::#{definition[:name]}")
          end
        end
        errors.uniq { |item| [item[:code], item[:line]] }
      rescue StandardError => error
        [diagnostic('OVERRIDE_ANALYSIS_UNAVAILABLE', 1, error.class.to_s)]
      end

      def find_ancestor_definition(child_class, definition, classes, methods)
        parent = child_class[:parent]
        seen = []
        while parent
          return :ambiguous if seen.include?(parent)
          seen << parent
          candidates = methods[[parent, definition[:name], definition[:singleton]]]
          # Ruby reopens replace earlier definitions; use the last source
          # definition so a later untyped shadow cannot inherit stale proof.
          return candidates.last unless candidates.nil? || candidates.empty?
          parent_class = classes[parent]
          return :ambiguous if parent_class.nil? && child_class[:parent_text]
          parent = parent_class&.dig(:parent)
        end
        nil
      end
      private_class_method :find_ancestor_definition

      # RubyVow's typed def headers and clauses are not Ruby syntax. Replace
      # only those headers with ordinary def headers, preserving every line so
      # Prism can still report exact class and method locations.
      def sanitize_verified_headers(source, parsed_methods)
        lines = source.lines
        Array(parsed_methods).each do |method|
          # Inline contract clauses occupy recognized source lines that Prism
          # otherwise sees as ordinary Ruby calls. Blank these lines only for
          # inline declarations; sidecar clauses are not implementation text.
          unless method[:sidecar]
            Array(method[:clauses]).each do |clause|
              index = clause[:line].to_i - 1
              lines[index] = "\n" if index >= 0 && index < lines.length
            end
          end
          start = method[:header_line].to_i - 1
          next unless method[:header_end_line].to_i.positive?
          finish = method[:header_end_line].to_i - 1
          next if start.negative? || start >= lines.length || finish < start || finish >= lines.length
          header_text = lines[start..[finish, lines.length - 1].min].join
          next unless header_text.match?(/\b(?:verified|typed|checked|total)\s+def\b/)
          name = method[:name].to_s
          receiver = method[:singleton] ? 'self.' : ''
          parameter_names = Array(method[:params]).map { |parameter| parameter[:name].to_s }
          valid_parameters = parameter_names.all? { |parameter| parameter.match?(/\A[a-z_]\w*\z/) }
          parameters = if valid_parameters && !parameter_names.empty?
                         "(#{parameter_names.map { |parameter| "#{parameter}:" }.join(', ')})"
                       else
                         ''
                       end
          lines[start] = "#{' ' * (lines[start][/\A\s*/].to_s.length)}def #{receiver}#{name}#{parameters}\n"
          ((start + 1)..[finish, lines.length - 1].min).each { |index| lines[index] = "\n" }
        end
        lines.join
      end
      private_class_method :sanitize_verified_headers

      # This deliberately recognizes only local identity and inert literals.
      # Every call, dispatch, state read, write, or compound expression remains
      # unknown until a broader sound source-effect proof is available.
      def attach_closed_effect_evidence(method, source_parameters, full_source_body)
        return unless method
        return if method[:unsupported_body]
        return unless full_source_body.is_a?(String)
        names = method_parameter_names(method)
        return unless safe_parameter_signature?(source_parameters, names)
        parsed_body = Prism.parse(full_source_body, scopes: [names.map(&:to_sym)])
        return unless parsed_body.success? && parsed_body.value.statements.body.one?
        body_node = parsed_body.value.statements.body.first
        return unless inert_expression?(body_node, method)
        method[:effects] = { needs: [], reads: [], writes: [], fails: [],
                             unknown: false, nondeterminism: false }
      end
      private_class_method :attach_closed_effect_evidence

      def safe_parameter_signature?(parameters, expected_names)
        nodes = parameters ? parameters.child_nodes.compact : []
        supported = nodes.all? do |node|
          node.is_a?(Prism::RequiredParameterNode) || node.is_a?(Prism::RequiredKeywordParameterNode)
        end
        supported && nodes.map { |node| node.name.to_s } == expected_names
      end
      private_class_method :safe_parameter_signature?

      def inert_expression?(node, method)
        return false unless node
        return method_parameter_names(method).include?(node.name.to_s) if node.is_a?(Prism::LocalVariableReadNode)
        node.is_a?(Prism::IntegerNode) || node.is_a?(Prism::FloatNode) ||
          node.is_a?(Prism::StringNode) || node.is_a?(Prism::SymbolNode) ||
          node.is_a?(Prism::TrueNode) || node.is_a?(Prism::FalseNode) || node.is_a?(Prism::NilNode)
      end
      private_class_method :inert_expression?

      def method_parameter_names(method)
        Array(method[:params]).map { |parameter| parameter[:name].to_s }
      end
      private_class_method :method_parameter_names

      def contract_definition_line(method)
        if method[:header_end_line].to_i.positive?
          method[:header_line].to_i
        elsif method[:body_line].to_i.positive?
          method[:body_line].to_i - 1
        end
      end
      private_class_method :contract_definition_line

      def contract_diagnostic_line(method, fallback)
        return method[:body_line].to_i - 1 if method && method[:sidecar] && method[:body_line].to_i.positive?
        method&.dig(:header_line) || fallback
      end
      private_class_method :contract_diagnostic_line

      # A qualified declaration starts resolution at the innermost lexical
      # namespace, while a leading :: is always absolute. Candidate matching
      # against known source declarations avoids inventing a namespace.
      def resolve_path(path_node, nesting)
        text = path_node&.location&.slice&.strip
        return nil if text.nil? || text.empty?
        clean = text.delete_prefix('::').gsub(/\s+/, '')
        return clean if text.start_with?('::') || clean.include?('::') || nesting.empty?
        "#{nesting.last}::#{clean}"
      end
      private_class_method :resolve_path

      def resolve_text_path(text, nesting, declared_names = [])
        return nil if text.nil? || text.empty?
        absolute = text.start_with?('::')
        clean = text.delete_prefix('::').gsub(/\s+/, '')
        return nil unless clean.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
        return clean if absolute
        nesting.reverse_each do |namespace|
          candidate = "#{namespace}::#{clean}"
          return candidate if declared_names.include?(candidate)
        end
        clean
      end
      private_class_method :resolve_text_path

      def diagnostic(code, line, message = code)
        { code: code, message: message, line: line, column: 0 }
      end
      private_class_method :diagnostic
    end
  end
end
