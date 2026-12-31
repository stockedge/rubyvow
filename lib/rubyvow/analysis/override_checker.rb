# frozen_string_literal: true

require 'prism'
require_relative 'types'

module RubyVow
  module Analysis
    module OverrideChecker
      module_function

      # Inheritance and method positions come from a fresh Prism walk of the
      # source. The frontend method list supplies only the already-parsed
      # contracts for those exact def lines.
      def check(source, parsed_methods)
        tree = Prism.parse(source.to_s).value
        return [diagnostic('OVERRIDE_SOURCE_UNPARSEABLE', 1)] unless tree

        classes = []
        definitions = []
        walk = nil
        walk = lambda do |node, namespace, owner|
          return unless node.respond_to?(:type)
          if node.is_a?(Prism::ClassNode)
            local = node.constant_path&.location&.slice.to_s
            full_name = if local.start_with?('::') || namespace.empty? || local.include?('::')
                          local.delete_prefix('::')
                        else
                          "#{namespace}::#{local}"
                        end
            parent_name = node.superclass&.location&.slice&.strip
            classes << { name: full_name, parent: parent_name,
              start_offset: node.location.start_offset, end_offset: node.location.end_offset,
              start_line: node.location.start_line }
            walk.call(node.body, full_name, full_name)
          elsif node.is_a?(Prism::DefNode)
            definitions << { line: node.location.start_line, name: node.name.to_s,
              singleton: node.receiver.is_a?(Prism::SelfNode), owner: owner }
          else
            node.compact_child_nodes.each { |child| walk.call(child, namespace, owner) } if node.respond_to?(:compact_child_nodes)
          end
        end
        tree.compact_child_nodes.each { |node| walk.call(node, '', nil) }

        method_by_line = Array(parsed_methods).to_h { |method| [method[:header_line].to_i, method] }
        Array(parsed_methods).each do |method|
          method_line = method[:header_line].to_i
          line_offset = source.to_s.lines.take([method_line - 1, 0].max).sum(&:bytesize)
          containing = classes.select do |item|
            item[:start_offset] <= line_offset && line_offset <= item[:end_offset]
          end.min_by { |item| item[:end_offset] - item[:start_offset] }
          containing[:name] = method[:class_name] if containing && method[:class_name]
        end
        definitions.each do |definition|
          method = method_by_line[definition[:line]]
          definition[:owner] = method[:class_name] if method && method[:class_name]
        end
        typed_definitions = definitions.to_h do |definition|
          [definition[:line], method_by_line[definition[:line]]]
        end
        by_owner_name = definitions.group_by do |definition|
          [definition[:owner], definition[:name], definition[:singleton]]
        end
        class_by_name = classes.to_h { |item| [item[:name], item] }
        errors = []

          definitions.each do |definition|
          next unless definition[:owner]
          child_class = class_by_name[definition[:owner]]
          next unless child_class && child_class[:parent]
          ancestor_name = child_class[:parent]
          seen = []
          ancestor_definition = nil
          while ancestor_name && !seen.include?(ancestor_name)
            seen << ancestor_name
            ancestor_definition = by_owner_name[[ancestor_name, definition[:name], definition[:singleton]]]&.first
            break if ancestor_definition
            ancestor_name = class_by_name[ancestor_name]&.dig(:parent)
          end
          next unless ancestor_definition

          child_method = typed_definitions[definition[:line]]
          base_method = typed_definitions[ancestor_definition[:line]]
          line = definition[:line]
          if child_method.nil? || base_method.nil?
            errors << diagnostic('OVERRIDE_TYPE_UNAVAILABLE', line,
              "Cannot establish typed substitutability for #{definition[:owner]}##{definition[:name]}")
            next
          end
          declarations = child_method[:types] || base_method[:types] || {}
          Types.override_errors(base_method, child_method, declarations).each do |code|
            errors << diagnostic(code, line,
              "Override #{definition[:owner]}::#{definition[:name]} is not substitutable for #{ancestor_definition[:owner]}::#{definition[:name]}")
          end
        end
        errors.uniq { |item| [item[:code], item[:line]] }
      rescue StandardError => error
        [diagnostic('OVERRIDE_ANALYSIS_UNAVAILABLE', 1, error.class.to_s)]
      end

      def diagnostic(code, line, message = code)
        { code: code, message: message, line: line, column: 0 }
      end
    end
  end
end
