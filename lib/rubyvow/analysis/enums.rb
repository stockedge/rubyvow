# frozen_string_literal: true

module RubyVow
  module Analysis
    module Enums
      Variant = Struct.new(:enum_name, :tag, :payload, :definition_digest, keyword_init: true) do
        def initialize(**args)
          super
          self.enum_name = immutable_string(enum_name)
          self.tag = immutable_string(tag)
          self.definition_digest = immutable_string(definition_digest)
          self.payload = payload.to_h { |key, value| [key, value.is_a?(String) ? value.dup.freeze : value] }.freeze
          freeze
        end

        private

        def immutable_string(value)
          value.is_a?(String) ? value.dup.freeze : value
        end
      end

      Declaration = Struct.new(:name, :variants, :digest, keyword_init: true) do
        def initialize(**args)
          super
          self.name = name.dup.freeze
          self.digest = digest.dup.freeze
          self.variants = variants.to_h do |tag, fields|
            [tag.dup.freeze, fields.to_h { |field, type| [field.dup.freeze, type.dup.freeze] }.freeze]
          end.freeze
          freeze
        end

        def construct(tag, **payload)
          fields = variants[tag] or raise ArgumentError, "unknown #{name} tag #{tag}"
          normalized = payload.to_h { |field, value| [field.to_s, value] }
          raise ArgumentError, "duplicate normalized payload field for #{tag}" unless normalized.length == payload.length
          raise ArgumentError, "payload fields for #{tag} must be #{fields.keys.join(', ')}" unless normalized.keys.sort == fields.keys.sort
          fields.each do |field, type|
            value = normalized.fetch(field)
            ok = { 'Integer' => ->(v) { v.is_a?(Integer) }, 'String' => ->(v) { v.is_a?(String) }, 'Bool' => ->(v) { v == true || v == false } }.fetch(type, ->(_v) { false }).call(value)
            raise TypeError, "#{tag}.#{field} expects #{type}" unless ok
          end
          Variant.new(enum_name: name, tag: tag, payload: normalized, definition_digest: digest)
        end

        def analyze_match(branches)
          tags = branches.map { |branch| branch.fetch(:tag) }
          unknown = tags.uniq - variants.keys
          duplicates = tags.tally.select { |_tag, count| count > 1 }.keys
          unconditional = branches.reject { |branch| branch[:guarded] }.map { |branch| branch[:tag] }.uniq
          missing = variants.keys - unconditional
          { exhaustive: unknown.empty? && duplicates.empty? && missing.empty?, missing: missing,
            duplicate: duplicates, unknown: unknown, guarded_only: missing & tags.uniq,
            unreachable: variants.keys - tags.uniq, definition_digest: digest }
        end

        def match(value, branches)
          raise TypeError, "expected #{name}" unless value.is_a?(Variant) && value.enum_name == name && value.definition_digest == digest
          validated = construct(value.tag, **value.payload)
          raise TypeError, "invalid #{name} payload" unless validated.payload == value.payload
          analysis = analyze_match(branches)
          raise ArgumentError, "non-exhaustive or invalid match: #{analysis.inspect}" unless analysis[:exhaustive]
          branch = branches.find { |candidate| candidate[:tag] == value.tag }
          branch.fetch(:body).call(value.payload)
        end

        def analyze_match_source(source)
          parsed = Prism.parse(source)
          raise ArgumentError, parsed.errors.first.message unless parsed.success?
          match_node = find_case_match(parsed.value)
          raise ArgumentError, 'expected a case/in match expression' unless match_node
          branches = match_node.conditions.map do |condition|
            pattern = condition.pattern
            guarded = pattern.is_a?(Prism::IfNode)
            pattern = pattern.statements.body.fetch(0) if guarded
            tag, fields, bindings = if pattern.is_a?(Prism::HashPatternNode)
                            [constant_path(pattern.constant), pattern.elements.map { |element| element.key.unescaped.to_s },
                             pattern.elements.map { |element| pattern_binding_name(element) }]
                          elsif pattern.is_a?(Prism::ConstantPathNode)
                            [constant_path(pattern), nil, []]
                          else
                            [nil, nil, []]
                          end
            prefix = "#{name}::"
            raise ArgumentError, 'enum match pattern must name a direct variant of this enum' unless tag&.start_with?(prefix)
            tag = tag.delete_prefix(prefix)
            expected_fields = variants[tag]
            raise ArgumentError, "unknown #{name} tag #{tag}" unless expected_fields
            if fields.nil? && !expected_fields.empty?
              raise ArgumentError, "#{tag} pattern must bind every payload field"
            end
            if fields && (fields.sort != expected_fields.keys.sort || fields.uniq.length != fields.length)
              raise ArgumentError, "#{tag} pattern fields #{fields.inspect} do not match #{expected_fields.keys.inspect}"
            end
            raise ArgumentError, "#{tag} pattern must bind each payload field" if bindings.any?(&:nil?)
            line = source.lines[condition.location.start_line - 1].to_s
            { tag: tag, guarded: guarded || line.match?(/\bif\b/), fields: fields, bindings: bindings }
          end
          coverage = analyze_match(branches)
          { branches: branches, coverage: coverage, exhaustive: coverage[:exhaustive] }
        end

        private

        def find_case_match(node)
          return node if node.is_a?(Prism::CaseMatchNode)
          node.child_nodes.compact.each do |child|
            found = find_case_match(child)
            return found if found
          end
          nil
        end

        def constant_path(node)
          case node
          when Prism::ConstantReadNode then node.name.to_s
          when Prism::ConstantPathNode
            parent = constant_path(node.parent)
            parent ? "#{parent}::#{node.name}" : node.name.to_s
          end
        end

        def pattern_binding_name(element)
          return nil unless element.is_a?(Prism::AssocNode) && element.key.is_a?(Prism::SymbolNode)
          value = element.value
          value = value.value if value.is_a?(Prism::ImplicitNode)
          value.is_a?(Prism::LocalVariableTargetNode) ? value.name.to_s : nil
        end
      end

      module_function

      def parse(source)
        declarations = {}
        lines = source.lines
        i = 0
        while i < lines.length
          header = lines[i].strip.match(/\Aenum\s+([A-Z]\w*)\z/)
          unless header
            i += 1
            next
          end
          name = header[1]
          raise ArgumentError, "duplicate enum #{name}" if declarations.key?(name)
          variants = {}
          i += 1
          while i < lines.length && lines[i].strip != 'end'
            text = lines[i].strip
            unless text.empty?
              variant = text.match(/\A([A-Z]\w*)(?:\((.*?)\))?\z/) or raise ArgumentError, "invalid enum variant: #{text}"
              tag, fields_text = variant.captures
              raise ArgumentError, "duplicate enum tag #{tag}" if variants.key?(tag)
              fields = {}
              (fields_text || '').split(',').reject(&:empty?).each do |field_text|
                field = field_text.strip.match(/\A([a-z_]\w*)\s*:\s*(Integer|String|Bool)\z/) or raise ArgumentError, "invalid payload declaration #{field_text}"
                raise ArgumentError, "duplicate payload field #{field[1]}" if fields.key?(field[1])
                fields[field[1]] = field[2]
              end
              variants[tag] = fields
            end
            i += 1
          end
          raise ArgumentError, "enum #{name} has no closing end" if i >= lines.length
          raise ArgumentError, "enum #{name} must have at least one tag" if variants.empty?
          digest = Digest::SHA256.hexdigest([name, variants.map { |tag, fields| "#{tag}(#{fields.map { |k, v| "#{k}:#{v}" }.join(',')})" }].join("\n"))
          declarations[name] = Declaration.new(name: name, variants: variants, digest: digest)
          i += 1
        end
        declarations.freeze
      end
    end
  end
end
