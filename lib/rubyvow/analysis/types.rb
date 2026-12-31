# frozen_string_literal: true

require_relative '../ir/expression'

module RubyVow
  module Analysis
    # Nominal and refinement type rules for the Integer fragment. Newtypes are
    # invariant and never implicitly interchangeable with their representation.
    module Types
      module_function

      def refinement_constraints(type_name, variable, declarations)
        out = []
        seen = []
        current = type_name.to_s.delete_suffix('?')
        while (definition = declarations[current])
          raise ArgumentError, "cyclic type alias at #{current}" if seen.include?(current)
          seen << current
          if definition[:refinement]
            out << definition[:refinement].gsub(/\bself\b/, variable)
          end
          current = definition[:base]
        end
        out
      end

      def compatible?(actual, expected, declarations)
        subtype?(actual, expected, declarations)
      end

      def override_errors(base_method, override_method, declarations = {})
        errors = []
        base_params = Array(base_method[:params])
        override_params = Array(override_method[:params])
        if base_params.length != override_params.length
          return ['OVERRIDE_ARITY_MISMATCH']
        end
        base_params.zip(override_params).each do |base_param, override_param|
          # The child must accept every argument admitted by its parent.
          unless subtype?(base_param[:type], override_param[:type], declarations)
            errors << "OVERRIDE_PARAMETER_NOT_CONTRAVARIANT:#{base_param[:name]}"
          end
        end
        unless subtype?(override_method[:return_type], base_method[:return_type], declarations)
          errors << 'OVERRIDE_RETURN_NOT_COVARIANT'
        end

        base_clauses = Array(base_method[:clauses])
        override_clauses = Array(override_method[:clauses])
        base_requires = clause_texts(base_clauses, 'requires')
        override_requires = clause_texts(override_clauses, 'requires')
        errors << 'OVERRIDE_PRECONDITION_STRENGTHENED' unless (override_requires - base_requires).empty?
        base_ensures = clause_texts(base_clauses, 'ensures')
        override_ensures = clause_texts(override_clauses, 'ensures')
        errors << 'OVERRIDE_POSTCONDITION_WEAKENED' unless (base_ensures - override_ensures).empty?

        base_pure = base_clauses.any? { |clause| clause[:kind] == 'pure' }
        override_pure = override_clauses.any? { |clause| clause[:kind] == 'pure' }
        if base_pure && !override_pure
          errors << 'OVERRIDE_EFFECT_EXPANSION'
        elsif !base_pure
          # The current effect language has no closed effect row for an
          # impure method, so substitutability cannot be established.
          errors << 'OVERRIDE_EFFECTS_UNVERIFIABLE'
        end

        base_fails = clause_texts(base_clauses, 'fails').flat_map { |text| text.split(',').map(&:strip) }.uniq
        override_fails = clause_texts(override_clauses, 'fails').flat_map { |text| text.split(',').map(&:strip) }.uniq
        errors << 'OVERRIDE_EXCEPTION_SET_EXPANDED' unless (override_fails - base_fails).empty?
        base_no_raise = base_clauses.any? { |clause| clause[:kind] == 'no_raise' }
        override_no_raise = override_clauses.any? { |clause| clause[:kind] == 'no_raise' }
        errors << 'OVERRIDE_NO_RAISE_WEAKENED' if base_no_raise && !override_no_raise
        base_exception_posts = clause_texts(base_clauses, 'ensures_on').sort
        override_exception_posts = clause_texts(override_clauses, 'ensures_on').sort
        errors << 'OVERRIDE_EXCEPTION_POSTCONDITION_WEAKENED' unless (base_exception_posts - override_exception_posts).empty?
        errors.uniq
      end

      def clause_texts(clauses, kind)
        clauses.select { |clause| clause[:kind] == kind }.map do |clause|
          [clause[:exception], clause[:text]].compact.join(' ').gsub(/\s+/, ' ').strip
        end
      end

      # Assignability is covariant at the outer value position. Mutable
      # containers are invariant in every argument, so Array[Child] cannot be
      # passed as Array[Parent] even when Child <: Parent.
      def subtype?(actual, expected, declarations = {}, seen = [])
        actual = normalize_type(actual)
        expected = normalize_type(expected)
        return false unless known_type?(actual, declarations) && known_type?(expected, declarations)
        return true if actual == expected
        return false if seen.include?([actual, expected])

        actual_node = parse_type(actual)
        expected_node = parse_type(expected)
        return false unless actual_node && expected_node

        if expected_node[:kind] == :nullable
          return true if actual_node[:kind] == :nil
          actual_inner = actual_node[:kind] == :nullable ? actual_node[:inner] : actual_node
          return subtype?(format_type(actual_inner), format_type(expected_node[:inner]), declarations,
            seen + [[actual, expected]])
        end
        return false if actual_node[:kind] == :nullable || actual_node[:kind] == :nil

        if actual_node[:kind] == :generic || expected_node[:kind] == :generic
          return false unless actual_node[:kind] == :generic && expected_node[:kind] == :generic
          return false unless actual_node[:name] == expected_node[:name] && actual_node[:args].length == expected_node[:args].length
          return false unless %w[Array Hash].include?(actual_node[:name])
          return actual_node[:args].zip(expected_node[:args]).all? do |left, right|
            type_identity(format_type(left), declarations, []) == type_identity(format_type(right), declarations, [])
          end
        end

        return false unless actual_node[:kind] == :name && expected_node[:kind] == :name
        current = actual_node[:name]
        visited = seen.dup
        while (definition = declarations[current])
          return false if visited.include?([current, expected_node[:name]])
          visited << [current, expected_node[:name]]
          return false if definition[:kind].to_s == 'newtype'
          base = definition[:base].to_s
          return true if base == expected_node[:name]
          current = base
        end
        false
      rescue ArgumentError
        false
      end

      def parse_type(type)
        text = normalize_type(type)
        return nil if text.empty?
        if text.end_with?('?')
          inner = parse_type(text[0...-1])
          return inner && { kind: :nullable, inner: inner }
        end
        return { kind: :nil } if text == 'nil'
        open = text.index('[')
        if open
          return nil unless text.end_with?(']')
          name = text[0...open]
          return nil unless name.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
          args = split_type_arguments(text[(open + 1)...-1]).map { |item| parse_type(item) }
          return nil if args.empty? || args.any?(&:nil?)
          return { kind: :generic, name: name, args: args }
        end
        return nil unless text.match?(/\A(?:Integer|Bool|String|nil|[A-Z]\w*(?:::[A-Z]\w*)*)\z/)
        { kind: :name, name: text }
      end

      def known_type?(type, declarations = {})
        node = parse_type(type)
        return false unless node
        case node[:kind]
        when :nullable
          known_type?(format_type(node[:inner]), declarations)
        when :generic
          arity = { 'Array' => 1, 'Hash' => 2 }[node[:name]]
          arity && node[:args].length == arity && node[:args].all? { |arg| known_type?(format_type(arg), declarations) }
        when :nil
          true
        else
          %w[Integer Bool String].include?(node[:name]) || declarations.key?(node[:name])
        end
      end

      def split_type_arguments(text)
        items = []
        start = 0
        depth = 0
        text.to_s.each_char.with_index do |char, index|
          depth += 1 if char == '['
          depth -= 1 if char == ']'
          return [] if depth.negative?
          if char == ',' && depth.zero?
            items << text[start...index].strip
            start = index + 1
          end
        end
        return [] unless depth.zero?
        items << text[start..].to_s.strip
        return [] if items.any?(&:empty?)
        items
      end

      def normalize_type(type)
        type.to_s.gsub(/\s+/, '')
      end

      def format_type(node)
        case node[:kind]
        when :nullable then "#{format_type(node[:inner])}?"
        when :generic then "#{node[:name]}[#{node[:args].map { |arg| format_type(arg) }.join(',')}]"
        when :nil then 'nil'
        else node[:name].to_s
        end
      end

      def type_identity(type, declarations, seen)
        text = normalize_type(type)
        return nil if seen.include?(text)
        definition = declarations[text]
        return "newtype:#{text}" if definition&.dig(:kind).to_s == 'newtype'
        # Refinement aliases keep their identity inside invariant containers.
        return "type:#{text}" if definition && definition[:kind].to_s == 'type'
        parsed = parse_type(text)
        return nil unless parsed
        format_type(parsed)
      end

      # Checks runtime values at a trust boundary. Refinements are evaluated
      # only through the restricted IR expression evaluator.
      def value_matches?(type, value, declarations = {}, seen = [])
        text = normalize_type(type)
        return false if seen.include?(text)
        if text.end_with?('?')
          return true if value.nil?
          return value_matches?(text[0...-1], value, declarations, seen + [text])
        end
        return value.nil? if text == 'nil'

        if (definition = declarations[text])
          return false unless value_matches?(definition[:base], value, declarations, seen + [text])
          return true unless definition[:refinement]
          constraints = refinement_constraints(text, '__rv_value', declarations)
          return constraints.all? do |constraint|
            RubyVow::IR::Expression.new(constraint).evaluate('__rv_value' => value) == true
          end
        end

        parsed = parse_type(text)
        return false unless parsed
        return value.is_a?(Integer) if text == 'Integer'
        return value == true || value == false if text == 'Bool'
        return value.is_a?(String) if text == 'String'
        if parsed[:kind] == :generic
          case parsed[:name]
          when 'Array'
            parsed[:args].length == 1 && value.is_a?(Array) && value.all? do |item|
              value_matches?(format_type(parsed[:args].first), item, declarations, seen + [text])
            end
          when 'Hash'
            parsed[:args].length == 2 && value.is_a?(Hash) && value.all? do |key, item|
              value_matches?(format_type(parsed[:args][0]), key, declarations, seen + [text]) &&
                value_matches?(format_type(parsed[:args][1]), item, declarations, seen + [text])
            end
          else false
          end
        else
          false
        end
      rescue StandardError
        false
      end

      def narrow_nullable(type, variable:, predicate:, branch:)
        return type unless type.to_s.end_with?('?')
        positive = "#{variable}.nil?"
        negated = "!#{positive}"
        case predicate.gsub(/\s+/, '')
        when positive
          branch == :then ? 'nil' : type.delete_suffix('?')
        when negated
          branch == :then ? type.delete_suffix('?') : 'nil'
        else
          type
        end
      end
    end
  end
end
