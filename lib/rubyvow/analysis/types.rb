# frozen_string_literal: true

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
        compatible_inner?(actual.to_s, expected.to_s, declarations, [])
      end

      def compatible_inner?(actual, expected, declarations, seen)
        return true if actual == expected
        return false if actual.to_s.end_with?('?') || expected.to_s.end_with?('?')
        return false if seen.include?(actual)
        actual_def = declarations[actual]
        expected_def = declarations[expected]
        return false if actual_def&.dig(:kind).to_s == 'newtype' || expected_def&.dig(:kind).to_s == 'newtype'
        base = actual_def&.dig(:base)
        return false unless base
        compatible_inner?(base, expected, declarations, seen + [actual])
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
