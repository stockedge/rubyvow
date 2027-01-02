# frozen_string_literal: true

require 'digest'

module RubyVow
  module Analysis
    # RBS contributes type facts only. It does not contribute contracts,
    # effects, purity, or proof obligations.
    module RBSTypes
      module_function

      def sidecar_path(path)
        extension = File.extname(path.to_s)
        return nil unless %w[.rb .rbv .rbvs].include?(extension)
        path.to_s.sub(/\.(?:rb|rbv|rbvs)\z/, '.rbs')
      end

      def check(source, methods, implementation_source: nil)
        require 'rbs'
        text = source.to_s.b.dup.force_encoding(Encoding::UTF_8)
        raise EncodingError, 'RBS input must be valid UTF-8' unless text.valid_encoding?
        _buffer, _comments, declarations = RBS::Parser.parse_signature(text)
        errors = []
        seen_targets = {}
        implementation_methods = implementation_source ? implementation_method_index(implementation_source) : nil
        visit = lambda do |declaration, namespace|
          case declaration
          when RBS::AST::Declarations::Class, RBS::AST::Declarations::Module
            type_name = declaration.name
            parts = type_name.namespace.path.map(&:to_s) + [type_name.name.to_s]
            full_name = (type_name.namespace.absolute? ? [] : namespace.split('::')) + parts
            full_name = full_name.reject(&:empty?).join('::')
            declaration.members.each { |member| visit.call(member, full_name) }
          when RBS::AST::Members::MethodDefinition
            owner = namespace
            singleton = declaration.kind == :singleton
            target = "#{owner}#{singleton ? '.' : '#'}#{declaration.name}"
            if seen_targets[target]
              errors << { code: 'RBS_DUPLICATE_METHOD', message: "RBS method #{target} is declared more than once" }
              next
            end
            seen_targets[target] = true
            candidates = methods.select { |method| method[:target] == target }
            if candidates.empty?
              if implementation_methods
                implementation = implementation_methods[target]
                if implementation.nil?
                  errors << { code: 'RBS_SOURCE_METHOD_MISSING', message: "RBS method #{target} has no implementation in the adjacent Ruby source" }
                  next
                end
                signature = declaration.overloads.first.method_type.type
                if implementation != signature.required_positionals.length
                  errors << { code: 'RBS_ARITY_MISMATCH', message: "RBS method #{target} has a different arity from the Ruby implementation" }
                end
              end
              next
            end
            if candidates.length != 1
              errors << { code: 'RBS_SOURCE_DUPLICATE_METHOD', message: "RubyVow method #{target} is declared more than once" }
              next
            end
            if declaration.overloads.length != 1
              errors << { code: 'RBS_OVERLOAD_UNSUPPORTED', message: "RBS method #{target} must have one overload" }
              next
            end
            signature = declaration.overloads.first.method_type.type
            params = signature.required_positionals
            if signature.optional_positionals.any? || signature.rest_positionals ||
               signature.trailing_positionals.any? || signature.required_keywords.any? ||
               signature.optional_keywords.any? || signature.rest_keywords
              errors << { code: 'RBS_PARAMETERS_UNSUPPORTED', message: "RBS method #{target} must use required positional parameters" }
              next
            end
            method = candidates.first
            declared_params = Array(method[:params])
            unless params.length == declared_params.length
              errors << { code: 'RBS_ARITY_MISMATCH', message: "RBS method #{target} has a different arity" }
              next
            end
            params.each_with_index do |param, index|
              rbs_type = type_name(param.type)
              next if rbs_type == declared_params[index][:type]
              errors << { code: 'RBS_PARAMETER_TYPE_MISMATCH', message: "RBS parameter #{index + 1} of #{target} is #{rbs_type}, RubyVow declares #{declared_params[index][:type]}" }
            end
            return_type = type_name(signature.return_type)
            if return_type != method[:return_type]
              errors << { code: 'RBS_RETURN_TYPE_MISMATCH', message: "RBS return type of #{target} is #{return_type}, RubyVow declares #{method[:return_type]}" }
            end
          end
        end
        declarations.each { |declaration| visit.call(declaration, '') }
        { errors: errors, digest: Digest::SHA256.hexdigest(source.to_s.b), signature_count: declarations.length }
      rescue LoadError => error
        { errors: [{ code: 'RBS_UNAVAILABLE', message: error.message }], digest: Digest::SHA256.hexdigest(source.to_s.b), signature_count: 0 }
      rescue StandardError => error
        code = defined?(RBS::ParsingError) && error.is_a?(RBS::ParsingError) || error.is_a?(EncodingError) ? 'RBS_PARSE_ERROR' : 'RBS_INPUT_ERROR'
        { errors: [{ code: code, message: error.message }], digest: Digest::SHA256.hexdigest(source.to_s.b), signature_count: 0 }
      end

      def implementation_method_index(source)
        text = source.to_s.dup.force_encoding(Encoding::UTF_8)
        raise EncodingError, 'Ruby implementation must be valid UTF-8' unless text.valid_encoding?
        parsed = Prism.parse(text)
        raise ArgumentError, 'Ruby implementation parse failed' unless parsed.success?
        methods = {}
        visit = lambda do |node, namespace|
          return unless node.respond_to?(:type)
          case node.type
          when :class_node, :module_node
            name = text.byteslice(node.constant_path.location.start_offset, node.constant_path.location.length)
            child = namespace.empty? ? name : "#{namespace}::#{name}"
            visit.call(node.body, child)
          when :def_node
            receiver = node.receiver ? '.' : '#'
            target = "#{namespace}#{receiver}#{node.name}"
            parameters = node.parameters
            count = parameters.requireds.length + parameters.optionals.length + parameters.posts.length
            count += parameters.keywords.length
            count += 1 if parameters.keyword_rest
            count += 1 if parameters.rest
            methods[target] = count
          else
            node.compact_child_nodes.each { |child| visit.call(child, namespace) }
          end
        end
        parsed.value.compact_child_nodes.each { |node| visit.call(node, '') }
        methods
      end

      def type_name(type)
        case type
        when RBS::Types::Bases::Bool then 'Bool'
        when RBS::Types::Bases::Nil then 'nil'
        when RBS::Types::Bases::Any then 'untyped'
        when RBS::Types::Bases::Instance then type.name.to_s
        when RBS::Types::Optional then "#{type_name(type.type)}?"
        when RBS::Types::ClassInstance
          name = type.name.to_s.delete_prefix('::')
          type.args.empty? ? name : "#{name}[#{type.args.map { |arg| type_name(arg) }.join(', ')}]"
        else
          type.to_s
        end
      end
    end
  end
end
