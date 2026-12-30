# frozen_string_literal: true

module RubyVow
  module IR
    # Source-derived subset for pure Ruby methods with expressions, if/unless,
    # and early return. It builds a fresh control-flow IR from Prism nodes.
    class RubyFlow
      attr_reader :target, :params, :ir

      def self.from_file(path, target)
        source = File.read(path, encoding: 'UTF-8')
        from_source(source, target)
      end

      def self.from_source(source, target)
        parsed = Prism.parse(source)
        raise ParseError, parsed.errors.map(&:message).join('; ') unless parsed.success?
        definitions = []
        collect(parsed.value, nil, definitions)
        duplicate = definitions.group_by { |d| d[:target] }.find { |_t, list| list.length > 1 }
        raise ParseError, "duplicate source definition for #{duplicate.first}" if duplicate
        definition = definitions.find { |d| d[:target] == target }
        raise ParseError, "source target not found: #{target}" unless definition
        new(source, definition)
      end

      def self.collect(node, current_class, definitions)
        return unless node.respond_to?(:child_nodes)
        klass = node.is_a?(Prism::ClassNode) ? node.constant_path&.location&.slice : current_class
        if node.is_a?(Prism::DefNode)
          singleton = node.receiver.is_a?(Prism::SelfNode)
          params_node = node.parameters
          definitions << { target: [klass, singleton ? '.' : '#', node.name].compact.join,
                           params: params_node ? params_node.requireds.map { |p| p.name.to_s } + params_node.keywords.map { |p| p.name.to_s } : [],
                           unsupported_params: params_node && (!params_node.optionals.empty? || params_node.rest || !params_node.posts.empty? || params_node.keyword_rest || params_node.block || params_node.keywords.any? { |p| !p.is_a?(Prism::RequiredKeywordParameterNode) }),
                           body: node.body, name: node.name.to_s }
        end
        node.child_nodes.compact.each { |child| collect(child, klass, definitions) }
      end

      def initialize(source, definition)
        @source = source
        @target = definition[:target]
        @params = definition[:params]
        raise ParseError, 'optional, rest, post, and block parameters are unsupported' if definition[:unsupported_params]
        raise ParseError, 'only required positional or keyword parameters are supported' if @params.empty? || @params.length > 4
        raise ParseError, 'method body is empty' unless definition[:body]
        @ir = lower_sequence(definition[:body], nil)
      end

      def smt = emit(ir, :smt)
      def lean = emit(ir, :lean)

      def evaluate(env)
        evaluate_ir(ir, env)
      end

      private

      def lower_sequence(statements, continuation)
        nodes = statements.is_a?(Prism::StatementsNode) ? statements.body : [statements].compact
        result = continuation
        nodes.reverse_each do |node|
          result = case node
                   when Prism::ReturnNode
                     args = node.arguments&.arguments || []
                     raise ParseError, 'bare return is unsupported' unless args.length == 1
                     [:expr, expression(args.first)]
                   when Prism::IfNode
                     condition = expression(node.predicate)
                     consequent = lower_sequence(node.statements, result)
                     alternative = if node.subsequent.is_a?(Prism::ElseNode)
                                     lower_sequence(node.subsequent.statements, result)
                                   elsif node.subsequent
                                     lower_sequence(node.subsequent, result)
                                   else
                                     result
                                   end
                     raise ParseError, 'if without an else path is unsupported' unless alternative
                     [:ite, condition, consequent, alternative]
                   when Prism::LocalVariableWriteNode
                     value = expression(node.value)
                     result ? [:let, node.name.to_s, value, result] : [:expr, value]
                   when Prism::UnlessNode
                     condition = expression(node.predicate)
                     consequent = lower_sequence(node.statements, result)
                     raise ParseError, 'unless without a continuation is unsupported' unless result
                     [:ite, IR::Expression.new("!(#{node.predicate.location.slice})"), consequent, result]
                   else
                     if result
                       # A discarded expression is allowed only when it is a literal/local read.
                       expression(node)
                       result
                     else
                       [:expr, expression(node)]
                     end
                   end
        end
        result || (nodes.empty? ? nil : nil)
      end

      def expression(node)
        return IR::Expression.new(node.location.slice)
      rescue ParseError => e
        raise ParseError, "unsupported source expression at line #{node.location.start_line}: #{e.message}"
      end

      def emit(node, language)
        raise ParseError, 'method has no normal result' unless node
        case node[0]
        when :expr then node[1].public_send(language)
        when :let
          value = node[2].public_send(language)
          body = emit(node[3], language)
          language == :smt ? "(let ((#{node[1]} #{value})) #{body})" : "(let #{node[1]} := #{value}; #{body})"
        when :ite
          cond = node[1].public_send(language)
          yes = emit(node[2], language)
          no = emit(node[3], language)
          language == :smt ? "(ite #{cond} #{yes} #{no})" : "(if #{cond} then #{yes} else #{no})"
        end
      end

      def evaluate_ir(node, env)
        case node[0]
        when :expr then node[1].evaluate(env)
        when :let
          value = node[2].evaluate(env)
          evaluate_ir(node[3], env.merge(node[1] => value))
        when :ite then node[1].evaluate(env) ? evaluate_ir(node[2], env) : evaluate_ir(node[3], env)
        end
      end
    end
  end
end
