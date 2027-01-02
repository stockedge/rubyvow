# frozen_string_literal: true

module RubyVow
  module IR
    # Source-derived subset for pure Ruby methods with expressions, if/unless,
    # and early return. It builds a fresh control-flow IR from Prism nodes.
    class RubyFlow
      attr_reader :target, :params, :ir, :inlined_static_calls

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
        new(source, definition, definitions, parsed.value)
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
                           body: node.body, name: node.name.to_s, node: node }
        end
        node.child_nodes.compact.each { |child| collect(child, klass, definitions) }
      end

      def initialize(source, definition, definitions = [], root = nil)
        @source = source
        @target = definition[:target]
        @params = definition[:params]
        @class_name = @target.split(/[.#]/, 2).first
        @static_methods = definitions.select { |item| item[:target].start_with?("#{@class_name}.") }
          .to_h { |item| [item[:name], item] }
        @static_inlining_allowed = static_class_shape?(root)
        @inline_stack = []
        @inlined_static_calls = []
        raise ParseError, 'optional, rest, post, and block parameters are unsupported' if definition[:unsupported_params]
        raise ParseError, 'only required positional or keyword parameters are supported' if @params.empty? || @params.length > 4
        raise ParseError, 'method body is empty' unless definition[:body]
        @ir = lower_sequence(definition[:body], nil)
        raise ParseError, 'method body has no modeled normal exit' unless @ir
      end

      def smt = emit(ir, :smt)
      def lean = emit(ir, :lean)

      def evaluate(env)
        evaluate_ir(ir, env)
      end

      def inferred_type(environment = {})
        infer_ir(ir, environment)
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
                     raise ParseError, 'multiple statements in a conditional branch are unsupported' if Array(node.statements&.body).length > 1
                     consequent = lower_sequence(node.statements, result)
                     alternative = conditional_alternative(node.subsequent, result)
                     [:ite, condition, consequent, alternative]
                   when Prism::LocalVariableWriteNode
                     value = expression(node.value)
                     result ? [:let, node.name.to_s, value, result] : [:expr, value]
                   when Prism::UnlessNode
                     condition = IR::Expression.new("!(#{node.predicate.location.slice})")
                     raise ParseError, 'multiple statements in a conditional branch are unsupported' if Array(node.statements&.body).length > 1
                     consequent = lower_sequence(node.statements, result)
                     alternative = conditional_alternative(node.else_clause, result)
                     [:ite, condition, consequent, alternative]
                   when Prism::BeginNode
                     lower_begin(node, result)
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

      def conditional_alternative(clause, continuation)
        if clause.is_a?(Prism::ElseNode)
          raise ParseError, 'multiple statements in a conditional branch are unsupported' if Array(clause.statements&.body).length > 1
          lower_sequence(clause.statements, continuation)
        elsif clause
          lower_sequence(clause, continuation)
        else
          continuation || [:expr, IR::Expression.new('nil')]
        end
      end

      def lower_begin(node, continuation)
        rescue_clause = node.rescue_clause
        ensure_clause = node.ensure_clause
        return nil unless harmless_ensure?(ensure_clause)
        if rescue_clause
          return nil if rescue_clause.subsequent
          body = Array(node.statements&.body)
          raise_node = body.fetch(0) if body.length == 1
          exception = exact_raise_class(raise_node)
          handled = Array(rescue_clause.exceptions).map { |item| item.location.slice }
          return nil unless exception && handled == [exception]
          return lower_sequence(rescue_clause.statements, continuation)
        end
        lower_sequence(node.statements, continuation)
      end

      def exact_raise_class(node)
        return nil unless node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :raise
        arguments = node.arguments&.arguments || []
        return nil unless arguments.length == 1 && arguments.first.is_a?(Prism::ConstantReadNode)
        arguments.first.location.slice
      end

      def harmless_ensure?(clause)
        return true unless clause
        statements = Array(clause.statements&.body)
        !statements.empty? && statements.all? do |statement|
          statement.is_a?(Prism::IntegerNode) || statement.is_a?(Prism::TrueNode) ||
            statement.is_a?(Prism::FalseNode) || statement.is_a?(Prism::NilNode)
        end
      end

      def expression(node)
        return IR::Expression.new(expand_static_calls(node))
      rescue ParseError => e
        raise ParseError, "unsupported source expression at line #{node.location.start_line}: #{e.message}"
      end

      # Inline only same-class static helpers whose complete body is one
      # expression and whose parameters are required positional arguments.
      # The expansion is derived from the parsed source AST; unsupported or
      # dynamic calls continue to fail in the restricted expression parser.
      def expand_static_calls(node)
        return node.location.slice unless node.is_a?(Prism::CallNode)
        name = node.name.to_s
        same_class = node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name.to_s == @class_name
        return node.location.slice unless same_class
        raise ParseError, "static helper #{name} uses dynamic or safe-navigation dispatch" unless
          node.call_operator_loc&.slice == '.' && !node.block
        helper = @static_methods[name]
        raise ParseError, "static helper #{name} is not defined in #{@class_name}" unless helper
        raise ParseError, "static helper #{name} is outside the closed source class" unless @static_inlining_allowed
        raise ParseError, "recursive static helper #{name} is unsupported" if @inline_stack.include?(name)
        method_node = helper[:node]
        parameters = method_node.parameters
        unless parameters && parameters.requireds.length == helper[:params].length &&
               parameters.keywords.empty? && parameters.optionals.empty? && parameters.posts.empty? &&
               parameters.rest.nil? && parameters.keyword_rest.nil? && parameters.block.nil?
          raise ParseError, "static helper #{name} requires required positional parameters"
        end
        arguments = node.arguments&.arguments || []
        raise ParseError, "static helper #{name} arity mismatch" unless arguments.length == helper[:params].length
        unless arguments.all? { |argument| safe_static_argument?(argument) }
          raise ParseError, "static helper #{name} arguments must be literals or local parameters"
        end
        body_nodes = method_node.body.is_a?(Prism::StatementsNode) ? method_node.body.body : []
        raise ParseError, "static helper #{name} must have one expression body" unless body_nodes.length == 1
        body = body_nodes.first
        raise ParseError, "static helper #{name} body must be an expression" unless body.is_a?(Prism::CallNode) ||
          body.is_a?(Prism::LocalVariableReadNode) || body.is_a?(Prism::IntegerNode) ||
          body.is_a?(Prism::TrueNode) || body.is_a?(Prism::FalseNode) || body.is_a?(Prism::NilNode) ||
          body.is_a?(Prism::ParenthesesNode) || body.type == :call_node

        replacements = helper[:params].zip(arguments).to_h do |parameter, argument|
          [parameter, expand_static_calls(argument)]
        end
        @inlined_static_calls << { name: name, source: node.location.slice.to_s }
        reads = []
        walk = lambda do |child|
          reads << child if child.is_a?(Prism::LocalVariableReadNode) && replacements.key?(child.name.to_s)
          child.child_nodes.compact.each { |nested| walk.call(nested) } if child.respond_to?(:child_nodes)
        end
        walk.call(body)
        expanded = body.location.slice.b.dup
        body_start = body.location.start_offset
        reads.sort_by { |read| -read.location.start_offset }.each do |read|
          start = read.location.start_offset - body_start
          finish = start + read.location.length
          expanded[start...finish] = "(#{replacements.fetch(read.name.to_s).b})"
        end
        @inline_stack << name
        begin
          parsed = Prism.parse(expanded)
          raise ParseError, "static helper #{name} expansion does not parse" unless parsed.success?
          expanded_node = parsed.value.statements&.body&.first
          raise ParseError, "static helper #{name} expansion is empty" unless expanded_node
          expand_static_calls(expanded_node)
        ensure
          @inline_stack.pop
        end
      end

      def safe_static_argument?(node)
        return safe_static_argument?(node.body.first) if node.is_a?(Prism::ParenthesesNode) && node.body&.first
        node.is_a?(Prism::LocalVariableReadNode) || node.is_a?(Prism::IntegerNode) ||
          node.is_a?(Prism::TrueNode) || node.is_a?(Prism::FalseNode) || node.is_a?(Prism::NilNode)
      end

      def static_class_shape?(root)
        return false unless root
        top_level = root.statements&.body || []
        return false unless top_level.length == 1 && top_level.first.is_a?(Prism::ClassNode)
        klass = top_level.first
        return false unless klass.constant_path.is_a?(Prism::ConstantReadNode) &&
          klass.constant_path.name.to_s == @class_name && klass.superclass.nil?
        definitions = klass.body&.body || []
        definitions.all? { |item| item.is_a?(Prism::DefNode) && item.receiver.is_a?(Prism::SelfNode) }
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

      def infer_ir(node, environment)
        case node[0]
        when :expr
          node[1].inferred_type(node[1].tree, environment)
        when :let
          value_type = node[2].inferred_type(node[2].tree, environment)
          return :type_error if value_type == :type_error || value_type == :unknown
          infer_ir(node[3], environment.merge(node[1] => value_type))
        when :ite
          condition_type = node[1].inferred_type(node[1].tree, environment)
          return :type_error unless condition_type == :boolean
          yes_type = infer_ir(node[2], environment)
          no_type = infer_ir(node[3], environment)
          yes_type == no_type ? yes_type : :type_error
        else
          :type_error
        end
      end
    end
  end
end
