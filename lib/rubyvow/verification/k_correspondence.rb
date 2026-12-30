# frozen_string_literal: true

module RubyVow
  module Verification
    # K correspondence checker for the primitive expression/control-flow slice.
    # Both the Prism source AST and RubyFlow IR are independently encoded to
    # Lean terms; the result is conditional on those encoders matching K.
    class KCorrespondence
      def check(source, target:, parameter_types: {}, ir_override: nil, declared_exceptions: [], record_declarations: {})
        flow = begin
          IR::RubyFlow.from_source(source, target)
        rescue IR::ParseError
          nil
        end
        parsed = Prism.parse(source)
        method = find_method(parsed.value, target.to_s.split(/[.#]/).last)
        @target_name = method.name.to_s
        @static_methods = collect_static_methods(parsed.value, target.to_s.split(/[.#]/).first)
        @declared_exceptions = Array(declared_exceptions).map(&:to_s)
        @record_declarations = record_declarations.to_h { |name, fields| [name.to_s, Array(fields).map(&:to_s)] }
        @static_stack = []
        @ir_static_stack = []
        source_tree = compile_sequence(method.body, nil)
        ir_tree = compile_ir_sequence(method.body, nil)
        params = method.parameters ? method.parameters.requireds.map { |p| p.name.to_s } + method.parameters.keywords.map { |p| p.name.to_s } : []
        emitted_ruby = "def __rubyvow_emitted(#{params.join(', ')})\n#{emit_ruby_ast(ir_tree)}\nend"
        reparsed_ruby = Prism.parse(emitted_ruby)
        raise ArgumentError, 'emitted Ruby does not reparse' unless reparsed_ruby.success?
        reparsed_method = find_method(reparsed_ruby.value, '__rubyvow_emitted')
        reparsed_ir_tree = compile_ir_sequence(reparsed_method.body, nil)
        raise ArgumentError, 'reparsed emitted Ruby differs from translated IR' unless reparsed_ir_tree == ir_tree
        source_term = emit_source(source_tree)
        target_ir_tree = ir_override ? [:expr, ir_override_tree(ir_override)] : ir_tree
        target_term = emit_ir_ast(target_ir_tree)
        types = params.to_h { |name| [name, parameter_types.fetch(name, 'Integer')] }
        vars = params.map { |name| "(#{name} : #{lean_type(types[name])})" }.join(' ')
        lean_source = source_semantics_proof(source_tree, target_ir_tree, emitted_ruby)
        lean = Lean.new.check(lean_source)
        if lean[:valid]
          obligation = { id: "#{target}:k_correspondence", claim: 'K, IR, and reparsed erased Ruby have equal value and exception outcomes with no extra exit',
                         status: 'CONDITIONAL', scope: 'K primitive translated IR', backend: 'lean', assurance: 'kernel_checked_generated_model',
                         assumptions: ['Prism-to-K and K-to-Lean encoders preserve source semantics'],
                         evidence: { lean_source: lean_source, lean_output: lean[:output], lean_valid: true, used_axioms: lean[:used_axioms] || [], source_term: source_term, ir_term: target_term, emitted_ruby: emitted_ruby, emitted_ruby_reparsed: true, record_declarations: @record_declarations, declared_exceptions: @declared_exceptions },
                         counterexample: nil, reason_codes: ['K_TRANSLATION_TCB'] }
          return { status: 'CONDITIONAL', obligations: [obligation], errors: [] }
        end
        counterexample = flow && ir_override ? replay_difference(flow, ir_override, types) : nil
        if counterexample
          obligation = { id: "#{target}:k_correspondence", claim: 'K source and IR evaluations agree', status: 'REFUTED', scope: 'K primitive translated IR', backend: 'independent_ir_replay', assurance: 'bounded_concrete_replay',
                         evidence: { lean_source: lean_source, lean_output: lean[:output], lean_valid: false }, counterexample: counterexample, reason_codes: ['K_CORRESPONDENCE_MISMATCH'] }
          return { status: 'REFUTED', obligations: [obligation], errors: [] }
        end
        { status: 'UNKNOWN', obligations: [{ id: "#{target}:k_correspondence", claim: 'K source and IR evaluations agree', status: 'UNKNOWN', scope: 'K primitive translated IR', backend: 'lean', assurance: 'unknown', evidence: { lean_source: lean_source, lean_output: lean[:output], lean_valid: false }, counterexample: nil, reason_codes: ['K_PROOF_OR_REPLAY_UNKNOWN'] }], errors: [] }
      rescue IR::ParseError, ArgumentError, KeyError => error
        { status: 'UNKNOWN', obligations: [], errors: [{ code: 'K_UNSUPPORTED', message: error.message }], reason_codes: ['K_UNSUPPORTED'] }
      end

      private

      def find_method(root, name)
        found = []
        walk = lambda do |node|
          found << node if node.is_a?(Prism::DefNode) && node.name.to_s == name
          node.child_nodes.compact.each { |child| walk.call(child) } if node.respond_to?(:child_nodes)
        end
        walk.call(root)
        raise ArgumentError, "target not unique: #{name}" unless found.length == 1
        found.first
      end

      def collect_static_methods(root, target_class)
        found = {}
        walk = lambda do |node, current_class|
          next unless node.respond_to?(:child_nodes)
          klass = node.is_a?(Prism::ClassNode) ? node.constant_path&.location&.slice : current_class
          if node.is_a?(Prism::DefNode) && node.receiver.is_a?(Prism::SelfNode) && klass == target_class
            raise ArgumentError, "duplicate static definition #{node.name}" if found.key?(node.name.to_s)
            found[node.name.to_s] = node
          end
          node.child_nodes.compact.each { |child| walk.call(child, klass) }
        end
        walk.call(root, nil)
        found
      end

      def ir_override_tree(text)
        return IR::Expression.new(text).tree
      rescue IR::ParseError
        parsed = Prism.parse(text)
        raise ArgumentError, 'IR override is not one Ruby expression' unless parsed.success? && parsed.value.statements.body.length == 1
        ir_expr(parsed.value.statements.body.first)
      end

      def inline_static_call(name, argument_node, mode)
        method = @static_methods[name]
        raise ArgumentError, "call #{name} is not a same-class static method" unless method
        raise ArgumentError, "recursive static call #{name} is unsupported" if @static_stack.include?(name)
        parameters = method.parameters
        raise ArgumentError, "static helper #{name} must have one required positional parameter" unless parameters && parameters.requireds.length == 1 && parameters.keywords.empty?
        body_nodes = method.body.is_a?(Prism::StatementsNode) ? method.body.body : [method.body].compact
        raise ArgumentError, "static helper #{name} must have one expression" unless body_nodes.length == 1
        @static_stack << name
        begin
          argument = mode == :source ? source_expr(argument_node) : ir_expr(argument_node)
          body = mode == :source ? source_expr(body_nodes.first) : ir_expr(body_nodes.first)
          [:inline, parameters.requireds.first.name.to_s, argument, body]
        ensure
          @static_stack.pop
        end
      end

      def compile_sequence(node, continuation)
        nodes = node.is_a?(Prism::StatementsNode) ? node.body : [node].compact
        result = continuation
        nodes.reverse_each do |statement|
          result = case statement
                   when Prism::ReturnNode
                     args = statement.arguments&.arguments || []
                     raise ArgumentError, 'bare return is outside the K subset' unless args.length == 1
                     [:expr, source_expr(args.first)]
                   when Prism::IfNode
                     yes = compile_sequence(statement.statements, result)
                     following = statement.subsequent
                     no = if following.is_a?(Prism::ElseNode)
                            compile_sequence(following.statements, result)
                          elsif following.is_a?(Prism::IfNode)
                            compile_sequence(following, result)
                          else
                            result
                          end
                     raise ArgumentError, 'if without else or continuation is unsupported' unless no
                     [:ite, source_expr(statement.predicate), yes, no]
                   when Prism::LocalVariableWriteNode
                     value = source_expr(statement.value)
                     result ? [:let, statement.name.to_s, value, result] : [:expr, value]
                   else
                     raise ArgumentError, "discarded K statement unsupported: #{statement.class}" if result
                     [:expr, source_expr(statement)]
                   end
        end
        result
      end

      def compile_ir_sequence(node, continuation)
        nodes = node.is_a?(Prism::StatementsNode) ? node.body : [node].compact
        result = continuation
        nodes.reverse_each do |statement|
          result = case statement
                   when Prism::ReturnNode
                     args = statement.arguments&.arguments || []
                     raise ArgumentError, 'bare return is outside the K subset' unless args.length == 1
                     [:expr, ir_expr(args.first)]
                   when Prism::IfNode
                     following = statement.subsequent
                     no = if following.is_a?(Prism::ElseNode)
                            compile_ir_sequence(following.statements, result)
                          elsif following.is_a?(Prism::IfNode)
                            compile_ir_sequence(following, result)
                          else
                            result
                          end
                     raise ArgumentError, 'if without else or continuation is unsupported' unless no
                     [:ite, ir_expr(statement.predicate), compile_ir_sequence(statement.statements, result), no]
                   when Prism::LocalVariableWriteNode
                     value = ir_expr(statement.value)
                     result ? [:let, statement.name.to_s, value, result] : [:expr, value]
                   when Prism::BeginNode
                     compile_ir_sequence(statement.statements, result)
                   else
                     raise ArgumentError, "discarded K statement unsupported: #{statement.class}" if result
                     [:expr, ir_expr(statement)]
                   end
        end
        result
      end

      def source_expr(node)
        case node
        when Prism::ParenthesesNode
          body = node.body
          expressions = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
          raise ArgumentError, 'parentheses must contain one expression' unless expressions.length == 1
          source_expr(expressions.first)
        when Prism::IntegerNode then [:int, node.value]
        when Prism::TrueNode then [:bool, true]
        when Prism::FalseNode then [:bool, false]
        when Prism::NilNode then [:nil]
        when Prism::LocalVariableReadNode then [:var, node.name.to_s]
        when Prism::AndNode then [:binary, '&&', source_expr(node.left), source_expr(node.right)]
        when Prism::OrNode then [:binary, '||', source_expr(node.left), source_expr(node.right)]
        when Prism::CallNode
          name = node.name.to_s
          if node.receiver.nil? && name == 'raise'
            exception = node.arguments&.arguments&.first
            exception_name = exception&.respond_to?(:name) ? exception.name.to_s : exception&.location&.slice
            raise ArgumentError, 'raise requires a declared exception constant' unless exception_name&.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
            raise ArgumentError, "undeclared exception #{exception_name}" unless @declared_exceptions.include?(exception_name)
            raise ArgumentError, "undeclared exception #{exception_name}" unless @declared_exceptions.include?(exception_name)
            return [:raise, exception_name]
          end
          if node.receiver.is_a?(Prism::ConstantReadNode) && name == 'new'
            args = node.arguments&.arguments || []
            record_name = node.receiver.name.to_s
            fields = @record_declarations[record_name]
            raise ArgumentError, "record #{record_name} is not declared" unless fields
            raise ArgumentError, "record #{record_name} must declare exactly two fields" unless fields.length == 2
            raise ArgumentError, "record #{record_name} constructor arity mismatch" unless args.length == fields.length
            return [:record, record_name, fields, source_expr(args[0]), source_expr(args[1])]
          end
          if node.receiver && node.arguments.nil?
            record_value = unwrap_parentheses(node.receiver)
            record_name = record_value.is_a?(Prism::CallNode) && record_value.name == :new ? record_value.receiver&.name&.to_s : nil
            fields = @record_declarations[record_name] if record_name
            index = fields&.index(name)
            return [:field, name, index, source_expr(node.receiver)] if index
          end
          if (node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)) && node.arguments&.arguments&.length == 1 && name.match?(/\A[a-z_]\w*\z/)
            return inline_static_call(name, node.arguments.arguments.first, :source)
          end
          if node.receiver && node.arguments.nil? && %w[! - -@].include?(name)
            [:unary, name == '-@' ? '-' : name, source_expr(node.receiver)]
          elsif node.receiver && node.arguments&.arguments&.length == 1 && %w[+ - * == != < <= > >= && ||].include?(name)
            [:binary, name, source_expr(node.receiver), source_expr(node.arguments.arguments.first)]
          elsif node.receiver.nil? && node.name == :nil? && node.arguments.nil?
            [:nil]
          else
            raise ArgumentError, "method call #{name} is outside the K primitive slice"
          end
        else
          raise ArgumentError, "K expression unsupported: #{node.class}"
        end
      end

      def ir_expr(node)
        case node
        when Prism::ParenthesesNode
          body = node.body
          expressions = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
          raise ArgumentError, 'parentheses must contain one expression' unless expressions.length == 1
          ir_expr(expressions.first)
        when Prism::IntegerNode then [:integer, node.value]
        when Prism::TrueNode then [:boolean, true]
        when Prism::FalseNode then [:boolean, false]
        when Prism::NilNode then [:nil]
        when Prism::LocalVariableReadNode then [:variable, node.name.to_s]
        when Prism::AndNode then [:andThen, ir_expr(node.left), ir_expr(node.right)]
        when Prism::OrNode then [:orElse, ir_expr(node.left), ir_expr(node.right)]
        when Prism::BeginNode
          body = compile_ir_sequence(node.statements, nil)
          control_as_expr(body)
        when Prism::CallNode
          name = node.name.to_s
          if node.receiver.nil? && name == 'raise'
            exception = node.arguments&.arguments&.first
            exception_name = exception&.respond_to?(:name) ? exception.name.to_s : exception&.location&.slice
            raise ArgumentError, 'raise requires a declared exception constant' unless exception_name&.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
            raise ArgumentError, "undeclared exception #{exception_name}" unless @declared_exceptions.include?(exception_name)
            raise ArgumentError, "undeclared exception #{exception_name}" unless @declared_exceptions.include?(exception_name)
            [:raise, exception_name]
          elsif node.receiver.is_a?(Prism::ConstantReadNode) && name == 'new'
            args = node.arguments&.arguments || []
            record_name = node.receiver.name.to_s
            fields = @record_declarations[record_name]
            raise ArgumentError, "record #{record_name} is not declared" unless fields
            raise ArgumentError, "record #{record_name} must declare exactly two fields" unless fields.length == 2
            raise ArgumentError, "record #{record_name} constructor arity mismatch" unless args.length == fields.length
            [:record, record_name, fields, ir_expr(args[0]), ir_expr(args[1])]
          elsif node.receiver && node.arguments.nil? && unwrap_parentheses(node.receiver).is_a?(Prism::CallNode) && unwrap_parentheses(node.receiver).name == :new
            record_value = unwrap_parentheses(node.receiver)
            record_name = record_value.receiver&.name&.to_s
            fields = @record_declarations[record_name] if record_name
            index = fields&.index(name)
            index ? [:field, name, index, ir_expr(node.receiver)] : (raise ArgumentError, "record field #{name} is undeclared")
          elsif (node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)) && node.arguments&.arguments&.length == 1 && name.match?(/\A[a-z_]\w*\z/)
            inline_static_call(name, node.arguments.arguments.first, :ir)
          elsif node.receiver && node.arguments&.arguments&.length == 1 && %w[+ - * == != < <= > >=].include?(name)
            [:binary, name, ir_expr(node.receiver), ir_expr(node.arguments.arguments.first)]
          elsif node.receiver && node.arguments.nil? && %w[! - -@].include?(name)
            [:unary, name == '-@' ? '-' : name, ir_expr(node.receiver)]
          else
            raise ArgumentError, "IR source call #{name} is unsupported"
          end
        else
          raise ArgumentError, "IR source expression unsupported: #{node.class}"
        end
      end

      def control_as_expr(node)
        case node&.first
        when :expr then node[1]
        when :let then [:inline, node[1], node[2], control_as_expr(node[3])]
        when :ite then [:branch, node[1], control_as_expr(node[2]), control_as_expr(node[3])]
        else raise ArgumentError, 'emitted Ruby block is not an expression'
        end
      end

      def unwrap_parentheses(node)
        current = node
        while current.is_a?(Prism::ParenthesesNode)
          body = current.body
          expressions = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
          return current unless expressions.length == 1
          current = expressions.first
        end
        current
      end

      def emit_source(tree)
        case tree[0]
        when :expr then emit_source(tree[1])
        when :let then "(let #{tree[1]} := #{emit_source(tree[2])}; #{emit_source(tree[3])})"
        when :ite then "(if #{emit_source(tree[1])} then #{emit_source(tree[2])} else #{emit_source(tree[3])})"
        when :int then tree[1].to_s
        when :bool then tree[1] ? 'true' : 'false'
        when :nil then '(none : Option Int)'
        when :var then tree[1]
        when :pair then "(#{emit_source(tree[1])}, #{emit_source(tree[2])})"
        when :record then "#{tree[1]}.new(#{emit_source(tree[3])}, #{emit_source(tree[4])})"
        when :inline then "(let #{tree[1]} := #{emit_source(tree[2])}; #{emit_source(tree[3])})"
        when :inline then "(let #{tree[1]} := #{emit_source(tree[2])}; #{emit_source(tree[3])})"
        when :first then "#{emit_source(tree[1])}.first"
        when :second then "#{emit_source(tree[1])}.second"
        when :field then "#{emit_source(tree[3])}.#{tree[1]}"
        when :call then "#{tree[1]}(#{emit_source(tree[2])})"
        when :raise then "raise #{tree[1]}"
        when :unary then tree[1] == '!' ? "(!#{emit_source(tree[2])})" : "(-#{emit_source(tree[2])})"
        when :binary
          if %w[== != < <= > >=].include?(tree[1])
            relation = { '==' => '=', '!=' => '≠', '<' => '<', '<=' => '≤', '>' => '>', '>=' => '≥' }.fetch(tree[1])
            return "(decide (#{emit_source(tree[2])} #{relation} #{emit_source(tree[3])}))"
          end
          op = { '&&' => '&&', '||' => '||', '==' => '=', '!=' => '≠', '<' => '<', '<=' => '≤', '>' => '>', '>=' => '≥', '+' => '+', '-' => '-', '*' => '*' }.fetch(tree[1])
          "(#{emit_source(tree[2])} #{op} #{emit_source(tree[3])})"
        end
      end

      def emit_ruby_ast(node)
        case node[0]
        when :expr then emit_ruby_expr(node[1])
        when :let then "#{node[1]} = #{emit_ruby_expr(node[2])}\n#{emit_ruby_ast(node[3])}"
        when :ite then "if #{emit_ruby_expr(node[1])}\n#{emit_ruby_ast(node[2])}\nelse\n#{emit_ruby_ast(node[3])}\nend"
        else raise ArgumentError, "unsupported emitted Ruby control #{node[0]}"
        end
      end

      def emit_ruby_expr(tree)
        case tree[0]
        when :integer then tree[1].to_s
        when :boolean then tree[1] ? 'true' : 'false'
        when :nil then 'nil'
        when :variable, :var then tree[1]
        when :pair then "Pair.new(#{emit_ruby_expr(tree[1])}, #{emit_ruby_expr(tree[2])})"
        when :record then "#{tree[1]}.new(#{emit_ruby_expr(tree[3])}, #{emit_ruby_expr(tree[4])})"
        when :first, :second then "(#{emit_ruby_expr(tree[1])}).#{tree[0]}"
        when :field then "(#{emit_ruby_expr(tree[3])}).#{tree[1]}"
        when :inline then "(begin\n#{tree[1]} = #{emit_ruby_expr(tree[2])}\n#{emit_ruby_expr(tree[3])}\nend)"
        when :raise then "raise #{tree[1]}"
        when :unary then "(#{tree[1]}#{emit_ruby_expr(tree[2])})"
        when :binary then "(#{emit_ruby_expr(tree[2])} #{tree[1]} #{emit_ruby_expr(tree[3])})"
        when :branch then "(if #{emit_ruby_expr(tree[1])}; #{emit_ruby_expr(tree[2])}; else; #{emit_ruby_expr(tree[3])}; end)"
        when :andThen then "(#{emit_ruby_expr(tree[1])} && #{emit_ruby_expr(tree[2])})"
        when :orElse then "(#{emit_ruby_expr(tree[1])} || #{emit_ruby_expr(tree[2])})"
        else raise ArgumentError, "unsupported emitted Ruby expression #{tree[0]}"
        end
      end

      def emit_ir(node)
        case node[0]
        when :expr then emit_ir_expr(node[1].tree)
        when :let then "(let #{node[1]} := #{emit_ir_expr(node[2].tree)}; #{emit_ir(node[3])})"
        when :ite then "(if #{emit_ir_expr(node[1].tree)} then #{emit_ir(node[2])} else #{emit_ir(node[3])})"
        end
      end

      def emit_ir_expr(tree)
        case tree[0]
        when :integer then tree[1].to_s
        when :nil then '(none : Option Int)'
        when :var then tree[1]
        when :unary then tree[1] == '!' ? "(!#{emit_ir_expr(tree[2])})" : "(-#{emit_ir_expr(tree[2])})"
        when :binary
          if %w[== != < <= > >=].include?(tree[1])
            relation = { '==' => '=', '!=' => '≠', '<' => '<', '<=' => '≤', '>' => '>', '>=' => '≥' }.fetch(tree[1])
            return "(decide (#{emit_ir_expr(tree[2])} #{relation} #{emit_ir_expr(tree[3])}))"
          end
          op = { '&&' => '&&', '||' => '||', '==' => '=', '!=' => '≠', '<' => '<', '<=' => '≤', '>' => '>', '>=' => '≥', '+' => '+', '-' => '-', '*' => '*' }.fetch(tree[1])
          "(#{emit_ir_expr(tree[2])} #{op} #{emit_ir_expr(tree[3])})"
        end
      end

      def lean_type(type)
        { 'Integer' => 'Int', 'Bool' => 'Bool', 'NilableInteger' => 'Option Int' }.fetch(type) { raise ArgumentError, "unsupported K parameter type #{type}" }
      end

      def replay_difference(flow, target_term, types)
        return nil if target_term == emit_ir(flow.ir)
        override = IR::Expression.new(target_term)
        domains = flow.params.map { |name| types[name] == 'Bool' ? [false, true] : types[name] == 'NilableInteger' ? [nil, -1, 0, 1] : (-3..3).to_a }
        search = lambda do |index, env|
          if index == flow.params.length
            left = flow.evaluate(env)
            right = override.evaluate(env)
            return env.merge('source_result' => left, 'ir_result' => right) unless left == right
            return nil
          end
          domains[index].each do |value|
            found = search.call(index + 1, env.merge(flow.params[index] => value))
            return found if found
          end
          nil
        end
        search.call(0, {})
      rescue IR::ParseError, KeyError
        nil
      end

      def source_semantics_proof(source_tree, ir_tree, emitted_ruby)
        semantics_path = File.expand_path('../../../lean/RubyVow/KSemantics.lean', __dir__)
        semantics = File.binread(semantics_path).force_encoding(Encoding::UTF_8)
        raise ArgumentError, 'K semantics declaration file has invalid UTF-8' unless semantics.valid_encoding?
        source_expr = emit_k_ast(source_tree)
        ir_expr = emit_ir_ast(ir_tree)
        instance = <<~LEAN

          theorem rubyvow_k_source_ir (functions : StaticCall) (environment : Environment) :
              evalK functions environment (#{source_expr}) = evalIR functions environment (#{ir_expr}) ∧
              evalIR functions environment (#{ir_expr}) = evalRuby functions environment (eraseIR (#{ir_expr})) := by
            constructor
            · rw [eval_preserved]
              rfl
            · exact erased_preserved functions environment (#{ir_expr})
        LEAN
        semantics + instance
      end

      def emit_k_ast(node)
        case node[0]
        when :expr then emit_k_expr(node[1])
        when :let then "KExpr.bind #{node[1].to_s.dump} (#{emit_k_expr(node[2])}) (#{emit_k_ast(node[3])})"
        when :ite then "KExpr.branch (#{emit_k_expr(node[1])}) (#{emit_k_ast(node[2])}) (#{emit_k_ast(node[3])})"
        else raise ArgumentError, "unsupported K control node #{node[0]}"
        end
      end

      def emit_ir_ast(node)
        case node[0]
        when :expr then emit_ir_expr_ast(node[1])
        when :let then "IRExpr.bind #{node[1].to_s.dump} (#{emit_ir_expr_ast(node[2])}) (#{emit_ir_ast(node[3])})"
        when :ite then "IRExpr.branch (#{emit_ir_expr_ast(node[1])}) (#{emit_ir_ast(node[2])}) (#{emit_ir_ast(node[3])})"
        else raise ArgumentError, "unsupported IR control node #{node[0]}"
        end
      end

      def emit_k_expr(tree)
        case tree[0]
        when :int then "KExpr.integer #{tree[1]}"
        when :bool then "KExpr.boolean #{tree[1] ? 'true' : 'false'}"
        when :nil then 'KExpr.nil'
        when :var then "KExpr.variable #{tree[1].to_s.dump}"
        when :pair then "KExpr.pair (#{emit_k_expr(tree[1])}) (#{emit_k_expr(tree[2])})"
        when :record then "KExpr.pair (#{emit_k_expr(tree[3])}) (#{emit_k_expr(tree[4])})"
        when :inline then "KExpr.bind #{tree[1].to_s.dump} (#{emit_k_expr(tree[2])}) (#{emit_k_expr(tree[3])})"
        when :branch then "KExpr.branch (#{emit_k_expr(tree[1])}) (#{emit_k_expr(tree[2])}) (#{emit_k_expr(tree[3])})"
        when :first then "KExpr.first (#{emit_k_expr(tree[1])})"
        when :second then "KExpr.second (#{emit_k_expr(tree[1])})"
        when :field then "KExpr.#{tree[2].zero? ? 'first' : 'second'} (#{emit_k_expr(tree[3])})"
        when :call then "KExpr.call #{tree[1].to_s.dump} (#{emit_k_expr(tree[2])})"
        when :raise then "KExpr.raise #{tree[1].to_s.dump}"
        when :unary
          constructor = tree[1] == '!' ? 'not' : (tree[1] == '-' ? 'negate' : nil)
          raise ArgumentError, "unsupported unary K operator #{tree[1]}" unless constructor
          "KExpr.#{constructor} (#{emit_k_expr(tree[2])})"
        when :binary
          constructor = { '+' => 'add', '-' => 'subtract', '*' => 'multiply', '==' => 'equal', '!=' => 'notEqual',
                          '<' => 'less', '<=' => 'lessEqual', '>' => 'greater', '>=' => 'greaterEqual',
                          '&&' => 'andThen', '||' => 'orElse' }.fetch(tree[1])
          "KExpr.#{constructor} (#{emit_k_expr(tree[2])}) (#{emit_k_expr(tree[3])})"
        else raise ArgumentError, "unsupported source K expression #{tree[0]}"
        end
      end

      def emit_ir_expr_ast(tree)
        case tree[0]
        when :integer then "IRExpr.integer #{tree[1]}"
        when :boolean then "IRExpr.boolean #{tree[1] ? 'true' : 'false'}"
        when :nil then 'IRExpr.nil'
        when :variable, :var
          if tree[1] == 'true' || tree[1] == 'false'
            "IRExpr.boolean #{tree[1]}"
          else
            "IRExpr.variable #{tree[1].to_s.dump}"
          end
        when :pair then "IRExpr.pair (#{emit_ir_expr_ast(tree[1])}) (#{emit_ir_expr_ast(tree[2])})"
        when :record then "IRExpr.pair (#{emit_ir_expr_ast(tree[3])}) (#{emit_ir_expr_ast(tree[4])})"
        when :inline then "IRExpr.bind #{tree[1].to_s.dump} (#{emit_ir_expr_ast(tree[2])}) (#{emit_ir_expr_ast(tree[3])})"
        when :branch then "IRExpr.branch (#{emit_ir_expr_ast(tree[1])}) (#{emit_ir_expr_ast(tree[2])}) (#{emit_ir_expr_ast(tree[3])})"
        when :first then "IRExpr.first (#{emit_ir_expr_ast(tree[1])})"
        when :second then "IRExpr.second (#{emit_ir_expr_ast(tree[1])})"
        when :field then "IRExpr.#{tree[2].zero? ? 'first' : 'second'} (#{emit_ir_expr_ast(tree[3])})"
        when :call then "IRExpr.call #{tree[1].to_s.dump} (#{emit_ir_expr_ast(tree[2])})"
        when :raise then "IRExpr.raise #{tree[1].to_s.dump}"
        when :unary
          constructor = tree[1] == '!' ? 'not' : (tree[1] == '-' ? 'negate' : nil)
          raise ArgumentError, "unsupported IR unary operator #{tree[1]}" unless constructor
          "IRExpr.#{constructor} (#{emit_ir_expr_ast(tree[2])})"
        when :binary, :andThen, :orElse
          if tree[0] == :andThen || tree[0] == :orElse
            constructor = tree[0].to_s
            return "IRExpr.#{constructor} (#{emit_ir_expr_ast(tree[1])}) (#{emit_ir_expr_ast(tree[2])})"
          end
          constructor = { '+' => 'add', '-' => 'subtract', '*' => 'multiply', '==' => 'equal', '!=' => 'notEqual',
                          '<' => 'less', '<=' => 'lessEqual', '>' => 'greater', '>=' => 'greaterEqual',
                          '&&' => 'andThen', '||' => 'orElse' }.fetch(tree[1])
          "IRExpr.#{constructor} (#{emit_ir_expr_ast(tree[2])}) (#{emit_ir_expr_ast(tree[3])})"
        else raise ArgumentError, "unsupported translated IR expression #{tree[0]}"
        end
      end
    end
  end
end
