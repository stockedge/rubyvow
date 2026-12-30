# frozen_string_literal: true

module RubyVow
  module Verification
    # K correspondence checker for the primitive expression/control-flow slice.
    # Both the Prism source AST and RubyFlow IR are independently encoded to
    # Lean terms; the result is conditional on those encoders matching K.
    class KCorrespondence
      def check(source, target:, parameter_types: {}, ir_override: nil)
        flow = IR::RubyFlow.from_source(source, target)
        parsed = Prism.parse(source)
        method = find_method(parsed.value, target.to_s.split(/[.#]/).last)
        source_tree = compile_sequence(method.body, nil)
        source_term = emit_source(source_tree)
        target_term = ir_override || emit_ir(flow.ir)
        types = flow.params.to_h { |name| [name, parameter_types.fetch(name, 'Integer')] }
        vars = flow.params.map { |name| "(#{name} : #{lean_type(types[name])})" }.join(' ')
        lean_source = if ir_override
                        "import Std\nset_option autoImplicit false\ntheorem rubyvow_k_source_ir #{vars} : #{source_term} = #{target_term} := by rfl"
                      else
                        source_semantics_proof(source_tree, flow.ir)
                      end
        lean = Lean.new.check(lean_source)
        if lean[:valid]
          obligation = { id: "#{target}:k_correspondence", claim: 'K source expression and translated IR have equal denotations',
                         status: 'CONDITIONAL', scope: 'K primitive translated IR', backend: 'lean', assurance: 'kernel_checked_generated_model',
                         assumptions: ['Prism-to-K and K-to-Lean encoders preserve source semantics'],
                         evidence: { lean_source: lean_source, lean_output: lean[:output], lean_valid: true, used_axioms: lean[:used_axioms] || [], source_term: source_term, ir_term: target_term },
                         counterexample: nil, reason_codes: ['K_TRANSLATION_TCB'] }
          return { status: 'CONDITIONAL', obligations: [obligation], errors: [] }
        end
        counterexample = replay_difference(flow, target_term, types)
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

      def source_expr(node)
        case node
        when Prism::IntegerNode then [:int, node.value]
        when Prism::TrueNode then [:bool, true]
        when Prism::FalseNode then [:bool, false]
        when Prism::NilNode then [:nil]
        when Prism::LocalVariableReadNode then [:var, node.name.to_s]
        when Prism::AndNode then [:binary, '&&', source_expr(node.left), source_expr(node.right)]
        when Prism::OrNode then [:binary, '||', source_expr(node.left), source_expr(node.right)]
        when Prism::CallNode
          name = node.name.to_s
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

      def emit_source(tree)
        case tree[0]
        when :expr then emit_source(tree[1])
        when :let then "(let #{tree[1]} := #{emit_source(tree[2])}; #{emit_source(tree[3])})"
        when :ite then "(if #{emit_source(tree[1])} then #{emit_source(tree[2])} else #{emit_source(tree[3])})"
        when :int then tree[1].to_s
        when :bool then tree[1] ? 'true' : 'false'
        when :nil then '(none : Option Int)'
        when :var then tree[1]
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

      def source_semantics_proof(source_tree, ir_tree)
        semantics_path = File.expand_path('../../../lean/RubyVow/KSemantics.lean', __dir__)
        semantics = File.binread(semantics_path).force_encoding(Encoding::UTF_8)
        raise ArgumentError, 'K semantics declaration file has invalid UTF-8' unless semantics.valid_encoding?
        source_expr = emit_k_ast(source_tree)
        ir_expr = emit_ir_ast(ir_tree)
        instance = <<~LEAN

          theorem rubyvow_k_source_ir (functions : StaticCall) (environment : Environment) :
              evalK functions environment (#{source_expr}) = evalIR functions environment (#{ir_expr}) := by
            rw [eval_preserved]
            rfl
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
        when :expr then emit_ir_expr_ast(node[1].tree)
        when :let then "IRExpr.bind #{node[1].to_s.dump} (#{emit_ir_expr_ast(node[2].tree)}) (#{emit_ir_ast(node[3])})"
        when :ite then "IRExpr.branch (#{emit_ir_expr_ast(node[1].tree)}) (#{emit_ir_ast(node[2])}) (#{emit_ir_ast(node[3])})"
        else raise ArgumentError, "unsupported IR control node #{node[0]}"
        end
      end

      def emit_k_expr(tree)
        case tree[0]
        when :int then "KExpr.integer #{tree[1]}"
        when :bool then "KExpr.boolean #{tree[1] ? 'true' : 'false'}"
        when :nil then 'KExpr.nil'
        when :var then "KExpr.variable #{tree[1].to_s.dump}"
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
        when :nil then 'IRExpr.nil'
        when :var
          if tree[1] == 'true' || tree[1] == 'false'
            "IRExpr.boolean #{tree[1]}"
          else
            "IRExpr.variable #{tree[1].to_s.dump}"
          end
        when :unary
          constructor = tree[1] == '!' ? 'not' : (tree[1] == '-' ? 'negate' : nil)
          raise ArgumentError, "unsupported IR unary operator #{tree[1]}" unless constructor
          "IRExpr.#{constructor} (#{emit_ir_expr_ast(tree[2])})"
        when :binary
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
