# frozen_string_literal: true

require 'prism'

module RubyVow
  module Analysis
    module YieldCounts
      module_function
      MAX_PATHS = 512

      def analyze(source, target:, bound:, contract: nil)
        kind = bound.to_s
        return result('UNKNOWN', [], [], ['YIELD_BOUND']) unless %w[once at_most_once many].include?(kind)
        parsed = Prism.parse(source.to_s)
        return result('UNKNOWN', [], [], ['RUBY_PARSE']) unless parsed.success?
        methods = method_nodes(parsed.value, target.to_s)
        return result('UNKNOWN', [], [], [methods.empty? ? 'YIELD_TARGET_MISSING' : 'YIELD_TARGET_AMBIGUOUS']) unless methods.one?
        return result('UNKNOWN', [], [], ['YIELD_NO_BODY']) unless methods.first.body
        Thread.current.thread_variable_set(:rubyvow_yield_counts_unknown, false)
        mark_unknown if methods.first.parameters && has_yield?(methods.first.parameters)
        paths = execute(methods.first.body, [{ count: 0, guards: contract_guards(contract), outcome: nil }])
        return result('UNKNOWN', [], [], ['YIELD_PATH_LIMIT']) if paths.length > MAX_PATHS
        normal = paths.select { |path| path[:outcome].nil? || path[:outcome] == 'return' }
        counts = normal.map { |path| path[:count] }.uniq.sort
        exits = paths.reject { |path| path[:outcome].nil? }.map { |p| { 'kind' => p[:outcome], 'yield_count' => p[:count] } }.uniq
        status = if unknown? || counts.empty?
                   'UNKNOWN'
                 elsif counts.any? { |count| !allowed?(count, kind) }
                   'REFUTED'
                 else
                   'TESTED'
                 end
        result(status, counts, exits, unknown? ? ['YIELD_UNSUPPORTED_CONTROL_OR_PRECONDITION'] : [],
               'target' => target.to_s, 'bound' => kind,
               'normal_count_range' => counts.empty? ? nil : [counts.first, counts.last])
      rescue StandardError
        result('UNKNOWN', [], [], ['YIELD_ANALYSIS_ERROR'])
      end

      def result(status, counts, exits, reasons, extra = {})
        { 'status' => status, 'complete' => false, 'normal_counts' => counts, 'exit_traces' => exits, 'reasons' => reasons }.merge(extra)
      end
      private_class_method :result

      def allowed?(count, bound)
        { 'once' => count == 1, 'at_most_once' => count <= 1, 'many' => count >= 0 }.fetch(bound)
      end
      private_class_method :allowed?

      def contract_guards(contract)
        guards = {}
        return guards unless contract.is_a?(Hash)
        params = contract[:params] || contract['params']
        if params.is_a?(String)
          params.scan(/\b([a-z_]\w*)\s*:\s*([A-Za-z_:][\w:]*)/).each do |name, type|
            guards["local:#{name}"] = true if %w[Integer String].include?(type)
          end
        elsif params.is_a?(Array)
          params.each do |row|
            next unless row.is_a?(Hash)
            name = (row[:name] || row['name']).to_s
            type = (row[:type] || row['type']).to_s
            guards["local:#{name}"] = true if %w[Integer String].include?(type)
          end
        end
        clauses = contract[:clauses] || contract['clauses']
        Array(clauses).select { |clause| (clause[:kind] || clause['kind']).to_s == 'requires' }.each do |clause|
          param_names = if params.is_a?(String)
                          params.scan(/\b([a-z_]\w*)\s*:/).flatten
                        elsif params.is_a?(Array)
                          params.filter_map { |row| row.is_a?(Hash) ? (row[:name] || row['name']).to_s : nil }
                        else
                          []
                        end
          parsed = Prism.parse((clause[:text] || clause['text']).to_s, scopes: [param_names.map(&:to_sym)])
          fact = parsed.success? ? fact_for(parsed.value.statements&.body&.first) : nil
          if fact
            key, value = fact
            if key.nil? && value == false
              mark_unknown
              next
            elsif key.nil?
              next
            end
            mark_unknown if guards.key?(key) && guards[key] != value
            guards[key] = value
          else
            mark_unknown
          end
        end
        guards
      end
      private_class_method :contract_guards

      def mark_unknown
        Thread.current.thread_variable_set(:rubyvow_yield_counts_unknown, true)
      end
      private_class_method :mark_unknown

      def unknown?
        Thread.current.thread_variable_get(:rubyvow_yield_counts_unknown) == true
      end
      private_class_method :unknown?

      def limit_paths(paths)
        return paths if paths.length <= MAX_PATHS
        mark_unknown
        paths.first(MAX_PATHS)
      end
      private_class_method :limit_paths

      def bounded_flat_map(paths)
        expanded = []
        paths.each do |path|
          yield(path).each do |item|
            expanded << item
            if expanded.length > MAX_PATHS
              mark_unknown
              return expanded.first(MAX_PATHS)
            end
          end
        end
        expanded
      end
      private_class_method :bounded_flat_map

      def fact_for(node)
        return nil unless node
        return [nil, true] if node.is_a?(Prism::TrueNode)
        return [nil, false] if node.is_a?(Prism::FalseNode) || node.is_a?(Prism::NilNode)
        return ["local:#{node.name}", true] if node.is_a?(Prism::LocalVariableReadNode)
        if node.is_a?(Prism::CallNode) && node.name == :! && node.receiver
          fact = fact_for(node.receiver)
          return fact && [fact[0], !fact[1]]
        end
        if node.is_a?(Prism::AndNode)
          return nil
        end
        nil
      end
      private_class_method :fact_for

      def method_nodes(root, target)
        match = target.match(/\A(?:(.*?)([.#]))?([^.#]+)\z/)
        return [] unless match
        owner, separator, name = match.captures
        rows = []
        walk = lambda do |node, namespace|
          return unless node.is_a?(Prism::Node)
          if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
            part = const_name(node.constant_path)
            walk.call(node.body, [namespace, part].reject(&:empty?).join('::')) if node.body
            return
          end
          if node.is_a?(Prism::DefNode) && node.name.to_s == name && (owner.nil? || namespace == owner)
            singleton = node.receiver.is_a?(Prism::SelfNode)
            rows << node if separator.nil? || (separator == '.' ? singleton : !singleton)
          end
          node.child_nodes.compact.each { |child| walk.call(child, namespace) }
        end
        walk.call(root, '')
        rows
      end
      private_class_method :method_nodes

      def const_name(node)
        return '' unless node
        return node.name.to_s if node.is_a?(Prism::ConstantReadNode)
        return [const_name(node.parent), node.name.to_s].reject(&:empty?).join('::') if node.is_a?(Prism::ConstantPathNode)
        ''
      end
      private_class_method :const_name

      def execute(node, paths)
        return paths if paths.empty? || !node
        case node
        when Prism::StatementsNode then node.body.reduce(paths) { |active, child| execute(child, active) }
        when Prism::ParenthesesNode then execute(node.body, paths)
        when Prism::ElseNode then execute(node.statements, paths)
        when Prism::ArgumentsNode then node.arguments.reduce(paths) { |active, child| execute(child, active) }
        when Prism::YieldNode
          prepared = node.arguments ? execute(node.arguments, paths) : paths
          limit_paths(prepared.flat_map do |path|
            next [path] if path[:outcome]
            incremented = path.merge(count: path[:count] + 1)
            if path[:block_present] == true
              [incremented, incremented.merge(outcome: 'block_exception'), incremented.merge(outcome: 'nonlocal_exit')]
            elsif path[:block_present] == false
              [path.merge(outcome: 'yield_missing_block')]
            else
              [incremented.merge(block_present: true), path.merge(block_present: false, outcome: 'yield_missing_block'),
               incremented.merge(block_present: true, outcome: 'block_exception'),
               incremented.merge(block_present: true, outcome: 'nonlocal_exit')]
            end
          end)
        when Prism::IfNode
          branch(paths, node.predicate, node.statements, node.subsequent, false)
        when Prism::UnlessNode
          branch(paths, node.predicate, node.statements, node.else_clause, true)
        when Prism::AndNode, Prism::OrNode then short_circuit(node, paths)
        when Prism::ReturnNode
          prepared = node.arguments ? execute(node.arguments, paths) : paths
          prepared.map { |p| p[:outcome] ? p : p.merge(outcome: 'return') }
        when Prism::LocalVariableWriteNode
          prepared = node.value ? execute(node.value, paths) : paths
          prepared.map do |path|
            next path if path[:outcome]
            guards = path[:guards].dup
            assigned = assigned_truth(node.value, guards)
            if assigned.nil?
              mark_unknown
              guards.delete("local:#{node.name}")
            else
              guards["local:#{node.name}"] = assigned
            end
            path.merge(guards: guards)
          end
        when Prism::BeginNode
          if node.rescue_clause
            mark_unknown
            paths
          else
            bounded_flat_map(paths) do |path|
              next [path] if path[:outcome]
              entered = execute(node.statements, [path])
              next entered unless node.ensure_clause
              ensure_body = node.ensure_clause.statements
              bounded_flat_map(entered) do |entry|
                saved = entry[:outcome]
                clean = execute(ensure_body, [entry.merge(outcome: nil)])
                clean.map { |item| item[:outcome].nil? ? item.merge(outcome: saved) : item }
              end
            end
          end
        when Prism::WhileNode, Prism::UntilNode, Prism::ForNode
          mark_unknown
          paths
        else
          if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :raise
            mark_unknown if node.arguments && has_yield?(node.arguments)
            paths.map { |p| p[:outcome] ? p : p.merge(outcome: 'explicit_raise') }
          elsif node.is_a?(Prism::CallNode) && node.name == :yield && node.receiver.nil?
            execute(Prism.parse('yield').value.statements.body.first, paths)
          elsif node.is_a?(Prism::CallNode) && node.name == :yield
            mark_unknown
            paths
          else
          mark_unknown if has_control?(node)
          paths
          end
        end
      end
      private_class_method :execute

      def branch(paths, predicate, yes_node, no_node, invert)
        key, literal, negated = guard(predicate)
        mark_unknown if key.nil? && literal.nil?
        expanded = paths.flat_map do |path|
          next [path] if path[:outcome]
          (literal.nil? ? [true, false] : [literal]).filter_map do |truth|
            previous = key && path[:guards][key]
            next if !previous.nil? && previous != truth
            guards = path[:guards].dup
            guards[key] = truth if key
            actual = negated ? !truth : truth
            execute((actual != invert) ? yes_node : no_node, [path.merge(guards: guards)])
          end.flatten
        end
        if expanded.length > MAX_PATHS
          mark_unknown
          expanded = expanded.first(MAX_PATHS + 1)
        end
        limit_paths(expanded)
      end
      private_class_method :branch

      def guard(node)
        return [nil, true, false] if node.is_a?(Prism::TrueNode)
        return [nil, false, false] if node.is_a?(Prism::FalseNode) || node.is_a?(Prism::NilNode)
        if node.is_a?(Prism::ParenthesesNode) && node.body.is_a?(Prism::StatementsNode) && node.body.body.one?
          return guard(node.body.body.first)
        end
        return ["local:#{node.name}", nil, false] if node.is_a?(Prism::LocalVariableReadNode)
        if node.is_a?(Prism::CallNode) && node.name == :! && node.receiver
          key, value, negated = guard(node.receiver)
          return [key, value, !negated]
        end
        [nil, nil, false]
      end
      private_class_method :guard

      def short_circuit(node, paths)
        and_node = node.is_a?(Prism::AndNode)
        key, literal, = guard(node.left)
        mark_unknown if key.nil? && literal.nil?
        expanded = paths.flat_map do |path|
          next [path] if path[:outcome]
          key, literal, negated = guard(node.left)
          (literal.nil? ? [true, false] : [literal]).flat_map do |truth|
            previous = key && path[:guards][key]
            next [] if !previous.nil? && previous != truth
            guards = path[:guards].dup
            guards[key] = truth if key
            actual = negated ? !truth : truth
            (and_node ? actual : !actual) ? execute(node.right, [path.merge(guards: guards)]) : [path.merge(guards: guards)]
          end
        end
        if expanded.length > MAX_PATHS
          mark_unknown
          expanded = expanded.first(MAX_PATHS + 1)
        end
        limit_paths(expanded)
      end
      private_class_method :short_circuit

      def has_control?(node)
        return true if node.is_a?(Prism::YieldNode) || node.is_a?(Prism::ReturnNode) || node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode) || node.is_a?(Prism::BeginNode) || node.is_a?(Prism::WhileNode) || node.is_a?(Prism::UntilNode) || node.is_a?(Prism::ForNode) || (node.is_a?(Prism::CallNode) && node.name == :raise)
        node.child_nodes.compact.any? { |child| has_control?(child) }
      end
      private_class_method :has_control?

      def has_yield?(node)
        return false unless node
        return true if node.is_a?(Prism::YieldNode)
        node.child_nodes.compact.any? { |child| has_yield?(child) }
      end
      private_class_method :has_yield?

      def assigned_truth(node, guards)
        return true if node.is_a?(Prism::TrueNode) || node.is_a?(Prism::IntegerNode) || node.is_a?(Prism::StringNode) || node.is_a?(Prism::SymbolNode)
        return false if node.is_a?(Prism::FalseNode) || node.is_a?(Prism::NilNode)
        if node.is_a?(Prism::LocalVariableReadNode)
          return guards["local:#{node.name}"]
        end
        if node.is_a?(Prism::CallNode) && node.name == :! && node.receiver
          value = assigned_truth(node.receiver, guards)
          return value.nil? ? nil : !value
        end
        nil
      end
      private_class_method :assigned_truth
    end
  end
end
