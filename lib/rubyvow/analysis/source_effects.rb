# frozen_string_literal: true

require "digest"
require "json"
require "time"
require "prism"
require "rubygems/version"
require "set"

module RubyVow
  module Analysis
    # Conservative effect/call-chain analysis over a statically resolved Prism
    # subset. Only exact internal method targets and caller-supplied external
    # contracts are resolved. Dynamic dispatch remains UNKNOWN.
    module SourceEffects
      EFFECT_KEYS = %w[needs reads writes fails].freeze
      BOOLEAN_EFFECT_KEYS = %w[nondeterministic].freeze
      DYNAMIC_DISPATCH = %i[send public_send __send__ method_missing eval instance_eval class_eval define_method define_singleton_method].freeze
      module_function

      def analyze(source, target:, declared_effects:, external_effects: {}, typed_method: nil, analyzed_definition_line: nil,
                  rubyvow_unchecked: false, rubyvow_unchecked_source: nil)
        unless source.is_a?(String)
          return unknown("SOURCE_TYPE", "source must be a String")
        end
        parsed = Prism.parse(source)
        unless parsed.success?
          return unknown("RUBY_PARSE", "source does not parse with Prism", Digest::SHA256.hexdigest(source))
        end
        methods = collect_methods(parsed.value, source)
        unchecked_targets = if rubyvow_unchecked_source.is_a?(String)
                              original = Prism.parse(rubyvow_unchecked_source)
                              original.success? ? collect_methods(original.value, rubyvow_unchecked_source).values
                                .select { |method| method[:calls].any? { |call| call[:unchecked_block] } }
                                .map { |method| method[:target] }.to_set : []
                            else
                              Set.new
                            end
        builtin_shadowed = builtin_effect_shadowed?(parsed.value)
        builtin_exception_shadowed = builtin_exception_shadowed?(parsed.value)
        uncertain_superclass = explicit_superclass_present?(parsed.value)
        root = methods[target.to_s]
        return unknown("TARGET_UNRESOLVED", "cannot resolve target #{target}", Digest::SHA256.hexdigest(source)) unless root
        typed_ops = typed_integer_operators(root, typed_method, methods, source, parsed.value, analyzed_definition_line)
        declared = normalize_effects(declared_effects)
        return unknown("DECLARED_EFFECTS_INVALID", "declared effects must contain arrays", Digest::SHA256.hexdigest(source)) unless declared
        external = external_effects.to_h { |key, value| [key.to_s, normalize_effects(value)] }
        contract_index = index_contracts(external_effects)
        assumptions = {}
        contract_errors = []

        actual = empty_effects
        resolved_calls = []
        unresolved_calls = []
        chains = {}
        visited = Set.new
        walk = lambda do |method, chain, inherited_catches = Set.new, suppress_failures = false|
          inherited_catches = inherited_catches.to_set
          context_key = [method[:target], inherited_catches.to_a.sort, suppress_failures]
          return if visited.include?(context_key)
          visited << context_key
          if unchecked_targets.include?(method[:target]) || (rubyvow_unchecked && method.equal?(root))
            actual["unknown"] = true
            unresolved_calls << { "call" => "unchecked", "chain" => chain + ["unchecked"],
                                  "reason" => "unchecked block result and effects are unknown" }
          end
          method[:calls].each do |call|
            label = call[:label]
            next if method.equal?(root) && typed_ops && typed_integer_call?(call, typed_ops)
            if call[:unsupported]
              unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => call[:reason] }
              next
            end
            if DYNAMIC_DISPATCH.include?(call[:name])
              unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "dynamic dispatch" }
              next
            end
            catches = if call[:callback_timing_unknown]
                        Array(call[:caught_exceptions]).to_set
                      else
                        inherited_catches | Array(call[:caught_exceptions]).to_set
                      end
            call_suppresses_failures = if call[:callback_timing_unknown]
                                         call[:suppress_failures]
                                       else
                                         suppress_failures || call[:suppress_failures]
                                       end
            internal = resolve_internal(call, method, methods)
            if internal
              resolved_calls << { "call" => label, "target" => internal[:target], "visibility" => internal[:visibility], "chain" => chain + [internal[:target]] }
              walk.call(internal, chain + [internal[:target]], catches, call_suppresses_failures)
            else
              builtin_effect = builtin_nondeterministic_effect(call)
              if builtin_effect
                receiver_text = call[:receiver]&.slice.to_s
                lexical_builtin = %w[Time Kernel Random].include?(receiver_text.sub(/\A::/, ""))
                inherits_unknown_builtin = uncertain_superclass &&
                  ((call[:name] == :rand && receiver_text.empty?) ||
                   (lexical_builtin && !receiver_text.start_with?("::")))
                if builtin_shadowed || inherits_unknown_builtin
                  unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "nondeterministic builtin may be overridden or shadowed" }
                  next
                end
                merge_effects!(actual, builtin_effect)
                builtin_effect["reads"].each { |value| chains["reads:#{value}"] ||= chain + [label] }
                chains["nondeterministic:true"] ||= chain + [label]
                resolved_calls << { "call" => label, "target" => label, "kind" => "intrinsic_effect", "chain" => chain + [label] }
                args = call[:node].arguments&.arguments || []
                unless args.empty?
                  unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "nondeterministic builtin arguments may fail or dispatch dynamically" }
                end
                next
              end
              raw_contract = external_effects[label] || external_effects[label.to_sym]
              unless raw_contract
                unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "unregistered external or unresolved dispatch" }
                next
              end
              if contract_record?(raw_contract)
                contract_id = raw_contract["id"] || raw_contract[:id]
                contract_target = raw_contract["target"] || raw_contract[:target]
                unless contract_target == label
                  reason = "external contract target mismatch: call #{label} does not match #{contract_target.inspect}"
                  contract_errors << { "contract_id" => contract_id, "chain" => chain + [label], "reason" => reason }
                  unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => reason }
                  next
                end
                closure = contract_closure(contract_id, contract_index, raw_contract)
                if closure[:error]
                  contract_errors << { "contract_id" => contract_id, "chain" => chain + [label], "reason" => closure[:error] }
                  unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => closure[:error] }
                  next
                end
                closure[:contracts].each { |entry| assumptions[entry["id"]] ||= entry }
                contract = normalize_effects(raw_contract["effects"] || raw_contract[:effects])
                unless contract
                  contract_errors << { "contract_id" => contract_id, "chain" => chain + [label], "reason" => "invalid external effect contract" }
                  unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "invalid external effect contract" }
                  next
                end
              else
                contract = external[label]
              end
              if contract.nil?
                unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "invalid external effect contract" }
                next
              end
              effective_contract = contract.dup
              effective_contract["fails"] = if call_suppresses_failures
                                               []
                                             else
                                               contract.fetch("fails").reject do |failure|
                                                 catches.any? { |caught| definitely_catches?(caught, failure, builtins_available: !builtin_exception_shadowed) }
                                               end
                                             end
              merge_effects!(actual, effective_contract)
              effective_contract.each do |key, values|
                if key == "nondeterministic" && values == true
                  chains["nondeterministic:true"] ||= chain + [label]
                  next
                end
                next unless EFFECT_KEYS.include?(key) && values.is_a?(Array)
                values.each { |value| chains["#{key}:#{value}"] ||= chain + [label] }
              end
              call_result = { "call" => label, "target" => label, "kind" => "external_contract", "chain" => chain + [label] }
              call_result["contract_id"] = raw_contract["id"] || raw_contract[:id] if contract_record?(raw_contract)
              resolved_calls << call_result
            end
          end
        end
        walk.call(root, [root[:target]], Set.new, false)
        actual["unknown"] = true unless unresolved_calls.empty?

        extra = EFFECT_KEYS.flat_map { |key| (actual.fetch(key) - declared.fetch(key)).map { |item| "#{key}:#{item}" } }
        extra << "nondeterministic:true" if actual["nondeterministic"] && !declared["nondeterministic"]
        unknown = unresolved_calls.any? || actual["unknown"]
        status = if extra.any?
                   "REFUTED"
          elsif unknown
                   "UNKNOWN"
                 elsif !assumptions.empty?
                   "CONDITIONAL"
                 else
                   "TESTED"
                 end
        { "schema" => 3, "kind" => "rubyvow_source_effects", "status" => status,
          "complete" => false, "scope" => "statically resolved method call graph plus supplied external contracts",
          "target" => root[:target], "source_digest" => Digest::SHA256.hexdigest(source),
          "declared_effects" => declared, "observed_effects" => actual,
          "excess_effects" => extra, "resolved_calls" => resolved_calls,
          "unresolved_calls" => unresolved_calls, "effect_chains" => chains,
          "assumption_closure" => assumptions.values.sort_by { |item| item["id"] },
          "assumptions" => assumptions.values.sort_by { |item| item["id"] }.map { |item| item["id"] },
          "conditional_basis" => assumptions.empty? ? nil : "versioned external package pins and caller-supplied approval-history assertions",
          "contract_errors" => contract_errors,
          "analysis_assumptions" => (typed_ops ? ["typed Integer parameters use standard Integer arithmetic/comparison dispatch; source contains no detected Integer operator redefinition"] : []) +
            (resolved_calls.any? { |call| call["kind"] == "intrinsic_effect" } ? ["Time.now and rand use standard Time/Kernel/Random dispatch; source contains no detected override or method-table mutation"] : []),
          "trust_boundary" => ["Prism AST and this call resolver", "supplied external effect contracts"],
          "reason_codes" => (extra.any? ? ["EFFECT_EXCESS"] : []) + (unresolved_calls.empty? ? [] : ["UNRESOLVED_DISPATCH"]) }
      rescue StandardError => error
        unknown("SOURCE_ANALYSIS_ERROR", "#{error.class}: #{error.message}", Digest::SHA256.hexdigest(source.to_s))
      end

      def collect_methods(root, source)
        methods = {}
        scope_uncertainties = Hash.new { |hash, key| hash[key] = [] }
        walk_scope = lambda do |node, owner, visibility|
          case node
          when Prism::ProgramNode
            walk_scope.call(node.statements, owner, visibility)
          when Prism::ClassNode
            name = constant_name(node.constant_path, owner)
            walk_scope.call(node.body, name, :public)
          when Prism::ModuleNode
            name = constant_name(node.constant_path, owner)
            walk_scope.call(node.body, name, :public)
          when Prism::StatementsNode
            current_visibility = visibility
            node.body.each do |child|
              if child.is_a?(Prism::CallNode) && child.receiver.nil? && %i[private protected public].include?(child.name)
                current_visibility = child.name
              elsif child.is_a?(Prism::CallNode) && %i[define_method define_singleton_method alias_method undef_method remove_method attr_reader attr_writer attr_accessor prepend include extend].include?(child.name)
                label = child.name.to_s
                scope_uncertainties[owner] << unsupported_call(label, "dynamic class-level method change")
              elsif child.is_a?(Prism::AliasMethodNode) || child.is_a?(Prism::UndefNode)
                scope_uncertainties[owner] << unsupported_call(child.slice.to_s, "method table mutation is unresolved")
              elsif [Prism::ConstantWriteNode, Prism::ConstantPathWriteNode].any? { |type| child.is_a?(type) }
                scope_uncertainties[owner] << unsupported_call(child.slice.to_s, "class-level constant mutation is unresolved")
              elsif child.is_a?(Prism::DefNode)
                singleton = !child.receiver.nil?
                separator = singleton ? "." : "#"
                target = "#{owner}#{separator}#{child.name}"
                method = { target: target, owner: owner, name: child.name,
                                    singleton: singleton, visibility: current_visibility,
                                    node: child,
                                    calls: collect_calls(child.body, source) }
                # Default argument expressions run at call time and can have
                # effects before the method body starts.
                collect_calls(child.parameters, source, method[:calls]) if child.respond_to?(:parameters)
                # Reopening/redefining a method changes which body Ruby executes.
                # A source-only resolver cannot prove which definition is effective.
                method[:calls] << unsupported_call("repeated definition #{target}", "ambiguous method definition") if methods.key?(target)
                methods[target] = method
              elsif child.is_a?(Prism::ClassNode) || child.is_a?(Prism::ModuleNode)
                walk_scope.call(child, owner, :public)
              end
            end
          end
        end
        walk_scope.call(root, "", :public)
        methods.each_value do |method|
          method[:calls].concat(scope_uncertainties[method[:owner]])
        end
        methods
      end
      private_class_method :collect_methods

      def collect_calls(node, source, calls = [], caught_exceptions = [], suppress_failures = false,
                        callback_timing_unknown = false)
        return calls unless node
        if node.is_a?(Prism::DefNode) || node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
          return calls
        end
        if node.is_a?(Prism::CallNode)
          receiver = node.receiver
          receiver_text = receiver&.slice
          label = receiver_text ? "#{receiver_text}.#{node.name}" : node.name.to_s
          calls << { name: node.name, receiver: receiver, label: label, node: node,
                     caught_exceptions: caught_exceptions,
                     suppress_failures: suppress_failures,
                     callback_timing_unknown: callback_timing_unknown,
                     unchecked_block: node.name == :unchecked && receiver.nil? && !node.block.nil? }
          if node.block && callback_contains_calls?(node.block)
            calls << unsupported_call("callback block for #{label}", "callback execution timing is unresolved for an opaque callee")
          end
        end
        if node.is_a?(Prism::BeginNode)
          rescue_nodes = []
          clause = node.rescue_clause
          while clause
            rescue_nodes << clause
            clause = clause.subsequent
          end
          # Every rescue arm handles failures from the protected body. Handler
          # and ensure calls execute outside that protection and retain only
          # catches inherited from an enclosing begin/rescue.
          handled = rescue_nodes.flat_map { |rescue_node| rescue_exception_names(rescue_node) }
          ensure_mode = ensure_exit_mode(node.ensure_clause&.statements)
          ensure_override = ensure_mode == :return
          if ensure_mode == :unsupported
            calls << unsupported_call("ensure control flow", "non-terminal or conditional ensure return is outside the effect model")
          end
          body_suppresses = suppress_failures || ensure_override
          collect_calls(node.statements, source, calls, caught_exceptions + handled, body_suppresses,
            callback_timing_unknown) if node.statements
          rescue_nodes.each do |rescue_node|
            collect_calls(rescue_node.statements, source, calls, caught_exceptions, body_suppresses,
              callback_timing_unknown) if rescue_node.statements
            rescue_node.exceptions.each do |exception|
              collect_calls(exception, source, calls, caught_exceptions, suppress_failures, callback_timing_unknown)
            end
          end
          collect_calls(node.else_clause&.statements, source, calls, caught_exceptions, body_suppresses,
            callback_timing_unknown) if node.else_clause
          collect_calls(node.ensure_clause&.statements, source, calls, caught_exceptions, suppress_failures,
            callback_timing_unknown) if node.ensure_clause
          return calls
        end
        if node.is_a?(Prism::RescueModifierNode)
          collect_calls(node.expression, source, calls, caught_exceptions + ["StandardError"], suppress_failures,
            callback_timing_unknown)
          collect_calls(node.rescue_expression, source, calls, caught_exceptions, suppress_failures,
            callback_timing_unknown)
          return calls
        end
        case node
        when Prism::SuperNode
          calls << unsupported_call("super", "super dispatch is unresolved")
        when Prism::ForwardingSuperNode
          calls << unsupported_call("super", "super dispatch is unresolved")
        when Prism::YieldNode
          calls << unsupported_call("yield", "yield target is unresolved")
        when Prism::XStringNode
          calls << unsupported_call("backtick", "command execution is unresolved")
        when Prism::InterpolatedXStringNode
          calls << unsupported_call("backtick", "command execution is unresolved")
        when Prism::AliasMethodNode, Prism::UndefNode
          calls << unsupported_call(node.slice.to_s, "method table mutation is unresolved")
        when Prism::ConstantWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode,
             Prism::ConstantOrWriteNode, Prism::ConstantPathWriteNode, Prism::ConstantPathAndWriteNode,
             Prism::ConstantPathOperatorWriteNode, Prism::ConstantPathOrWriteNode
          calls << unsupported_call(node.slice.to_s, "constant mutation is unresolved")
        when Prism::CallOperatorWriteNode, Prism::IndexAndWriteNode, Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode
          calls << unsupported_call(node.slice.to_s, "attribute or index mutation is unresolved")
        when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode,
             Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableOperatorWriteNode,
             Prism::InstanceVariableOrWriteNode, Prism::ClassVariableReadNode,
             Prism::ClassVariableWriteNode, Prism::ClassVariableAndWriteNode,
             Prism::ClassVariableOperatorWriteNode, Prism::ClassVariableOrWriteNode,
             Prism::GlobalVariableReadNode, Prism::GlobalVariableWriteNode,
             Prism::GlobalVariableAndWriteNode, Prism::GlobalVariableOperatorWriteNode,
             Prism::GlobalVariableOrWriteNode
          calls << unsupported_call(node.slice.to_s, "state access is unresolved")
        end
        node.child_nodes.compact.each do |child|
          if node.is_a?(Prism::CallNode) && node.block.equal?(child)
            # A callback may run after the caller's lexical rescue/ensure has
            # exited. Keep its failures and effects, but do not apply those
            # lexical exit handlers to the callback body.
            collect_calls(child, source, calls, [], false, true)
          else
            collect_calls(child, source, calls, caught_exceptions, suppress_failures, callback_timing_unknown)
          end
        end
        calls
      end
      private_class_method :collect_calls

      def callback_contains_calls?(node)
        return false unless node
        return true if node.is_a?(Prism::CallNode) || node.is_a?(Prism::YieldNode)
        node.child_nodes.compact.any? { |child| callback_contains_calls?(child) }
      end
      private_class_method :callback_contains_calls?

      def ensure_exit_mode(node)
        return nil unless node
        statements = node.is_a?(Prism::StatementsNode) ? node.body : []
        return nil unless statements.any? { |statement| contains_return?(statement) }
        return :return if statements.last.is_a?(Prism::ReturnNode)
        :unsupported
      end
      private_class_method :ensure_exit_mode

      def contains_return?(node)
        return true if node.is_a?(Prism::ReturnNode)
        return false if node.is_a?(Prism::DefNode) || node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
        node.child_nodes.compact.any? { |child| contains_return?(child) }
      end
      private_class_method :contains_return?

      def rescue_exception_names(rescue_node)
        names = rescue_node.exceptions.map { |exception| exception.slice.to_s }
        names.empty? ? ["StandardError"] : names
      end
      private_class_method :rescue_exception_names

      BUILTIN_EXCEPTION_PARENTS = {
        "NoMemoryError" => "Exception", "ScriptError" => "Exception", "SignalException" => "Exception",
        "StandardError" => "Exception", "RuntimeError" => "StandardError", "ArgumentError" => "StandardError",
        "TypeError" => "StandardError", "NameError" => "StandardError", "NoMethodError" => "NameError",
        "IndexError" => "StandardError", "KeyError" => "IndexError", "RangeError" => "StandardError",
        "ZeroDivisionError" => "StandardError", "IOError" => "StandardError", "EOFError" => "IOError",
        "SystemCallError" => "StandardError", "EncodingError" => "StandardError", "LocalJumpError" => "StandardError"
      }.freeze

      def definitely_catches?(caught_name, failure_name, builtins_available: true)
        caught_raw = caught_name.to_s
        failure_raw = failure_name.to_s
        unless builtins_available
          # Once source-local shadowing is possible, only two explicitly
          # absolute constant paths identify the same exception unambiguously.
          return caught_raw == failure_raw && caught_raw.start_with?("::")
        end
        caught = caught_raw.sub(/\A::/, "")
        failure = failure_raw.sub(/\A::/, "")
        return true if caught == failure
        return false unless !caught.include?("::") && !failure.include?("::")
        return true if caught == "Exception"
        return false unless BUILTIN_EXCEPTION_PARENTS.key?(failure)
        parent = BUILTIN_EXCEPTION_PARENTS[failure]
        while parent
          return true if parent == caught
          parent = BUILTIN_EXCEPTION_PARENTS[parent]
        end
        false
      end
      private_class_method :definitely_catches?

      def builtin_exception_shadowed?(tree)
        shadowed = false
        visit = lambda do |node|
          return if shadowed || !node
          if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
            name = node.constant_path&.slice.to_s.sub(/\A::/, "").split("::").last
            shadowed = true if BUILTIN_EXCEPTION_PARENTS.key?(name) || name == "Exception"
          elsif node.is_a?(Prism::ConstantWriteNode) || node.is_a?(Prism::ConstantPathWriteNode)
            name = node.name.to_s if node.respond_to?(:name)
            name ||= node.slice.to_s.split("::").last.to_s.split(/[ =]/).first
            shadowed = true if BUILTIN_EXCEPTION_PARENTS.key?(name) || name == "Exception"
          elsif node.is_a?(Prism::CallNode) && %i[const_set class_eval module_eval eval using refine].include?(node.name)
            shadowed = true
          end
          node.child_nodes.compact.each { |child| visit.call(child) }
        end
        visit.call(tree)
        shadowed
      end
      private_class_method :builtin_exception_shadowed?

      def builtin_nondeterministic_effect(call)
        receiver = call[:receiver]&.slice.to_s.sub(/\A::/, "")
        name = call[:name]
        reads = if name == :now && receiver == "Time"
                  ["wall_time"]
                elsif name == :rand && (receiver.empty? || %w[Kernel Random].include?(receiver))
                  ["random"]
                end
        reads && { "needs" => [], "reads" => reads, "writes" => [], "fails" => [], "unknown" => false, "nondeterministic" => true }
      end
      private_class_method :builtin_nondeterministic_effect

      def builtin_effect_shadowed?(tree)
        shadowed = false
        visit = lambda do |node, owner = ""|
          return if shadowed || !node
          if node.is_a?(Prism::ClassNode)
            next_owner = constant_name(node.constant_path, owner)
            shadowed = true if %w[Time Kernel Random].include?(next_owner.split("::").last)
            visit.call(node.body, next_owner)
            return
          elsif node.is_a?(Prism::ModuleNode)
            next_owner = constant_name(node.constant_path, owner)
            shadowed = true if %w[Time Kernel Random].include?(next_owner.split("::").last)
            visit.call(node.body, next_owner)
            return
          elsif node.is_a?(Prism::DefNode) && %w[now rand].include?(node.name.to_s)
            # Any definition can participate through inheritance, reopening, or
            # singleton dispatch; keep builtin attribution conservative.
            shadowed = true
          elsif node.is_a?(Prism::SingletonClassNode)
            shadowed = true
          elsif node.is_a?(Prism::AliasMethodNode) || node.is_a?(Prism::UndefNode)
            shadowed = true
          elsif node.is_a?(Prism::CallNode) && %i[using refine module_eval class_eval define_method define_singleton_method alias_method prepend include extend const_set].include?(node.name)
            shadowed = true
          elsif node.is_a?(Prism::ConstantWriteNode) || node.is_a?(Prism::ConstantPathWriteNode)
            shadowed = true if node.slice.to_s.match?(/\b(?:Time|Kernel|Random)\b/)
          end
          node.child_nodes.compact.each { |child| visit.call(child, owner) }
        end
        visit.call(tree)
        shadowed
      end
      private_class_method :builtin_effect_shadowed?

      def explicit_superclass_present?(tree)
        found = false
        visit = lambda do |node|
          return if found || !node
          found = true if node.is_a?(Prism::ClassNode) && node.superclass
          node.child_nodes.compact.each { |child| visit.call(child) }
        end
        visit.call(tree)
        found
      end
      private_class_method :explicit_superclass_present?

      # This refinement only recognizes a very small, syntactically closed subset.
      # It records a TESTED source summary, never a semantic proof. Ruby's runtime
      # can still replace core methods outside this analyzed source.
      INTEGER_ARITHMETIC = %i[+ - *].freeze
      INTEGER_COMPARISONS = %i[< <= > >= == !=].freeze

      def typed_integer_operators(root, typed_method, methods, source, tree, analyzed_definition_line)
        return nil unless typed_method.is_a?(Hash) && typed_method[:target] == root[:target]
        params = typed_method[:params]
        return nil unless params.is_a?(Array) && !params.empty?
        return nil unless params.all? { |param| param.is_a?(Hash) && param[:name].is_a?(String) && param[:type].to_s == "Integer" }
        prism = root[:node]
        return nil unless prism && prism.parameters
        if analyzed_definition_line
          return nil unless analyzed_definition_line.is_a?(Integer) && prism.location.start_line == analyzed_definition_line
        end
        parameters = prism.parameters
        return nil unless parameters.optionals.empty? && parameters.posts.empty? && parameters.rest.nil? &&
          parameters.keyword_rest.nil? && parameters.block.nil? &&
          parameters.keywords.all? { |param| param.is_a?(Prism::RequiredKeywordParameterNode) }
        required = parameters.requireds + parameters.keywords
        parameter_names = required.map do |param|
          case param
          when Prism::RequiredParameterNode, Prism::RequiredKeywordParameterNode then param.name.to_s
          else return nil
          end
        end
        return nil unless required.length == params.length && parameter_names == params.map { |param| param[:name] }
        names = params.map { |param| param[:name] }
        body = prism.body
        return nil unless body.is_a?(Prism::StatementsNode) && body.body.length == 1
        expression = body.body.first
        return nil unless typed_integer_expression?(expression, names)
        return nil if core_dispatch_mutation?(tree)
        names
      rescue StandardError
        nil
      end
      private_class_method :typed_integer_operators

      def typed_integer_expression?(node, names)
        node = node.body.body.first if node.is_a?(Prism::ParenthesesNode) && node.body.body.length == 1
        return true if node.is_a?(Prism::IntegerNode)
        return names.include?(node.name.to_s) if node.is_a?(Prism::LocalVariableReadNode)
        return typed_integer_call?({ node: node }, names) if node.is_a?(Prism::CallNode)
        false
      end
      private_class_method :typed_integer_expression?

      def core_dispatch_mutation?(tree)
        found = false
        visit = lambda do |node|
          return if found || !node
          if node.is_a?(Prism::ClassNode) && constant_name(node.constant_path, "") == "Integer"
            found = true
            return
          end
          if node.is_a?(Prism::CallNode)
            receiver = node.receiver
            receiver_name = receiver&.slice.to_s.sub(/\A::/, "")
            found = true if node.name == :using || node.name == :refine ||
              (receiver_name == "Integer" && %i[define_method define_singleton_method alias_method undef_method remove_method prepend include extend class_eval module_eval].include?(node.name))
            return if found
          end
          node.child_nodes.compact.each { |child| visit.call(child) }
        end
        visit.call(tree)
        found
      end
      private_class_method :core_dispatch_mutation?

      def typed_integer_call?(call, names)
        return false unless call[:node].is_a?(Prism::CallNode)
        node = call[:node]
        return false unless (INTEGER_ARITHMETIC + INTEGER_COMPARISONS).include?(node.name)
        receiver = node.receiver
        args = node.arguments&.arguments || []
        return false unless receiver && args.length == 1
        if INTEGER_ARITHMETIC.include?(node.name)
          return integer_value_expression?(receiver, names) && integer_value_expression?(args.first, names)
        end
        INTEGER_COMPARISONS.include?(node.name) && integer_value_expression?(receiver, names) && integer_value_expression?(args.first, names)
      end
      private_class_method :typed_integer_call?

      def integer_value_expression?(node, names)
        return integer_value_expression?(node.body.body.first, names) if node.is_a?(Prism::ParenthesesNode) && node.body.body.length == 1
        return true if node.is_a?(Prism::IntegerNode)
        return names.include?(node.name.to_s) if node.is_a?(Prism::LocalVariableReadNode)
        return integer_value_expression?(node.receiver, names) &&
          (node.arguments&.arguments || []).length == 1 && integer_value_expression?(node.arguments.arguments.first, names) &&
          INTEGER_ARITHMETIC.include?(node.name) if node.is_a?(Prism::CallNode)
        false
      end
      private_class_method :integer_value_expression?

      def unsupported_call(label, reason)
        { name: nil, receiver: nil, label: label, unsupported: true, reason: reason }
      end
      private_class_method :unsupported_call

      def resolve_internal(call, current, methods)
        receiver = call[:receiver]
        return methods["#{current[:owner]}#{current[:singleton] ? '.' : '#'}#{call[:name]}"] if receiver.nil? || receiver.is_a?(Prism::SelfNode)
        nil
      end
      private_class_method :resolve_internal

      def constant_name(node, owner)
        return owner if node.nil?
        name = node.slice.to_s.sub(/\A::/, "")
        return name if name.include?("::") || owner.empty?
        "#{owner}::#{name}"
      end
      private_class_method :constant_name

      def normalize_effects(value)
        return nil unless value.is_a?(Hash)
        allowed = (EFFECT_KEYS + BOOLEAN_EFFECT_KEYS + ["unknown", :unknown, *EFFECT_KEYS.map(&:to_sym), *BOOLEAN_EFFECT_KEYS.map(&:to_sym)]).uniq
        return nil unless (value.keys - allowed).empty?
        return nil if value.key?("unknown") && value.key?(:unknown)
        unknown_present = value.key?("unknown") || value.key?(:unknown)
        unknown_value = value.key?("unknown") ? value["unknown"] : value[:unknown]
        return nil if unknown_present && unknown_value != true && unknown_value != false
        effects = EFFECT_KEYS.to_h do |key|
          symbol_key = key.to_sym
          return nil if value.key?(key) && value.key?(symbol_key)
          present = value.key?(key) || value.key?(symbol_key)
          items = value.key?(key) ? value[key] : (value.key?(symbol_key) ? value[symbol_key] : [])
          return nil if present && !items.is_a?(Array)
          return nil unless items.is_a?(Array) && items.all? { |item| item.is_a?(String) && !item.strip.empty? }
          [key, items.uniq]
        end
        effects["unknown"] = unknown_present && unknown_value == true
        boolean_effects = BOOLEAN_EFFECT_KEYS.to_h do |key|
          symbol_key = key.to_sym
          return nil if value.key?(key) && value.key?(symbol_key)
          present = value.key?(key) || value.key?(symbol_key)
          flag = value.key?(key) ? value[key] : value[symbol_key]
          return nil if present && flag != true && flag != false
          [key, present && flag]
        end
        effects.merge!(boolean_effects)
        effects
      end
      private_class_method :normalize_effects

      def contract_record?(value)
        value.is_a?(Hash) && (value.key?("id") || value.key?(:id)) && (value.key?("effects") || value.key?(:effects))
      end
      private_class_method :contract_record?

      def index_contracts(external_effects)
        external_effects.each_with_object({}) do |(key, value), index|
          next unless contract_record?(value)
          id = value["id"] || value[:id]
          next unless id.is_a?(String) && !id.empty?
          index[id] = :ambiguous if index.key?(id)
          index[id] ||= value
        end
      end
      private_class_method :index_contracts

      def contract_closure(root_id, index, supplied_root = nil)
        return { error: "trusted contract id is missing" } unless root_id.is_a?(String) && !root_id.empty?
        found = {}
        active = {}
        visit = lambda do |id|
          return "contract dependency cycle" if active[id]
          return nil if found.key?(id)
          record = index[id]
          return "ambiguous trusted contract id: #{id}" if record == :ambiguous
          return "missing transitive contract dependency: #{id}" unless record
          if id == root_id && supplied_root && contract_identity(supplied_root) != contract_identity(record)
            return "external contract record does not match indexed id: #{id}"
          end
          approved = record["approved"].nil? ? record[:approved] : record["approved"]
          revoked = record["revoked"].nil? ? record[:revoked] : record["revoked"]
          return "contract is not approved: #{id}" unless approved == true
          return "contract has invalid revoked flag: #{id}" unless [nil, true, false].include?(revoked)
          return "contract has been revoked: #{id}" if revoked == true
          pin_error = external_pin_error(record)
          return pin_error if pin_error
          dependencies = record["dependencies"] || record[:dependencies] || []
          return "contract dependencies must be an array: #{id}" unless dependencies.is_a?(Array)
          active[id] = true
          dependencies.each do |dependency|
            next unless contract_record?(dependency)
            dependency_id = dependency["id"] || dependency[:id]
            indexed_dependency = index[dependency_id]
            return "missing transitive contract dependency: #{dependency_id}" unless indexed_dependency
            return "ambiguous trusted contract id: #{dependency_id}" if indexed_dependency == :ambiguous
            return "embedded contract dependency does not match indexed id: #{dependency_id}" unless contract_identity(dependency) == contract_identity(indexed_dependency)
          end
          dependency_ids = dependencies.map { |dependency| contract_record?(dependency) ? (dependency["id"] || dependency[:id]) : dependency }
          return "invalid contract dependency id: #{id}" unless dependency_ids.all? { |dep| dep.is_a?(String) && !dep.empty? }
          dependency_ids.sort.each do |dependency_id|
            error = visit.call(dependency_id)
            return error if error
          end
          active.delete(id)
          effects = normalize_effects(record["effects"] || record[:effects])
          return "invalid external effect contract: #{id}" unless effects
          package = record["package"] || record[:package]
          approval_history = record["approval_history"] || record[:approval_history]
          digest_payload = { "id" => id, "target" => record["target"] || record[:target],
                             "effects" => effects, "dependencies" => dependency_ids.sort,
                             "approved" => approved, "revoked" => revoked,
                             "package" => canonical_package_pin(package),
                             "approval_history" => canonical_approval_history(approval_history) }
          found[id] = { "id" => id, "digest" => Digest::SHA256.hexdigest(JSON.generate(digest_payload)),
                        "dependency_ids" => dependency_ids.sort }
          nil
        end
        error = visit.call(root_id)
        error ? { error: error } : { contracts: found.values }
      end
      private_class_method :contract_closure

      def contract_identity(record)
        dependencies = record["dependencies"] || record[:dependencies] || []
        return nil unless dependencies.is_a?(Array)
        dependencies = dependencies.map { |entry| contract_record?(entry) ? (entry["id"] || entry[:id]) : entry }
        { "id" => record["id"] || record[:id],
          "target" => record["target"] || record[:target],
          "effects" => normalize_effects(record["effects"] || record[:effects]),
          "dependencies" => dependencies,
          "approved" => record.key?("approved") ? record["approved"] : record[:approved],
          "revoked" => record.key?("revoked") ? record["revoked"] : record[:revoked],
          "package" => canonical_package_pin(record["package"] || record[:package]),
          "approval_history" => canonical_approval_history(record["approval_history"] || record[:approval_history]) }
      end
      private_class_method :contract_identity

      def external_pin_error(record)
        target = record["target"] || record[:target]
        unless target.is_a?(String) && target.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*(?:#|\.)[a-z_]\w*[!?=]?\z/)
          return "external contract target is missing or malformed"
        end
        package = canonical_package_pin(record["package"] || record[:package])
        expected_keys = %w[name version platform artifact_path artifact_sha256]
        return "external contract package pin is missing or malformed" unless package.is_a?(Hash) &&
          package.keys.map(&:to_s).sort == expected_keys.sort &&
          package.values.all? { |value| value.is_a?(String) && !value.strip.empty? }
        return "external contract package name is malformed" unless package["name"].match?(/\A[A-Za-z0-9_.-]+\z/)
        begin
          Gem::Version.new(package["version"])
        rescue ArgumentError
          return "external contract package version is malformed"
        end
        return "external contract package platform is malformed" unless package["platform"].match?(/\A[A-Za-z0-9_.-]+\z/)
        path = package["artifact_path"].tr("\\", "/")
        return "external contract artifact path must be relative" if path.start_with?("/") || path.match?(/\A[A-Za-z]:/) || path.split("/").any? { |part| part.empty? || part == "." || part == ".." }
        return "external contract artifact digest is malformed" unless package["artifact_sha256"].match?(/\A[0-9a-f]{64}\z/)
        history = canonical_approval_history(record["approval_history"] || record[:approval_history])
        return "external contract approval history is missing or malformed" unless valid_approval_history?(history, package["artifact_sha256"],
          record["revoked"].nil? ? record[:revoked] : record["revoked"])
        nil
      end
      private_class_method :external_pin_error

      def valid_approval_history?(history, artifact_digest, revoked)
        required = %w[event_id decision approver timestamp artifact_sha256]
        return false unless history.is_a?(Array) && !history.empty? && history.all? do |event|
          event.is_a?(Hash) && event.keys.map(&:to_s).sort == required.sort &&
            required.all? { |key| event[key].is_a?(String) && !event[key].strip.empty? } &&
            event["event_id"].match?(/\A[A-Za-z0-9_.:-]+\z/) &&
            %w[approved revoked].include?(event["decision"]) &&
            event["artifact_sha256"] == artifact_digest && valid_approval_timestamp?(event["timestamp"])
        end
        return false unless history.map { |event| event["event_id"] }.uniq.length == history.length
        decisions = history.map { |event| event["decision"] }
        return false unless decisions.include?("approved") && decisions.last == (revoked == true ? "revoked" : "approved")
        true
      end
      private_class_method :valid_approval_history?

      def valid_approval_timestamp?(timestamp)
        Time.iso8601(timestamp)
        true
      rescue ArgumentError
        false
      end
      private_class_method :valid_approval_timestamp?

      def canonical_package_pin(package)
        return nil unless package.is_a?(Hash)
        %w[name version platform artifact_path artifact_sha256].to_h do |key|
          [key, package[key] || package[key.to_sym]]
        end
      end
      private_class_method :canonical_package_pin

      def canonical_approval_history(history)
        return nil unless history.is_a?(Array)
        history.map do |event|
          %w[event_id decision approver timestamp artifact_sha256].to_h do |key|
            [key, event[key] || event[key.to_sym]]
          end
        end
      end
      private_class_method :canonical_approval_history

      def empty_effects
        { "needs" => [], "reads" => [], "writes" => [], "fails" => [], "unknown" => false, "nondeterministic" => false }
      end
      private_class_method :empty_effects

      def merge_effects!(left, right)
        EFFECT_KEYS.each { |key| left[key] |= right.fetch(key) }
        left["unknown"] ||= right.fetch("unknown", false)
        left["nondeterministic"] ||= right.fetch("nondeterministic", false)
      end
      private_class_method :merge_effects!

      def unknown(code, message, digest = nil)
        { "schema" => 3, "kind" => "rubyvow_source_effects", "status" => "UNKNOWN",
          "complete" => false, "scope" => "source effect analysis", "source_digest" => digest,
          "resolved_calls" => [], "unresolved_calls" => [], "errors" => [{ "code" => code, "message" => message }] }
      end
      private_class_method :unknown
    end
  end
end
