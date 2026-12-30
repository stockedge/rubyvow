# frozen_string_literal: true

require "digest"
require "prism"

module RubyVow
  module Analysis
    # Conservative effect/call-chain analysis over a statically resolved Prism
    # subset. Only exact internal method targets and caller-supplied external
    # contracts are resolved. Dynamic dispatch remains UNKNOWN.
    module SourceEffects
      EFFECT_KEYS = %w[needs reads writes fails].freeze
      DYNAMIC_DISPATCH = %i[send public_send __send__ method_missing eval instance_eval class_eval].freeze
      module_function

      def analyze(source, target:, declared_effects:, external_effects: {})
        unless source.is_a?(String)
          return unknown("SOURCE_TYPE", "source must be a String")
        end
        parsed = Prism.parse(source)
        unless parsed.success?
          return unknown("RUBY_PARSE", "source does not parse with Prism", Digest::SHA256.hexdigest(source))
        end
        methods = collect_methods(parsed.value, source)
        root = methods[target.to_s]
        return unknown("TARGET_UNRESOLVED", "cannot resolve target #{target}", Digest::SHA256.hexdigest(source)) unless root
        declared = normalize_effects(declared_effects)
        return unknown("DECLARED_EFFECTS_INVALID", "declared effects must contain arrays", Digest::SHA256.hexdigest(source)) unless declared
        external = external_effects.to_h { |key, value| [key.to_s, normalize_effects(value)] }

        actual = empty_effects
        resolved_calls = []
        unresolved_calls = []
        chains = {}
        visited = {}
        walk = lambda do |method, chain|
          return if visited[method[:target]]
          visited[method[:target]] = true
          method[:calls].each do |call|
            label = call[:label]
            if DYNAMIC_DISPATCH.include?(call[:name])
              unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "dynamic dispatch" }
              next
            end
            internal = resolve_internal(call, method, methods)
            if internal
              resolved_calls << { "call" => label, "target" => internal[:target], "visibility" => internal[:visibility], "chain" => chain + [internal[:target]] }
              walk.call(internal, chain + [internal[:target]])
            else
              contract = external[label]
              unless contract
                unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "unregistered external or unresolved dispatch" }
                next
              end
              if contract.nil?
                unresolved_calls << { "call" => label, "chain" => chain + [label], "reason" => "invalid external effect contract" }
                next
              end
              merge_effects!(actual, contract)
              contract.each do |key, values|
                next unless EFFECT_KEYS.include?(key) && values.is_a?(Array)
                values.each { |value| chains["#{key}:#{value}"] ||= chain + [label] }
              end
              resolved_calls << { "call" => label, "target" => label, "kind" => "external_contract", "chain" => chain + [label] }
            end
          end
        end
        walk.call(root, [root[:target]])

        extra = EFFECT_KEYS.flat_map { |key| (actual.fetch(key) - declared.fetch(key)).map { |item| "#{key}:#{item}" } }
        unknown = unresolved_calls.any? || actual["unknown"]
        status = if extra.any?
                   "REFUTED"
          elsif unknown
                   "UNKNOWN"
                 else
                   "TESTED"
                 end
        { "schema" => 3, "kind" => "rubyvow_source_effects", "status" => status,
          "complete" => false, "scope" => "statically resolved method call graph plus supplied external contracts",
          "target" => root[:target], "source_digest" => Digest::SHA256.hexdigest(source),
          "declared_effects" => declared, "observed_effects" => actual,
          "excess_effects" => extra, "resolved_calls" => resolved_calls,
          "unresolved_calls" => unresolved_calls, "effect_chains" => chains,
          "trust_boundary" => ["Prism AST and this call resolver", "supplied external effect contracts"],
          "reason_codes" => (extra.any? ? ["EFFECT_EXCESS"] : []) + (unresolved_calls.empty? ? [] : ["UNRESOLVED_DISPATCH"]) }
      rescue StandardError => error
        unknown("SOURCE_ANALYSIS_ERROR", "#{error.class}: #{error.message}", Digest::SHA256.hexdigest(source.to_s))
      end

      def collect_methods(root, source)
        methods = {}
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
              elsif child.is_a?(Prism::DefNode)
                singleton = !child.receiver.nil?
                separator = singleton ? "." : "#"
                target = "#{owner}#{separator}#{child.name}"
                methods[target] = { target: target, owner: owner, name: child.name,
                                    singleton: singleton, visibility: current_visibility,
                                    calls: collect_calls(child.body, source) }
              elsif child.is_a?(Prism::ClassNode) || child.is_a?(Prism::ModuleNode)
                walk_scope.call(child, owner, :public)
              end
            end
          end
        end
        walk_scope.call(root, "", :public)
        methods
      end
      private_class_method :collect_methods

      def collect_calls(node, source, calls = [])
        return calls unless node
        if node.is_a?(Prism::DefNode) || node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
          return calls
        end
        if node.is_a?(Prism::CallNode)
          receiver = node.receiver
          receiver_text = receiver&.slice
          label = receiver_text ? "#{receiver_text}.#{node.name}" : node.name.to_s
          calls << { name: node.name, receiver: receiver, label: label, node: node }
        end
        node.child_nodes.compact.each { |child| collect_calls(child, source, calls) }
        calls
      end
      private_class_method :collect_calls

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
        effects = EFFECT_KEYS.to_h do |key|
          items = value[key] || value[key.to_sym] || []
          return nil unless items.is_a?(Array) && items.all? { |item| item.is_a?(String) }
          [key, items.uniq]
        end
        effects["unknown"] = !!(value["unknown"] || value[:unknown])
        effects
      end
      private_class_method :normalize_effects

      def empty_effects
        { "needs" => [], "reads" => [], "writes" => [], "fails" => [], "unknown" => false }
      end
      private_class_method :empty_effects

      def merge_effects!(left, right)
        EFFECT_KEYS.each { |key| left[key] |= right.fetch(key) }
        left["unknown"] ||= right.fetch("unknown", false)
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
