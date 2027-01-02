# frozen_string_literal: true

require "digest"
require "prism"
require_relative "../core"

module RubyVow
  module Rails
    # A narrow structural bridge for a pure policy method over immutable
    # snapshot values. It accepts only a small, explicit expression grammar.
    # Unsupported Ruby shapes stay UNKNOWN; no runtime evaluation is used.
    module PolicyContract
      module_function

      def audit(implementation_path:, contract_path:, target:, contract_target:, field_mapping:, snapshot_fields:)
        implementation_bytes = File.binread(implementation_path)
        contract_bytes = File.binread(contract_path)
        implementation = implementation_bytes.dup.force_encoding(Encoding::UTF_8)
        return unknown("SOURCE_ENCODING") unless implementation.valid_encoding?
        parsed = Prism.parse(implementation)
        return unknown("POLICY_SOURCE_PARSE_FAILED") unless parsed.success?
        source_method = find_policy_method(parsed.value, implementation, target.to_s)
        return unknown("POLICY_TARGET_AMBIGUOUS_OR_DYNAMIC") if source_method == :ambiguous
        return unknown("POLICY_TARGET_NOT_FOUND") unless source_method

        contract = RubyVow::Frontend::Source.new(contract_path, contract_bytes).parse
        return unknown("POLICY_CONTRACT_PARSE_FAILED") unless contract.errors.empty?
        contract_method = contract.methods.find { |method| method[:target] == contract_target.to_s }
        return unknown("POLICY_CONTRACT_TARGET_NOT_FOUND") unless contract_method
        return unknown("POLICY_CONTRACT_SHAPE_UNSUPPORTED") unless valid_contract_shape?(contract_method)

        parameters = source_method.fetch(:parameters)
        return unknown("POLICY_PARAMETER_BINDING_MISMATCH") unless parameters == %w[actor document]
        mapping = normalize_mapping(field_mapping, parameters)
        return unknown("POLICY_FIELD_MAPPING_UNSUPPORTED") unless mapping
        normalized_snapshot_fields = normalize_snapshot_fields(snapshot_fields, parameters)
        return unknown("POLICY_SNAPSHOT_FIELDS_UNSUPPORTED") unless normalized_snapshot_fields

        contract_parameters = contract_method.fetch(:params).map { |item| item.fetch(:name).to_s }
        return unknown("POLICY_CONTRACT_PARAMETER_MISMATCH") unless mapping.keys.sort == contract_parameters.sort
        parameter_types = contract_method.fetch(:params).to_h { |parameter| [parameter.fetch(:name).to_s, parameter.fetch(:type).to_s] }
        return unknown("POLICY_FIELD_TYPES_MISMATCH") unless mapping.all? do |name, formula|
          formula_type(formula, normalized_snapshot_fields) == parameter_types.fetch(name)
        end
        contract_body = parse_one(contract_method.fetch(:body))
        ensure_clause = contract_method.fetch(:clauses).find { |clause| clause[:kind] == "ensures" }
        ensure_node = ensure_clause && parse_one(ensure_clause.fetch(:text))
        return unknown("POLICY_CONTRACT_EXPRESSION_UNSUPPORTED") unless contract_body && ensure_node
        ensured_expression = result_equality_rhs(ensure_node)
        return unknown("POLICY_CONTRACT_ENSURES_MISMATCH") unless ensured_expression
        contract_formula = canonical(contract_body, mapping: mapping)
        ensured_formula = canonical(ensured_expression, mapping: mapping)
        return unknown("POLICY_CONTRACT_BODY_ENSURES_MISMATCH") unless contract_formula && contract_formula == ensured_formula

        source_formula = source_policy_formula(source_method.fetch(:body))
        return unknown("POLICY_SOURCE_EXPRESSION_UNSUPPORTED") unless source_formula
        expected_formula = canonical(contract_body, mapping: mapping)
        return rejected("POLICY_SOURCE_CONTRACT_MISMATCH") unless source_formula == expected_formula

        material = {
          "schema" => 1, "target" => target.to_s, "contract_target" => contract_target.to_s,
          "implementation_digest" => Digest::SHA256.hexdigest(implementation_bytes),
          "contract_digest" => Digest::SHA256.hexdigest(contract_bytes),
          "parameters" => parameters, "field_mapping" => canonical_mapping(mapping),
          "snapshot_fields" => normalized_snapshot_fields,
          "source_formula" => source_formula, "contract_formula" => expected_formula,
          "rule" => "exact AST correspondence in the restricted pure snapshot-policy subset"
        }
        { "status" => "SOURCE_BOUND", "target" => target.to_s,
          "contract_target" => contract_target.to_s,
          "implementation_digest" => material.fetch("implementation_digest"),
          "contract_digest" => material.fetch("contract_digest"),
          "binding_digest" => Digest::SHA256.hexdigest(JSON.generate(material)),
          "formula" => expected_formula, "rule" => material.fetch("rule") }
      rescue SystemCallError
        unknown("POLICY_INPUT_UNAVAILABLE")
      rescue StandardError => error
        unknown("POLICY_AUDIT_FAILED:#{error.class}")
      end

      def find_policy_method(root, source, target)
        match = target.match(/\A(.+)([.#])([a-zA-Z_]\w*[!?=]?)\z/)
        return :ambiguous unless match
        class_name, separator, method_name = match.captures
        classes = []
        visit_classes = lambda do |node, namespace|
          return unless node.respond_to?(:child_nodes)
          if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
            name = node.constant_path&.location&.slice.to_s
            child_namespace = namespace.empty? ? name : "#{namespace}::#{name}"
            classes << node if child_namespace == class_name && node.is_a?(Prism::ClassNode)
            node.child_nodes.compact.each { |child| visit_classes.call(child, child_namespace) }
            return
          end
          node.child_nodes.compact.each { |child| visit_classes.call(child, namespace) }
        end
        visit_classes.call(root, "")
        return :ambiguous if classes.length > 1
        return nil if classes.empty?
        class_body = classes.first.body
        statements = Array(class_body&.body).compact
        direct = statements.select do |node|
          node.is_a?(Prism::DefNode) && node.name.to_s == method_name &&
            (separator == "." ? node.receiver.is_a?(Prism::SelfNode) : node.receiver.nil?)
        end
        nested_target = false
        dynamic_definition = false
        inspect_nested = lambda do |node, root_node|
          return unless node.respond_to?(:child_nodes)
          if !root_node && node.is_a?(Prism::DefNode) && node.name.to_s == method_name && !direct.include?(node)
            nested_target = true
          end
          if node.is_a?(Prism::CallNode) &&
              %i[define_method define_singleton_method class_eval module_eval eval].include?(node.name)
            dynamic_definition = true
          end
          node.child_nodes.compact.each { |child| inspect_nested.call(child, false) }
        end
        inspect_nested.call(class_body, true)
        return :ambiguous if dynamic_definition || nested_target || direct.length != 1
        method = direct.first
        parameters = method.parameters
        return :ambiguous unless parameters && parameters.requireds.length == 2 && parameters.optionals.empty? &&
          parameters.posts.empty? && parameters.rest.nil? && parameters.keywords.empty? &&
          parameters.keyword_rest.nil? && parameters.block.nil?
        { parameters: parameters.requireds.map { |parameter| parameter.name.to_s }, body: method.body }
      end

      def valid_contract_shape?(method)
        method[:mode] == "verified" && method[:return_type] == "Bool" &&
          method[:params].all? { |parameter| parameter[:type] == "Bool" } &&
          method[:clauses].any? { |clause| clause[:kind] == "pure" } &&
          method[:clauses].count { |clause| clause[:kind] == "ensures" } == 1 &&
          method[:clauses].all? { |clause| %w[pure requires ensures].include?(clause[:kind]) } &&
          method[:clauses].select { |clause| clause[:kind] == "requires" }.all? { |clause| clause[:text].strip == "true" }
      end

      def normalize_mapping(mapping, source_parameters)
        return nil unless mapping.is_a?(Hash) && mapping.keys.all? { |key| key.is_a?(String) }
        normalized = mapping.to_h do |name, expression|
          return nil unless expression.is_a?(String)
          node = parse_one(expression)
          formula = node && canonical(node, variables: source_parameters)
          return nil unless formula
          [name, formula]
        end
        normalized
      end

      def normalize_snapshot_fields(fields, source_parameters)
        return nil unless fields.is_a?(Hash) && fields.keys.sort == source_parameters.sort
        normalized = fields.to_h do |parameter, attributes|
          return nil unless attributes.is_a?(Hash) && attributes.keys.all? { |name| name.is_a?(String) }
          return nil unless attributes.values.all? { |type| %w[Integer Bool].include?(type.to_s) }
          [parameter, attributes.to_h { |name, type| [name, type.to_s] }]
        end
        normalized
      end

      def formula_type(formula, snapshot_fields)
        return "Bool" if formula.is_a?(Array) && formula.first == :bool
        if formula.is_a?(Array) && formula.first == :field && formula[1].is_a?(Array) && formula[1].first == :var
          return snapshot_fields.dig(formula[1][1], formula[2])
        end
        if formula.is_a?(Array) && %i[eq ne].include?(formula.first)
          left_type = formula_type(formula[1], snapshot_fields)
          right_type = formula_type(formula[2], snapshot_fields)
          return "Bool" if left_type && left_type == right_type
        end
        if formula.is_a?(Array) && %i[and or].include?(formula.first) &&
            formula.drop(1).all? { |child| formula_type(child, snapshot_fields) == "Bool" }
          return "Bool"
        end
        nil
      end

      def source_policy_formula(body)
        nodes = Array(body&.body).compact
        return nil if nodes.empty?
        expression = if nodes.length == 1
                       nodes.first
                     elsif nodes.length == 2 && nodes.first.is_a?(Prism::UnlessNode) &&
                         return_false?(nodes.first.statements) && nodes.last
                       predicate = canonical(nodes.first.predicate, variables: %w[actor document])
                       tail = canonical(nodes.last, variables: %w[actor document])
                       return nil unless predicate && tail
                       [:and, predicate, tail]
                     else
                       return nil
                     end
        expression.is_a?(Array) ? expression : canonical(expression, variables: %w[actor document])
      end

      def return_false?(statements)
        body = Array(statements&.body)
        body.length == 1 && body.first.is_a?(Prism::ReturnNode) &&
          Array(body.first.arguments&.arguments).one? { |node| node.is_a?(Prism::FalseNode) }
      end

      def result_equality_rhs(node)
        return nil unless node.is_a?(Prism::CallNode) && node.name == :== && node.receiver &&
          node.arguments&.arguments&.length == 1 && node.block.nil?
        left = node.receiver
        right = node.arguments.arguments.first
        if local_name(left) == "result"
          right
        elsif local_name(right) == "result"
          left
        end
      end

      def canonical(node, mapping: {}, variables: [])
        return nil unless node.respond_to?(:type)
        case node.type
        when :local_variable_read_node
          name = node.name.to_s
          mapping.fetch(name) { variables.include?(name) ? [:var, name] : nil }
        when :true_node then [:bool, true]
        when :false_node then [:bool, false]
        when :parentheses_node
          body = Array(node.body&.body)
          body.length == 1 ? canonical(body.first, mapping: mapping, variables: variables) : nil
        when :and_node, :or_node
          left = canonical(node.left, mapping: mapping, variables: variables)
          right = canonical(node.right, mapping: mapping, variables: variables)
          left && right ? [node.type == :and_node ? :and : :or, left, right] : nil
        when :call_node
          if node.receiver.nil? && node.arguments.nil?
            name = node.name.to_s
            return mapping.fetch(name) if mapping.key?(name)
            return [:var, name] if variables.include?(name)
            return nil
          end
          if node.receiver && node.arguments.nil? && node.block.nil?
            receiver = canonical(node.receiver, mapping: mapping, variables: variables)
            return receiver && [:field, receiver, node.name.to_s]
          end
          args = Array(node.arguments&.arguments)
          return nil unless node.receiver && args.length == 1 && node.block.nil?
          left = canonical(node.receiver, mapping: mapping, variables: variables)
          right = canonical(args.first, mapping: mapping, variables: variables)
          return nil unless left && right
          operator = { "==" => :eq, "!=" => :ne, "&&" => :and, "||" => :or }.fetch(node.name.to_s, nil)
          operator ? [operator, left, right] : nil
        else nil
        end
      end

      def local_name(node)
        return node.name.to_s if node.is_a?(Prism::LocalVariableReadNode)
        if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.arguments.nil?
          return node.name.to_s
        end
        nil
      end

      def canonical_mapping(mapping)
        mapping.keys.sort.to_h { |key| [key, mapping.fetch(key)] }
      end

      def parse_one(text)
        parsed = Prism.parse(text.to_s)
        return nil unless parsed.success? && parsed.value.statements.body.length == 1
        parsed.value.statements.body.first
      end

      def rejected(code)
        { "status" => "REJECTED", "reason_code" => code }
      end

      def unknown(code)
        { "status" => "UNKNOWN", "reason_code" => code }
      end
    end
  end
end
