# frozen_string_literal: true

require_relative '../ir/expression'
require 'prism'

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
        subtype?(actual, expected, declarations)
      end

      def override_errors(base_method, override_method, declarations = {})
        errors = []
        base_params = Array(base_method[:params])
        override_params = Array(override_method[:params])
        if base_params.length != override_params.length
          return ['OVERRIDE_ARITY_MISMATCH']
        end
        base_params.zip(override_params).each do |base_param, override_param|
          # The child must accept every argument admitted by its parent.
          unless subtype?(base_param[:type], override_param[:type], declarations)
            errors << "OVERRIDE_PARAMETER_NOT_CONTRAVARIANT:#{base_param[:name]}"
          end
        end
        unless subtype?(override_method[:return_type], base_method[:return_type], declarations)
          errors << 'OVERRIDE_RETURN_NOT_COVARIANT'
        end

        base_clauses = Array(base_method[:clauses])
        override_clauses = Array(override_method[:clauses])
        base_pure = base_clauses.any? { |clause| clause[:kind] == 'pure' }
        override_pure = override_clauses.any? { |clause| clause[:kind] == 'pure' }
        errors << 'OVERRIDE_EFFECT_EXPANSION' if base_pure && !override_pure
        # Canonicalize both methods to tagged positional bindings. A free
        # identifier in the child can otherwise collide with a parent name.
        base_bindings = positional_bindings(base_params)
        override_bindings = positional_bindings(override_params)
        if base_bindings.nil? || override_bindings.nil?
          errors << 'OVERRIDE_PARAMETER_BINDING_UNVERIFIABLE'
        end
        base_requires = clause_texts(base_clauses, 'requires', base_bindings || {})
        override_requires = clause_texts(override_clauses, 'requires', override_bindings || {})
        errors << 'OVERRIDE_PRECONDITION_STRENGTHENED' unless (override_requires - base_requires).empty?
        base_ensures = clause_texts(base_clauses, 'ensures', base_bindings || {})
        override_ensures = clause_texts(override_clauses, 'ensures', override_bindings || {})
        errors << 'OVERRIDE_POSTCONDITION_WEAKENED' unless (base_ensures - override_ensures).empty?

        # Effect declarations are upper bounds. An omitted row is empty per
        # the language contract; pure is the shorthand for empty effects.
        %w[needs reads writes].each do |kind|
          base_effects = effect_names(base_clauses, kind)
          override_effects = effect_names(override_clauses, kind)
          errors << 'OVERRIDE_EFFECT_EXPANSION' unless (override_effects - base_effects).empty?
        end
        base_nondeterministic = base_clauses.any? { |clause| clause[:kind] == 'nondeterministic' }
        override_nondeterministic = override_clauses.any? { |clause| clause[:kind] == 'nondeterministic' }
        errors << 'OVERRIDE_EFFECT_EXPANSION' if override_nondeterministic && !base_nondeterministic
        base_yields = base_clauses.select { |clause| clause[:kind] == 'yields' }
        override_yields = override_clauses.select { |clause| clause[:kind] == 'yields' }
        if base_yields.length > 1 || override_yields.length > 1 ||
           (base_yields.any? && (override_yields.length != 1 || !yield_bound_subset?(override_yields.first[:text], base_yields.first[:text])))
          errors << 'OVERRIDE_EFFECT_EXPANSION'
        end
        # Non-pure rows need source evidence before the declared upper bounds
        # can establish substitutability. Pure body checking is handled by the
        # method verifier; keep that concern separate from override variance.
        unless base_pure
          unless effect_evidence_valid?(base_method, base_clauses) &&
              effect_evidence_valid?(override_method, override_clauses)
            errors << 'OVERRIDE_EFFECTS_UNVERIFIABLE'
          end
        end
        base_fails = effect_names(base_clauses, 'fails')
        override_fails = effect_names(override_clauses, 'fails')
        errors << 'OVERRIDE_EXCEPTION_SET_EXPANDED' unless (override_fails - base_fails).empty?
        base_no_raise = base_clauses.any? { |clause| clause[:kind] == 'no_raise' }
        override_no_raise = override_clauses.any? { |clause| clause[:kind] == 'no_raise' }
        errors << 'OVERRIDE_NO_RAISE_WEAKENED' if base_no_raise && !override_no_raise
        base_exception_posts = clause_texts(base_clauses, 'ensures_on', base_bindings || {}).sort
        override_exception_posts = clause_texts(override_clauses, 'ensures_on', override_bindings || {}).sort
        errors << 'OVERRIDE_EXCEPTION_POSTCONDITION_WEAKENED' unless (base_exception_posts - override_exception_posts).empty?
        errors.uniq
      end

      def clause_texts(clauses, kind, bindings = {})
        clauses.select { |clause| clause[:kind] == kind }.map do |clause|
          exception = clause[:exception].to_s
          text = canonical_contract_text(clause[:text].to_s, bindings)
          [exception, text].reject(&:empty?).join(' ')
        end
      end

      # Normalize insignificant whitespace only outside quoted literals. This
      # deliberately keeps literal contents byte-for-byte significant.
      def canonical_contract_text(text, bindings = {})
        protected_ranges = literal_ranges(text)
        out = +''
        token = +''
        quote = nil
        escaped = false
        flush = lambda do
          unless token.empty?
            out << token
            token.clear
          end
        end
        byte_offset = 0
        text.each_char do |char|
          offset = byte_offset
          if protected_ranges.any? { |start, finish| offset >= start && offset < finish }
            flush.call unless quote
            out << char
            byte_offset += char.bytesize
            next
          end
          if quote
            out << char
            if escaped
              escaped = false
            elsif char == '\\'
              escaped = true
            elsif char == quote
              quote = nil
            end
          elsif char == "'" || char == '"'
            flush.call
            quote = char
            out << char
          elsif char.match?(/[A-Za-z0-9_]/)
            token << char
          elsif char.match?(/\s/)
            flush.call
            out << ' ' unless out.empty? || out.end_with?(' ')
          else
            flush.call
            out << char
          end
          byte_offset += char.bytesize
        end
        flush.call
        bind_contract_identifiers(out.strip, bindings)
      end

      # Prism's scoped AST distinguishes parameter reads from selectors,
      # symbols, and bare calls. Parse failures carry the binding map into the
      # comparison key so uncertain renames cannot compare equal by accident.
      def bind_contract_identifiers(text, bindings)
        return text if bindings.empty?
        parsed = Prism.parse(text, scopes: [bindings.keys.map(&:to_sym)])
        unless parsed.errors.empty?
          return "\0unparsed-binding:#{bindings.sort.to_a.inspect}\0#{text}"
        end
        replacements = []
        visit = lambda do |node|
          if node.is_a?(Prism::LocalVariableReadNode) && node.depth.zero? && bindings.key?(node.name.to_s)
            location = node.location
            replacements << [location.start_offset, location.length, bindings.fetch(node.name.to_s)]
          end
          node.compact_child_nodes.each { |child| visit.call(child) }
        end
        visit.call(parsed.value)
        return text if replacements.empty?
        source = text.b
        replacements.reverse_each do |offset, length, replacement|
          source = source.byteslice(0, offset) + replacement.b + source.byteslice(offset + length, source.bytesize - offset - length).to_s.b
        end
        source.force_encoding(text.encoding)
      rescue StandardError
        text
      end

      def literal_ranges(text)
        Prism.lex(text).value.filter_map do |token, _state|
          next unless token.type == :STRING_CONTENT
          [token.location.start_offset, token.location.end_offset]
        end
      rescue StandardError
        []
      end

      def effect_names(clauses, kind)
        clauses.select { |clause| clause[:kind] == kind }
          .flat_map do |clause|
            text = clause[:text].to_s.strip
            text == 'none' ? [] : text.split(',').map(&:strip)
          end
          .reject(&:empty?).uniq
      end

      def positional_bindings(params)
        names = params.map { |param| param[:name].to_s }
        return nil if names.any?(&:empty?) || names.uniq.length != names.length

        names.each_with_index.to_h { |name, index| [name, "\0rubyvow-param:#{index}\0"] }
      end

      # A non-pure row can be compared when the body analysis supplied a
      # complete, closed effect summary and it fits within the declared upper
      # bound. Missing or unknown analysis stays unverifiable.
      def effect_evidence_valid?(method, clauses)
        effects = method[:effects]
        return false unless effects.is_a?(Hash)
        unknown_keys = [:unknown, 'unknown'].select { |key| effects.key?(key) }
        return false unless unknown_keys.one? && effects[unknown_keys.first] == false
        nondeterminism_keys = [:nondeterminism, 'nondeterminism', :nondeterministic, 'nondeterministic']
          .select { |key| effects.key?(key) }
        return false unless nondeterminism_keys.one?
        nondeterminism = effects[nondeterminism_keys.first]
        declared_nondeterministic = clauses.any? { |clause| clause[:kind] == 'nondeterministic' }
        return false unless [true, false].include?(nondeterminism)
        return false if nondeterminism && !declared_nondeterministic

        %w[needs reads writes fails].all? do |kind|
          actual = effects[kind.to_sym] || effects[kind]
          next false unless actual.is_a?(Array)
          (actual.map(&:to_s) - effect_names(clauses, kind)).empty?
        end
      end

      def yield_bound_subset?(override_bound, base_bound)
        allowed = { 'once' => 0b010, 'at_most_once' => 0b011, 'many' => 0b111 }
        base = allowed[base_bound.to_s]
        override = allowed[override_bound.to_s]
        base && override && (override & ~base).zero?
      end

      # Assignability is covariant at the outer value position. Mutable
      # containers are invariant in every argument, so Array[Child] cannot be
      # passed as Array[Parent] even when Child <: Parent.
      def subtype?(actual, expected, declarations = {}, seen = [])
        actual = normalize_type(actual)
        expected = normalize_type(expected)
        return false unless known_type?(actual, declarations) && known_type?(expected, declarations)
        return true if actual == expected
        return false if seen.include?([actual, expected])

        actual_node = parse_type(actual)
        expected_node = parse_type(expected)
        return false unless actual_node && expected_node

        if expected_node[:kind] == :nullable
          return true if actual_node[:kind] == :nil
          actual_inner = actual_node[:kind] == :nullable ? actual_node[:inner] : actual_node
          return subtype?(format_type(actual_inner), format_type(expected_node[:inner]), declarations,
            seen + [[actual, expected]])
        end
        return false if actual_node[:kind] == :nullable || actual_node[:kind] == :nil

        if actual_node[:kind] == :generic || expected_node[:kind] == :generic
          return false unless actual_node[:kind] == :generic && expected_node[:kind] == :generic
          return false unless actual_node[:name] == expected_node[:name] && actual_node[:args].length == expected_node[:args].length
          return false unless %w[Array Hash].include?(actual_node[:name])
          return actual_node[:args].zip(expected_node[:args]).all? do |left, right|
            type_identity(format_type(left), declarations, []) == type_identity(format_type(right), declarations, [])
          end
        end

        return false unless actual_node[:kind] == :name && expected_node[:kind] == :name
        current = actual_node[:name]
        visited = seen.dup
        while (definition = declarations[current])
          return false if visited.include?([current, expected_node[:name]])
          visited << [current, expected_node[:name]]
          return false if definition[:kind].to_s == 'newtype'
          base = definition[:base].to_s
          return true if base == expected_node[:name]
          current = base
        end
        false
      rescue ArgumentError
        false
      end

      def parse_type(type)
        text = normalize_type(type)
        return nil if text.empty?
        if text.end_with?('?')
          inner = parse_type(text[0...-1])
          return inner && { kind: :nullable, inner: inner }
        end
        return { kind: :nil } if text == 'nil'
        open = text.index('[')
        if open
          return nil unless text.end_with?(']')
          name = text[0...open]
          return nil unless name.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
          args = split_type_arguments(text[(open + 1)...-1]).map { |item| parse_type(item) }
          return nil if args.empty? || args.any?(&:nil?)
          return { kind: :generic, name: name, args: args }
        end
        return nil unless text.match?(/\A(?:Integer|Bool|String|nil|[A-Z]\w*(?:::[A-Z]\w*)*)\z/)
        { kind: :name, name: text }
      end

      def known_type?(type, declarations = {})
        node = parse_type(type)
        return false unless node
        case node[:kind]
        when :nullable
          known_type?(format_type(node[:inner]), declarations)
        when :generic
          arity = { 'Array' => 1, 'Hash' => 2 }[node[:name]]
          arity && node[:args].length == arity && node[:args].all? { |arg| known_type?(format_type(arg), declarations) }
        when :nil
          true
        else
          %w[Integer Bool String].include?(node[:name]) || declarations.key?(node[:name])
        end
      end

      def split_type_arguments(text)
        items = []
        start = 0
        depth = 0
        text.to_s.each_char.with_index do |char, index|
          depth += 1 if char == '['
          depth -= 1 if char == ']'
          return [] if depth.negative?
          if char == ',' && depth.zero?
            items << text[start...index].strip
            start = index + 1
          end
        end
        return [] unless depth.zero?
        items << text[start..].to_s.strip
        return [] if items.any?(&:empty?)
        items
      end

      def normalize_type(type)
        type.to_s.gsub(/\s+/, '')
      end

      def format_type(node)
        case node[:kind]
        when :nullable then "#{format_type(node[:inner])}?"
        when :generic then "#{node[:name]}[#{node[:args].map { |arg| format_type(arg) }.join(',')}]"
        when :nil then 'nil'
        else node[:name].to_s
        end
      end

      def type_identity(type, declarations, seen)
        text = normalize_type(type)
        return nil if seen.include?(text)
        definition = declarations[text]
        return "newtype:#{text}" if definition&.dig(:kind).to_s == 'newtype'
        # Refinement aliases keep their identity inside invariant containers.
        return "type:#{text}" if definition && definition[:kind].to_s == 'type'
        parsed = parse_type(text)
        return nil unless parsed
        format_type(parsed)
      end

      # Checks runtime values at a trust boundary. Refinements are evaluated
      # only through the restricted IR expression evaluator.
      def value_matches?(type, value, declarations = {}, seen = [])
        text = normalize_type(type)
        return false if seen.include?(text)
        if text.end_with?('?')
          return true if value.nil?
          return value_matches?(text[0...-1], value, declarations, seen + [text])
        end
        return value.nil? if text == 'nil'

        if (definition = declarations[text])
          return false unless value_matches?(definition[:base], value, declarations, seen + [text])
          return true unless definition[:refinement]
          constraints = refinement_constraints(text, '__rv_value', declarations)
          return constraints.all? do |constraint|
            RubyVow::IR::Expression.new(constraint).evaluate('__rv_value' => value) == true
          end
        end

        parsed = parse_type(text)
        return false unless parsed
        return value.is_a?(Integer) if text == 'Integer'
        return value == true || value == false if text == 'Bool'
        # Boundary checks must not dispatch through a value's overridable
        # singleton is_a? method; otherwise an arbitrary object can claim to
        # be a String at a dynamic entry point.
        return Object.instance_method(:is_a?).bind_call(value, String) if text == 'String'
        if parsed[:kind] == :generic
          case parsed[:name]
          when 'Array'
            parsed[:args].length == 1 && value.is_a?(Array) && value.all? do |item|
              value_matches?(format_type(parsed[:args].first), item, declarations, seen + [text])
            end
          when 'Hash'
            parsed[:args].length == 2 && value.is_a?(Hash) && value.all? do |key, item|
              value_matches?(format_type(parsed[:args][0]), key, declarations, seen + [text]) &&
                value_matches?(format_type(parsed[:args][1]), item, declarations, seen + [text])
            end
          else false
          end
        else
          false
        end
      rescue StandardError
        false
      end

      def narrow_nullable(type, variable:, predicate:, branch:)
        environment = narrow_branch({ variable.to_s => type.to_s }, condition: predicate, branch: branch)
        environment.fetch(variable.to_s, type)
      end

      # Narrow only from syntactically recognizable nil checks. Unsupported
      # conditions retain the original environment and cannot create a cast.
      def narrow_branch(environment, condition:, branch:)
        return environment.dup unless environment.is_a?(Hash) && %i[then else].include?(branch)
        parsed = Prism.parse(condition.to_s, scopes: [environment.keys.map(&:to_sym)])
        return environment.dup unless parsed.success? && parsed.value.statements.body.length == 1
        expression = parsed.value.statements.body.first
        return environment.dup unless nil_predicate_node?(expression)
        facts = nil_facts(expression, branch == :then)
        narrowed = environment.transform_keys(&:to_s)
        facts.each do |name, is_nil|
          type = narrowed[name]
          next unless type.to_s.end_with?('?')
          narrowed[name] = is_nil ? 'nil' : type.to_s.delete_suffix('?')
        end
        narrowed
      rescue StandardError
        environment.dup
      end

      def branch_assignable?(environment, condition:, branch:, variable:, actual:, declarations: {})
        narrowed = narrow_branch(environment, condition: condition, branch: branch)
        expected = narrowed[variable.to_s]
        !expected.nil? && compatible?(actual, expected, declarations)
      end

      def infer_expression_type(source, environment, declarations = {})
        return { status: :unknown, message: 'type environment must be a Hash' } unless environment.is_a?(Hash)
        parsed = Prism.parse(source.to_s, scopes: [environment.keys.map { |name| name.to_s.to_sym }])
        return { status: :unknown, message: 'expression does not parse' } unless parsed.success?
        statements = parsed.value.statements.body
        return { status: :unknown, message: 'empty expression' } unless statements.length == 1
        infer_type_node(statements.first, environment.transform_keys(&:to_s), declarations)
      rescue StandardError => error
        { status: :unknown, message: "type analysis failed: #{error.class}" }
      end

      def infer_type_node(node, environment, declarations)
        case node
        when Prism::IntegerNode then known_type_result('Integer')
        when Prism::TrueNode, Prism::FalseNode then known_type_result('Bool')
        when Prism::NilNode then known_type_result('nil')
        when Prism::LocalVariableReadNode
          type = environment[node.name.to_s]
          type ? known_type_result(type.to_s) : { status: :unknown, message: "unknown local #{node.name}" }
        when Prism::ParenthesesNode
          statements = node.body&.body || []
          return { status: :unknown, message: 'parentheses must contain one expression' } unless statements.length == 1
          infer_type_node(statements.first, environment, declarations)
        when Prism::IfNode
          condition = infer_type_node(node.predicate, environment, declarations)
          return condition unless condition[:status] == :known
          return { status: :invalid, message: "conditional guard must be Bool, got #{condition[:type]}" } unless condition[:type] == 'Bool'
          then_environment = narrow_branch(environment, condition: node.predicate.slice, branch: :then)
          else_environment = narrow_branch(environment, condition: node.predicate.slice, branch: :else)
          then_result = infer_statement_type(node.statements, then_environment, declarations)
          else_result = infer_statement_type(node.subsequent, else_environment, declarations)
          return then_result unless then_result[:status] == :known
          return else_result unless else_result[:status] == :known
          joined = join_types(then_result[:type], else_result[:type], declarations)
          joined ? known_type_result(joined) : { status: :unknown, message: 'conditional branches have no supported common type' }
        when Prism::AndNode, Prism::OrNode
          left = infer_type_node(node.left, environment, declarations)
          right = infer_type_node(node.right, environment, declarations)
          return left unless left[:status] == :known
          return right unless right[:status] == :known
          return { status: :invalid, message: 'short-circuit operands must be Bool' } unless left[:type] == 'Bool' && right[:type] == 'Bool'
          known_type_result('Bool')
        when Prism::CallNode
          infer_type_call(node, environment, declarations)
        else
          { status: :unknown, message: "#{node.class} is outside the supported static type subset" }
        end
      end
      private_class_method :infer_type_node

      def infer_type_call(node, environment, declarations)
        if node.safe_navigation?
          return { status: :unknown, message: 'safe-navigation calls are outside the static type subset' }
        end
        if node.name == :! && node.receiver && node.arguments.nil? && node.block.nil?
          operand = infer_type_node(node.receiver, environment, declarations)
          return operand unless operand[:status] == :known
          return { status: :invalid, message: "operator ! requires Bool, got #{operand[:type]}" } unless operand[:type] == 'Bool'
          return known_type_result('Bool')
        end
        if node.name == :-@ && node.receiver && node.arguments.nil? && node.block.nil?
          operand = infer_type_node(node.receiver, environment, declarations)
          return operand unless operand[:status] == :known
          return { status: :invalid, message: "operator - requires non-null Integer, got #{operand[:type]}" } unless operand[:type] == 'Integer'
          return known_type_result('Integer')
        end
        if node.name == :nil? && node.receiver && node.arguments.nil? && node.block.nil?
          receiver = infer_type_node(node.receiver, environment, declarations)
          return receiver unless receiver[:status] == :known
          return known_type_result('Bool')
        end
        if %i[== != < <= > >= + - *].include?(node.name) && node.receiver && node.arguments&.arguments&.length == 1 && node.block.nil?
          left = infer_type_node(node.receiver, environment, declarations)
          right = infer_type_node(node.arguments.arguments.first, environment, declarations)
          return left unless left[:status] == :known
          return right unless right[:status] == :known
          if %i[+ - * < <= > >=].include?(node.name)
            return { status: :invalid, message: "operator #{node.name} requires non-null Integer operands" } unless left[:type] == 'Integer' && right[:type] == 'Integer'
          elsif !equality_compatible?(left[:type], right[:type], declarations)
            return { status: :invalid, message: "operator #{node.name} requires compatible operand types" }
          end
          return known_type_result(%i[< <= > >= == !=].include?(node.name) ? 'Bool' : 'Integer')
        end
        { status: :unknown, message: "call #{node.name} is outside the supported static type subset" }
      end
      private_class_method :infer_type_call

      def equality_compatible?(left, right, declarations)
        return true if compatible?(left, right, declarations) || compatible?(right, left, declarations)
        if left.to_s.end_with?('?')
          return true if compatible?(left.to_s.delete_suffix('?'), right, declarations)
        end
        if right.to_s.end_with?('?')
          return true if compatible?(right.to_s.delete_suffix('?'), left, declarations)
        end
        false
      end
      private_class_method :equality_compatible?

      def infer_statement_type(node, environment, declarations)
        return known_type_result('nil') unless node
        node = node.statements if node.is_a?(Prism::ElseNode)
        statements = node.is_a?(Prism::StatementsNode) ? node.body : [node]
        return known_type_result('nil') if statements.empty?
        return { status: :unknown, message: 'branch has side effects or multiple statements' } unless statements.length == 1
        infer_type_node(statements.first, environment, declarations)
      end
      private_class_method :infer_statement_type

      def known_type_result(type)
        { status: :known, type: type.to_s }
      end
      private_class_method :known_type_result

      def join_types(left, right, declarations)
        return left if left == right
        return "#{right}?" if left == 'nil' && !right.end_with?('?')
        return "#{left}?" if right == 'nil' && !left.end_with?('?')
        return right if compatible?(left, right, declarations)
        return left if compatible?(right, left, declarations)
        nil
      end
      private_class_method :join_types

      def nil_predicate_node?(node)
        return false unless node
        if node.is_a?(Prism::CallNode) && node.name == :! && node.receiver && node.arguments.nil?
          return nil_predicate_node?(node.receiver)
        end
        if node.is_a?(Prism::CallNode) && node.name == :nil? && node.receiver && node.arguments.nil? && node.block.nil? && !node.safe_navigation?
          return !nullable_local_name(node.receiver).nil?
        end
        if node.is_a?(Prism::CallNode) && %i[== !=].include?(node.name) && node.receiver && node.arguments&.arguments&.length == 1
          right = node.arguments.arguments.first
          return true if nullable_local_name(node.receiver) && nil_literal?(right)
          return true if nullable_local_name(right) && nil_literal?(node.receiver)
        end
        if node.is_a?(Prism::AndNode) || node.is_a?(Prism::OrNode)
          return nil_predicate_node?(node.left) && nil_predicate_node?(node.right)
        end
        false
      end
      private_class_method :nil_predicate_node?

      def nil_facts(node, truthy)
        return {} unless node
        if node.is_a?(Prism::CallNode) && node.name == :! && node.receiver && node.arguments.nil?
          return nil_facts(node.receiver, !truthy)
        end
        if node.is_a?(Prism::CallNode) && node.name == :nil? && node.receiver && node.arguments.nil? && node.block.nil?
          name = nullable_local_name(node.receiver)
          return name ? { name => truthy } : {}
        end
        if node.is_a?(Prism::CallNode) && %i[== !=].include?(node.name) && node.receiver && node.arguments&.arguments&.length == 1
          left = nullable_local_name(node.receiver)
          right = node.arguments.arguments.first
          if left && nil_literal?(right)
            return { left => (node.name == :== ? truthy : !truthy) }
          end
          right_name = nullable_local_name(right)
          if right_name && nil_literal?(node.receiver)
            return { right_name => (node.name == :== ? truthy : !truthy) }
          end
        end
        if node.is_a?(Prism::AndNode) || node.is_a?(Prism::OrNode)
          both_required = (node.is_a?(Prism::AndNode) && truthy) || (node.is_a?(Prism::OrNode) && !truthy)
          return {} unless both_required
          left = nil_facts(node.left, truthy)
          right = nil_facts(node.right, truthy)
          return {} if left.any? { |name, is_nil| right.key?(name) && right[name] != is_nil }
          return left.merge(right)
        end
        {}
      end
      private_class_method :nil_facts

      def nullable_local_name(node)
        node.name.to_s if node.is_a?(Prism::LocalVariableReadNode)
      end
      private_class_method :nullable_local_name

      def nil_literal?(node)
        node.is_a?(Prism::NilNode)
      end
      private_class_method :nil_literal?
    end
  end
end
