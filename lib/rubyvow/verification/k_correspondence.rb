# frozen_string_literal: true

require_relative 'prism_bridge'
require_relative '../build'

module RubyVow
  module Verification
    # K correspondence checker for the source subset. Prism nodes are lowered
    # independently into K and IR trees; emitted Ruby is reparsed before Lean
    # checks the value and exception outcome relations.
    class KCorrespondence
      # Parse RubyVow declarations first, then lower the selected, already
      # checked method body to Ruby for the Prism/K/IR correspondence pass.
      # Declarations come only from the parsed source; callers cannot supply a
      # looser record layout or exception set through this entry point.
      def check_frontend(source, target:, path: 'input.rbv', ir_override: nil, lean_timeout_seconds: nil)
        frontend = Frontend::Source.new(path, source).parse
        unless frontend.errors.empty?
          return { status: 'UNKNOWN', obligations: [], errors: frontend.errors.map { |error| error.merge(code: "FRONTEND_#{error[:code]}") }, reason_codes: ['K_FRONTEND_REJECTED'] }
        end
        method = frontend.methods.find { |item| item[:target] == target.to_s }
        return { status: 'UNKNOWN', obligations: [], errors: [{ code: 'K_TARGET_MISSING', message: "Target #{target} is not declared" }], reason_codes: ['K_UNSUPPORTED'] } unless method
        class_name = method[:class_name]
        return { status: 'UNKNOWN', obligations: [], errors: [{ code: 'K_STATIC_REQUIRED', message: 'K frontend lowering currently requires a class static method' }], reason_codes: ['K_UNSUPPORTED'] } unless class_name && method[:singleton]
        class_declarations = source.lines.filter_map do |line|
          match = line.match(/\A\s*class\s+([A-Z]\w*(?:::[A-Z]\w*)*)\b/)
          match && match[1]
        end
        unless class_declarations == [class_name]
          return { status: 'UNKNOWN', obligations: [], errors: [{ code: 'K_SOURCE_CLASS_SCOPE', message: 'K source normalization accepts exactly the target class and rejects extra or competing class declarations' }], reason_codes: ['K_UNSUPPORTED'] }
        end

        # The frontend's method records are useful for declarations and types,
        # but must not be the source of the K term: rebuilding a method from
        # them can silently omit Ruby statements the frontend did not retain.
        # Use the same byte-preserving erasure path as build, then let `check`
        # independently parse and validate the complete class and method AST.
        # This binds K to what build actually emits, including ordinary Ruby
        # statements surrounding RubyVow clauses.
        begin
          ruby, = Build.erase(path, source, File.basename(path.to_s).sub(/\.rbv\z/, '.rb'))
        rescue StandardError => error
          return { status: 'UNKNOWN', obligations: [], errors: [{ code: 'K_BUILD_ERASURE_REJECTED', message: error.message }], reason_codes: ['K_UNSUPPORTED'] }
        end
        ruby = frontend_k_class_source(ruby, class_name, frontend)
        unless ruby
          return { status: 'UNKNOWN', obligations: [], errors: [{ code: 'K_BUILD_ERASURE_SCOPE', message: 'Build output contains competing or noncanonical top-level definitions outside the target class' }], reason_codes: ['K_UNSUPPORTED'] }
        end
        exceptions = method[:clauses].select { |clause| clause[:kind] == 'fails' }.flat_map { |clause| clause[:text].split(',').map(&:strip) }
        builtin_exceptions = %w[ArgumentError TypeError RangeError RuntimeError StandardError NoMethodError ZeroDivisionError]
        missing_exceptions = exceptions - frontend.exceptions.keys - builtin_exceptions
        unless missing_exceptions.empty?
          return { status: 'UNKNOWN', obligations: [], errors: [{ code: 'FRONTEND_UNDECLARED_EXCEPTION', message: "Exception #{missing_exceptions.first} needs a top-level declaration" }], reason_codes: ['K_UNSUPPORTED'] }
        end
        records = frontend.records.to_h { |name, fields| [name, fields.map { |field| field[:name] }] }
        record_field_types = frontend.records.to_h do |name, fields|
          [name, fields.to_h { |field| [field[:name], field[:type]] }]
        end
        parameter_types = method[:params].to_h { |parameter| [parameter[:name], parameter[:type]] }
        result = check(ruby, target: target, parameter_types: parameter_types, ir_override: ir_override,
                       declared_exceptions: exceptions, record_declarations: records, record_field_types: record_field_types,
                       source_rubyv: source, lean_timeout_seconds: lean_timeout_seconds)
        result[:frontend_declarations] = { records: frontend.records, exceptions: frontend.exceptions.keys.sort }
        result
      rescue StandardError => error
        { status: 'UNKNOWN', obligations: [], errors: [{ code: 'K_FRONTEND_LOWERING_FAILED', message: error.message }], reason_codes: ['K_UNSUPPORTED'] }
      end

      # K checks the target class in isolation, but only after independently
      # parsing the complete Build output and accounting for every top-level
      # generated declaration. This keeps Build's canonical record/exception
      # support while rejecting any extra executable statement or class.
      def frontend_k_class_source(ruby, class_name, frontend)
        parsed = Prism.parse(ruby)
        return nil unless parsed.success?
        nodes = parsed.value.statements&.body || []
        classes = nodes.select { |node| node.is_a?(Prism::ClassNode) }
        target = classes.select do |node|
          node.constant_path.is_a?(Prism::ConstantReadNode) && node.constant_path.name.to_s == class_name
        end
        return nil unless target.length == 1

        allowed_records = frontend.records.to_h do |name, fields|
          expected = "#{name} = Data.define(#{fields.map { |field| ":#{field[:name]}" }.join(', ')})"
          [name, expected]
        end
        builtin_exceptions = %w[ArgumentError TypeError RangeError RuntimeError StandardError NoMethodError ZeroDivisionError]
        allowed_exceptions = frontend.exceptions.keys.reject { |name| builtin_exceptions.include?(name) }.to_h do |name|
          [name, "class #{name} < StandardError\nend"]
        end
        nodes.each do |node|
          next if node.equal?(target.first)
          text = node.location.slice.strip
          if node.is_a?(Prism::ConstantWriteNode)
            name = node.name.to_s
            return nil unless allowed_records.delete(name) == text
          elsif node.is_a?(Prism::ClassNode) && node.constant_path.is_a?(Prism::ConstantReadNode)
            name = node.constant_path.name.to_s
            return nil unless allowed_exceptions.delete(name) == text
          else
            return nil
          end
        end
        return nil unless allowed_records.empty? && allowed_exceptions.empty?
        "#{target.first.location.slice}\n"
      rescue StandardError
        nil
      end

      def check(source, target:, parameter_types: {}, ir_override: nil, declared_exceptions: [], record_declarations: {}, record_field_types: {}, source_rubyv: nil, lean_timeout_seconds: nil)
        lean_timeout_seconds, lean_timeout_source = resolve_lean_timeout(lean_timeout_seconds)
        flow = begin
          IR::RubyFlow.from_source(source, target)
        rescue IR::ParseError
          nil
        end
        original = Prism.parse(source)
        raise ArgumentError, 'source Ruby does not parse' unless original.success?
        original_method = find_method(original.value, target.to_s.split(/[.#]/).last)
        @target_class_name = target.to_s.split(/[.#]/).first
        @record_declarations = record_declarations.to_h { |name, fields| [name.to_s, Array(fields).map(&:to_s)] }
        @record_declarations.each do |name, fields|
          raise ArgumentError, "record #{name} is not a simple constant name" unless name.match?(/\A[A-Z]\w*\z/)
          reserved = %w[BasicObject Class Data Exception FalseClass Float Hash Integer Kernel Module NilClass Object Regexp StandardError String Symbol TrueClass]
          raise ArgumentError, "record #{name} conflicts with a Ruby core or target constant" if reserved.include?(name) || name == @target_class_name
          raise ArgumentError, "record #{name} has no fields" if fields.empty?
          raise ArgumentError, "record #{name} has duplicate fields" unless fields.uniq.length == fields.length
          raise ArgumentError, "record #{name} has invalid field names" unless fields.all? { |field| field.match?(/\A[a-z_]\w*\z/) }
        end
        # User supplied Ruby must contain only the selected class and its
        # static methods. Declared records are compiler-owned and receive one
        # canonical immutable Data definition; custom record implementations
        # are outside K and are rejected by the original-source structure check.
        validate_k_class_structure!(original.value, @target_class_name)
        @declared_exceptions = Array(declared_exceptions).map(&:to_s).uniq
        @record_runtime_source = emit_record_runtime(@record_declarations)
        @exception_runtime_source = emit_exception_runtime(@declared_exceptions)
        augmented_source = [@record_runtime_source, @exception_runtime_source, source].reject(&:empty?).join("\n")
        parsed = Prism.parse(augmented_source)
        raise ArgumentError, 'canonical record Ruby does not parse' unless parsed.success?
        method = find_method(parsed.value, original_method.name.to_s)
        @target_name = method.name.to_s
        parameters = method.parameters
        unless parameters.nil? || (parameters.optionals.empty? && parameters.posts.empty? && parameters.rest.nil? &&
                                   parameters.keyword_rest.nil? && parameters.block.nil? &&
                                   !(parameters.requireds.any? && parameters.keywords.any?) &&
                                   parameters.keywords.none? { |keyword| keyword.is_a?(Prism::OptionalKeywordParameterNode) })
          raise ArgumentError, 'target method must use required positional or required keyword parameters only'
        end
        @static_methods = collect_static_methods(parsed.value, @target_class_name)
        @active_method_name = @target_name
        @record_field_types = record_field_types.to_h do |name, fields|
          [name.to_s, fields.to_h { |field, type| [field.to_s, type] }]
        end
        @parameter_record_types = parameter_types.to_h do |name, type|
          [name.to_s, type.to_s]
        end.select { |_name, type| @record_declarations.key?(type) }
        @record_local_types = collect_record_local_types
        @static_stack = []
        @inline_name_counter = 0
        @used_local_names = []
        walk = lambda do |node|
          if node.is_a?(Prism::LocalVariableReadNode) || node.is_a?(Prism::LocalVariableWriteNode)
            @used_local_names << node.name.to_s
          end
          node.child_nodes.compact.each { |child| walk.call(child) } if node.respond_to?(:child_nodes)
        end
        walk.call(parsed.value)
        @used_local_names.uniq!
        @base_local_names = @used_local_names.dup
        reset_inline_names
        source_tree = compile_sequence(method.body, nil)
        reset_inline_names
        ir_tree = compile_ir_sequence(method.body, nil)
        params = if method.parameters
                   method.parameters.requireds.map { |parameter| parameter.name.to_s } +
                     method.parameters.keywords.map { |parameter| parameter.name.to_s }
                 else
                   []
                 end
        source_term = emit_source(source_tree)
        reset_inline_names if ir_override
        target_ir_tree = ir_override ? [:expr, ir_override_tree(ir_override, params: params)] : ir_tree
        environment_types = params.to_h { |name| [name, k_type(parameter_types.fetch(name, 'Integer'))] }
        source_type = infer_source_type(source_tree, environment_types)
        artifact_type = infer_ir_type(target_ir_tree, environment_types)
        raise ArgumentError, 'source and emitted Ruby artifact have incompatible K types' unless compatible_k_types?(source_type, artifact_type)
        target_term = emit_ir_ast(target_ir_tree)
        keyword_parameters = method.parameters && method.parameters.keywords.any?
        emitted_parameters = params.map { |name| keyword_parameters ? "#{name}:" : name }.join(', ')
        emitted_method = "  def self.#{@target_name}(#{emitted_parameters})\n    #{emit_ruby_ast(target_ir_tree)}\n  end"
        emitted_class = "class #{@target_class_name}\n#{emitted_method}\nend"
        emitted_ruby = [@record_runtime_source, @exception_runtime_source, emitted_class].reject(&:empty?).join("\n") + "\n"
        reparsed_ruby = Prism.parse(emitted_ruby)
        raise ArgumentError, 'emitted Ruby does not reparse' unless reparsed_ruby.success?
        reparsed_method = find_method(reparsed_ruby.value, @target_name)
        raise ArgumentError, 'reparsed emitted method is not the target class singleton method' unless
          method_in_class?(reparsed_ruby.value, reparsed_method, @target_class_name, singleton: true)
        reparsed_ir_tree = compile_ir_sequence(reparsed_method.body, nil)
        raise ArgumentError, 'reparsed emitted Ruby differs from selected IR artifact' unless reparsed_ir_tree == target_ir_tree
        raise ArgumentError, 'independent IR lowering differs from emitted Ruby artifact' if ir_override.nil? && reparsed_ir_tree != ir_tree
        types = params.to_h { |name| [name, parameter_types.fetch(name, 'Integer')] }
        # The proof is emitted from the IR recovered from the exact Ruby
        # artifact above, after checking it equals the independently lowered IR.
        # This binds the theorem input to the generated bytes that were parsed.
        finite_boolean_equivalence = ir_override && params.length <= 8 && types.values.all? { |type| type == 'Bool' }
        lean_source = if finite_boolean_equivalence
                        boolean_equivalence_proof(source_tree, reparsed_ir_tree, params)
                      else
                        source_semantics_proof(source_tree, reparsed_ir_tree)
                      end
        lean = Lean.new.check(lean_source, timeout_seconds: lean_timeout_seconds)
        if lean[:valid]
          emitted_target = { class_name: @target_class_name, method_name: @target_name, singleton: true,
                             parameters: params,
                             parameter_kind: params.empty? ? 'none' : (keyword_parameters ? 'keywords' : 'positional') }
          node_certificate = begin
            PrismBridge.rows_for(PrismBridge.selected_body(augmented_source, emitted_target),
              record_declarations: @record_declarations, declared_exceptions: @declared_exceptions,
              parameter_types: types)
          rescue StandardError => error
            { rows: nil, error: error.message }
          end
          node_rows = node_certificate.is_a?(Array) ? node_certificate : node_certificate[:rows]
          node_error = node_certificate.is_a?(Hash) ? node_certificate[:error] : nil
          coverage_certificate = node_rows && PrismBridge.coverage_certificate_for(source_ruby: augmented_source,
            emitted_ruby: emitted_ruby, target: emitted_target, rows: node_rows, source_rubyv: source_rubyv,
            record_declarations: @record_declarations, declared_exceptions: @declared_exceptions,
            parameter_types: types)
          assumptions = ['Prism-to-K and K-to-Lean encoders preserve source semantics', 'method inputs inhabit the declared K types']
          trusted_components = ['Prism parser', 'RubyVow source/IR lowering', 'Lean kernel', 'CRuby parser and runtime']
          unless @record_declarations.empty?
            assumptions << 'declared records are generated as ordered immutable CRuby Data.define classes'
            trusted_components << 'CRuby Data.define ordered immutable record semantics'
          end
          unless @exception_runtime_source.empty?
            assumptions << 'declared custom exceptions use canonical StandardError subclasses'
            trusted_components << 'CRuby StandardError hierarchy and generated exception declarations'
          end
          obligation = { id: "#{target}:k_correspondence", claim: 'K, IR, and reparsed erased Ruby have equal value and exception outcomes with no extra exit',
                         status: 'CONDITIONAL', scope: 'K primitive translated IR', backend: 'lean', assurance: 'kernel_checked_generated_model',
                         assumptions: assumptions, trusted_components: trusted_components,
                         evidence: { lean_source: lean_source, lean_output: lean[:output], lean_valid: true,
                                     used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || {},
                                     source_term: source_term, ir_term: target_term,
                                     source_k_tree: source_tree,
                                     translation_source_ruby: augmented_source,
                                     translation_source_ruby_digest: Digest::SHA256.hexdigest(augmented_source),
                                     translation_node_certificate: node_rows,
                                     translation_node_certificate_digest: node_rows && Digest::SHA256.hexdigest(JSON.generate(node_rows)),
                                     translation_coverage_certificate: coverage_certificate,
                                     translation_coverage_certificate_digest: coverage_certificate && Digest::SHA256.hexdigest(JSON.generate(coverage_certificate)),
                                     source_rubyv: source_rubyv,
                                     source_rubyv_digest: source_rubyv && Digest::SHA256.hexdigest(source_rubyv),
                                     translation_node_certificate_error: node_error,
                                     translation_node_certificate_status: node_rows ? 'SOURCE_DERIVED_UNREPLAYED' : 'UNAVAILABLE',
                                     source_body_digest: digest_prism_body(method.body), source_k_ast_digest: Digest::SHA256.hexdigest(JSON.generate(source_tree)),
                                     reparsed_ir_term: emit_ir_ast(reparsed_ir_tree), reparsed_ir_tree: reparsed_ir_tree,
                                     reparsed_ir_digest: Digest::SHA256.hexdigest(JSON.generate(reparsed_ir_tree)),
                                     emitted_body_digest: digest_prism_body(reparsed_method.body),
                                     emitted_ruby: emitted_ruby, emitted_ruby_digest: Digest::SHA256.hexdigest(emitted_ruby), reparsed_artifact_digest: Digest::SHA256.hexdigest(emitted_ruby), emitted_ruby_reparsed: true,
                                     emitted_target: emitted_target,
                                     record_declarations: @record_declarations, record_field_types: @record_field_types,
                                     parameter_types: types,
                                     record_runtime: @record_runtime_source,
                                     record_runtime_digest: Digest::SHA256.hexdigest(@record_runtime_source),
                                     record_runtime_model: @record_declarations.empty? ? nil : 'CRuby Data.define ordered immutable fields',
                                     exception_runtime: @exception_runtime_source,
                                     exception_runtime_digest: Digest::SHA256.hexdigest(@exception_runtime_source),
                                     exception_runtime_model: @exception_runtime_source.empty? ? nil : 'canonical StandardError subclasses',
                                     environment_types: environment_types.transform_values(&:to_s), source_k_type: source_type.to_s, artifact_k_type: artifact_type.to_s,
                                     lean_timeout_seconds: lean_timeout_seconds, lean_timeout_source: lean_timeout_source,
                                     declared_exceptions: @declared_exceptions },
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

      def resolve_lean_timeout(explicit)
        if explicit.nil?
          return [90, 'default'] unless ENV.key?('RUBYVOW_LEAN_TIMEOUT_SECONDS')

          raw = ENV.fetch('RUBYVOW_LEAN_TIMEOUT_SECONDS')
          raise ArgumentError, 'Lean environment timeout must be an integer between 90 and 600 seconds' unless raw.match?(/\A\d+\z/)

          timeout = Integer(raw, 10)
          raise ArgumentError, 'Lean environment timeout must be between 90 and 600 seconds' unless timeout.between?(90, 600)

          [timeout, 'environment']
        else
          raw = explicit.to_s
          raise ArgumentError, 'Lean timeout must be an integer between 1 and 600 seconds' unless raw.match?(/\A\d+\z/)

          timeout = Integer(raw, 10)
          raise ArgumentError, 'Lean timeout must be between 1 and 600 seconds' unless timeout.between?(1, 600)

          [timeout, 'explicit']
        end
      end

      # Bind the certificate to the exact body slices obtained from the
      # original and reparsed Prism trees. The tree digests separately bind
      # the normalized source K term and the independently recovered IR term.
      def digest_prism_body(body)
        Digest::SHA256.hexdigest(body&.location&.slice.to_s.b)
      end

      def k_type(type)
        name = type.to_s
        return :integer if name == 'Integer'
        return :boolean if name == 'Bool'
        return :nullable_integer if %w[NilableInteger Integer?].include?(name)
        return [:record, name] if @record_declarations&.key?(name)
        raise ArgumentError, "type #{name} is outside the K primitive type set"
      end

      def compatible_k_types?(left, right)
        return true if left == right || left == :never || right == :never || left == :unknown || right == :unknown
        left == :nullable_integer && %i[integer nil].include?(right) || right == :nullable_integer && %i[integer nil].include?(left)
      end

      def join_k_types(left, right)
        return right if left == :never
        return left if right == :never
        return left if left == right
        :unknown
      end

      def infer_source_type(node, environment)
        infer_k_type(node, environment, :source)
      end

      def infer_ir_type(node, environment)
        infer_k_type(node, environment, :ir)
      end

      def infer_k_type(node, environment, mode)
        tag = node[0]
        if tag == :expr
          return infer_k_type(node[1], environment, mode)
        elsif tag == :let || tag == :inline
          value_type = infer_k_type(node[2], environment, mode)
          nested = environment.merge(node[1] => value_type)
          return infer_k_type(node[3], nested, mode)
        elsif tag == :ite || tag == :branch
          condition_type = infer_k_type(node[1], environment, mode)
          raise ArgumentError, "branch condition has unsupported K type #{condition_type}" if condition_type == :unknown
          yes_environment = refine_k_environment(node[1], environment, true)
          no_environment = refine_k_environment(node[1], environment, false)
          yes_type = infer_k_type(node[2], yes_environment, mode)
          no_type = infer_k_type(node[3], no_environment, mode)
          return join_k_types(yes_type, no_type)
        end

        case tag
        when :int, :integer then :integer
        when :bool, :boolean then :boolean
        when :nil then :nil
        when :var, :variable
          environment.fetch(node[1]) { raise ArgumentError, "K variable #{node[1]} has no declared input or local type" }
        when :raise then :never
        when :record
          name, fields, values = node[1], node[2], node[3]
          declaration = @record_field_types[name.to_s] || {}
          fields.each_with_index do |field, index|
            expected = declaration.key?(field.to_s) ? k_type(declaration.fetch(field.to_s)) : :unknown
            actual = infer_k_type(values[index], environment, mode)
            unless compatible_k_types?(expected, actual)
              raise ArgumentError, "record #{name}.#{field} expects #{expected}, got #{actual}"
            end
          end
          [:record, name.to_s]
        when :field
          record_type = infer_k_type(node[3], environment, mode)
          return :unknown unless record_type.is_a?(Array) && record_type.first == :record
          field_name = node[1].to_s
          declared = @record_field_types.dig(record_type.last, field_name)
          declared ? k_type(declared) : :unknown
        when :pair
          [:pair, infer_k_type(node[1], environment, mode), infer_k_type(node[2], environment, mode)]
        when :first
          pair = infer_k_type(node[1], environment, mode)
          pair.is_a?(Array) && pair.first == :pair ? pair[1] : :unknown
        when :second
          pair = infer_k_type(node[1], environment, mode)
          pair.is_a?(Array) && pair.first == :pair ? pair[2] : :unknown
        when :unary
          value_type = infer_k_type(node[2], environment, mode)
          if node[1] == '!'
            :boolean
          elsif node[1] == '-'
            raise ArgumentError, "unary minus requires Integer, got #{value_type}" unless value_type == :integer
            :integer
          else
            raise ArgumentError, "unsupported K unary operator #{node[1]}"
          end
        when :binary
          operator = node[1]
          left = infer_k_type(node[2], environment, mode)
          right_environment = if operator == '&&'
                                refine_k_environment(node[2], environment, true)
                              elsif operator == '||'
                                refine_k_environment(node[2], environment, false)
                              else
                                environment
                              end
          right = infer_k_type(node[3], right_environment, mode)
          if %w[+ - *].include?(operator)
            raise ArgumentError, "operator #{operator} requires Integer operands, got #{left} and #{right}" unless left == :integer && right == :integer
            :integer
          elsif %w[< <= > >=].include?(operator)
            raise ArgumentError, "comparison #{operator} requires Integer operands, got #{left} and #{right}" unless left == :integer && right == :integer
            :boolean
          elsif %w[== !=].include?(operator)
            :boolean
          elsif %w[&& ||].include?(operator)
            join_k_types(left, right)
          else
            raise ArgumentError, "unsupported K binary operator #{operator}"
          end
        when :andThen
          left = infer_k_type(node[1], environment, mode)
          right = infer_k_type(node[2], refine_k_environment(node[1], environment, true), mode)
          join_k_types(left, right)
        when :orElse
          left = infer_k_type(node[1], environment, mode)
          right = infer_k_type(node[2], refine_k_environment(node[1], environment, false), mode)
          join_k_types(left, right)
        when :call
          :unknown
        else
          raise ArgumentError, "K type inference unsupported for #{tag}"
        end
      end

      def refine_k_environment(expression, environment, truthy)
        tag = expression[0]
        if %i[var variable].include?(tag)
          name = expression[1]
          type = environment[name]
          if type == :nullable_integer
            return environment.merge(name => (truthy ? :integer : :nil))
          end
          return environment
        end
        if tag == :binary && %w[== !=].include?(expression[1])
          left, right = expression[2], expression[3]
          variable = if %i[var variable].include?(left[0]) && right[0] == :nil
                       left
                     elsif %i[var variable].include?(right[0]) && left[0] == :nil
                       right
                     end
          if variable
            non_nil = expression[1] == '!=' ? truthy : !truthy
            return environment.merge(variable[1] => (non_nil ? :integer : :nil)) if environment[variable[1]] == :nullable_integer
          end
        end
        if tag == :andThen || tag == :binary && expression[1] == '&&'
          return refine_k_environment(expression[2], refine_k_environment(expression[1], environment, true), true) if truthy
        elsif tag == :orElse || tag == :binary && expression[1] == '||'
          return refine_k_environment(expression[2], refine_k_environment(expression[1], environment, false), false) unless truthy
        end
        environment
      end

      # Rebuild only frontend-recognized methods from the bodies that the
      # frontend parsed. This avoids editing source lines by keyword, which
      # could accidentally erase a string or heredoc whose contents resemble
      # a declaration or contract clause.
      def erase_frontend_syntax(methods, class_name)
        selected = methods.select { |method| method[:class_name] == class_name && method[:singleton] }
        raise ArgumentError, 'K frontend has no static methods for target class' if selected.empty?
        raise ArgumentError, 'K frontend methods must have unique names' unless selected.map { |method| method[:name] }.uniq.length == selected.length

        definitions = selected.map do |method|
          params = method[:params].map { |parameter| parameter[:name] }.join(', ')
          "  def self.#{method[:name]}(#{params})\n    #{method.fetch(:body)}\n  end"
        end
        "class #{class_name}\n#{definitions.join("\n")}\nend\n"
      end

      def method_in_class?(root, method, class_name, singleton:)
        classes = (root.statements&.body || []).select do |node|
          node.is_a?(Prism::ClassNode) && node.constant_path.is_a?(Prism::ConstantReadNode) && node.constant_path.name.to_s == class_name
        end
        return false unless classes.length == 1
        body = classes.first.body&.body || []
        return false unless body.include?(method)
        method.respond_to?(:receiver) && (method.receiver.is_a?(Prism::SelfNode) == singleton)
      end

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

      def validate_k_class_structure!(root, class_name)
        top_level = root.statements&.body || []
        classes = top_level.select { |node| node.is_a?(Prism::ClassNode) }
        raise ArgumentError, 'K source must contain only one top-level target class' unless top_level.length == 1 && classes.length == 1
        klass = classes.first
        unless klass.constant_path.is_a?(Prism::ConstantReadNode) && klass.constant_path.name.to_s == class_name && klass.superclass.nil?
          raise ArgumentError, 'K source target class must be a plain, unmodified class declaration'
        end
        definitions = klass.body&.body || []
        unless definitions.all? { |node| node.is_a?(Prism::DefNode) && node.receiver.is_a?(Prism::SelfNode) }
          raise ArgumentError, 'K target class may contain only static method definitions'
        end
      end

      def emit_record_runtime(records)
        return '' if records.empty?
        raise ArgumentError, 'CRuby Data.define is unavailable for immutable K records' unless defined?(Data) && Data.respond_to?(:define)
        records.sort_by { |name, _fields| name }.map do |name, fields|
          "#{name} = Data.define(#{fields.map { |field| ":#{field}" }.join(', ')})"
        end.join("\n")
      end

      def emit_exception_runtime(exceptions)
        builtins = %w[ArgumentError TypeError RangeError RuntimeError StandardError NoMethodError ZeroDivisionError]
        custom = exceptions.map(&:to_s).uniq.sort - builtins
        invalid = custom.find { |name| !name.match?(/\A[A-Z]\w*\z/) || name == @target_class_name }
        raise ArgumentError, "custom exception #{invalid.inspect} is outside the simple declared-exception runtime subset" if invalid
        custom.map { |name| "class #{name} < StandardError\nend" }.join("\n")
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

      def ir_override_tree(text, params: [])
        wrapped = "def __rubyvow_override(#{params.join(', ')})\n#{text}\nend"
        parsed = Prism.parse(wrapped)
        raise ArgumentError, 'IR override is not one Ruby expression' unless parsed.success?
        method = find_method(parsed.value, '__rubyvow_override')
        body = method.body
        expressions = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
        raise ArgumentError, 'IR override is not one Ruby expression' unless expressions.length == 1
        ir_expr(expressions.first)
      end

      def fresh_inline_name(name)
        loop do
          @inline_name_counter += 1
          candidate = "__rubyvow_inline_#{@inline_name_counter}_#{name}"
          next if @used_local_names.include?(candidate)
          @used_local_names << candidate
          return candidate
        end
      end

      def same_class_static_receiver?(receiver)
        receiver.nil? || receiver.is_a?(Prism::SelfNode) ||
          (receiver.is_a?(Prism::ConstantReadNode) && receiver.name.to_s == @target_class_name)
      end

      def collect_record_local_types
        @static_methods.each_with_object({}) do |(method_name, method), result|
          facts = Hash.new { |hash, name| hash[name] = [] }
          walk = lambda do |node|
            if node.is_a?(Prism::LocalVariableWriteNode)
              value = unwrap_parentheses(node.value)
              fact = if value.is_a?(Prism::CallNode) && value.name == :new && value.receiver.is_a?(Prism::ConstantReadNode)
                       [:record, value.receiver.name.to_s]
                     elsif value.is_a?(Prism::LocalVariableReadNode)
                       [:alias, value.name.to_s]
                     else
                       :unknown
                     end
              facts[node.name.to_s] << fact
            end
            node.child_nodes.compact.each { |child| walk.call(child) } if node.respond_to?(:child_nodes)
          end
          walk.call(method.body)
          resolve = lambda do |local, seen|
            next nil if seen.include?(local)
            candidates = facts[local]
            next nil if candidates.empty? || candidates.include?(:unknown)
            resolved = candidates.map do |candidate|
              if candidate.is_a?(Array) && candidate.first == :record
                candidate.last
              elsif candidate.is_a?(Array) && candidate.first == :alias
                resolve.call(candidate.last, seen + [local])
              end
            end
            next nil if resolved.any?(&:nil?) || resolved.uniq.length != 1
            resolved.first
          end
          facts.each do |name, candidates|
            next if candidates.empty?
            record_name = resolve.call(name, [])
            next unless record_name && @record_declarations.key?(record_name)
            result[[method_name, name]] = record_name
          end
        end
      end

      def static_method_return_record(name, seen = [])
        return nil if seen.include?(name)
        method = @static_methods[name]
        return nil unless method
        body = method.body
        body = body.body.last if body.is_a?(Prism::StatementsNode)
        body = body.arguments&.arguments&.first if body.is_a?(Prism::ReturnNode)
        return nil unless body
        record_result_type(body, name, seen + [name])
      end

      def record_result_type(node, method_name, seen)
        value = unwrap_parentheses(node)
        if value.is_a?(Prism::ReturnNode)
          argument = value.arguments&.arguments&.first
          return argument && record_result_type(argument, method_name, seen)
        elsif value.is_a?(Prism::CallNode) && value.name == :new && value.receiver.is_a?(Prism::ConstantReadNode)
          name = value.receiver.name.to_s
          return name if @record_declarations.key?(name)
        elsif value.is_a?(Prism::LocalVariableReadNode)
          return @record_local_types[[method_name, value.name.to_s]] || @parameter_record_types[value.name.to_s]
        elsif value.is_a?(Prism::IfNode)
          yes = value.statements&.body&.last
          following = value.subsequent
          no = if following.is_a?(Prism::ElseNode)
                 following.statements&.body&.last
               elsif following.is_a?(Prism::IfNode)
                 following
               end
          return nil unless yes && no
          yes_type = record_result_type(yes, method_name, seen)
          no_type = record_result_type(no, method_name, seen)
          return yes_type if yes_type && yes_type == no_type
        elsif value.is_a?(Prism::CallNode) && same_class_static_receiver?(value.receiver)
          return static_method_return_record(value.name.to_s, seen)
        elsif value.is_a?(Prism::StatementsNode)
          last = value.body.last
          return last && record_result_type(last, method_name, seen)
        elsif value.is_a?(Prism::BeginNode)
          return record_result_type(value.statements, method_name, seen)
        end
        nil
      end

      def reset_inline_names
        @inline_name_counter = 0
        @used_local_names = @base_local_names.dup
      end

      def inline_static_call(name, argument_nodes, mode, renames = {})
        method = @static_methods[name]
        raise ArgumentError, "call #{name} is not a same-class static method" unless method
        raise ArgumentError, "recursive static call #{name} is unsupported" if @static_stack.include?(name)
        parameters = method.parameters
        unless parameters.nil? || (parameters.optionals.empty? && parameters.posts.empty? && parameters.rest.nil? &&
                                   parameters.keyword_rest.nil? && parameters.block.nil? &&
                                   !(parameters.requireds.any? && parameters.keywords.any?) &&
                                   parameters.keywords.none? { |keyword| keyword.is_a?(Prism::OptionalKeywordParameterNode) })
          raise ArgumentError, "static helper #{name} must use required positional or required keyword parameters only"
        end
        requireds = parameters ? parameters.requireds + parameters.keywords : []
        keyword_only = parameters && parameters.keywords.any?
        argument_nodes = normalize_static_call_arguments(argument_nodes, requireds, keyword_only: keyword_only)
        raise ArgumentError, "static helper #{name} arity mismatch" unless argument_nodes.length == requireds.length
        raise ArgumentError, "static helper #{name} must have a body" unless method.body
        @static_stack << name
        previous_scope = @active_method_name
        begin
          # Ruby evaluates every call argument in the caller environment before
          # entering the helper. Fresh alpha names prevent a helper formal from
          # capturing a same-named caller variable in a later argument.
          arguments = argument_nodes.map { |argument_node| mode == :source ? source_expr(argument_node, renames) : ir_expr(argument_node, renames) }
          argument_record_types = requireds.each_with_index.to_h do |parameter, index|
            [parameter.name.to_s, record_result_type(argument_nodes.fetch(index), previous_scope, [])]
          end
          helper_locals = []
          collect = lambda do |node|
            if node.is_a?(Prism::LocalVariableReadNode) || node.is_a?(Prism::LocalVariableWriteNode)
              helper_locals << node.name.to_s
            end
            node.child_nodes.compact.each { |child| collect.call(child) } if node.respond_to?(:child_nodes)
          end
          collect.call(method.body)
          alpha = helper_locals.uniq.to_h { |local| [local, fresh_inline_name(local)] }
          requireds.each { |parameter| alpha[parameter.name.to_s] ||= fresh_inline_name(parameter.name.to_s) }
          alpha.each do |local, renamed|
            record_name = @record_local_types[[name, local]]
            @record_local_types[[@target_name, renamed]] = record_name if record_name
          end
          requireds.each do |parameter|
            record_name = argument_record_types[parameter.name.to_s]
            @parameter_record_types[alpha.fetch(parameter.name.to_s)] = record_name if record_name
          end
          helper_renames = renames.merge(alpha)
          @active_method_name = name
          body = if mode == :source
                   control_as_expr(compile_sequence(method.body, nil, helper_renames))
                 else
                   control_as_expr(compile_ir_sequence(method.body, nil, helper_renames))
                 end
          requireds.each_with_index.to_a.reverse_each do |(parameter, index)|
            body = [:inline, alpha.fetch(parameter.name.to_s), arguments.fetch(index), body]
          end
          body
        ensure
          @active_method_name = previous_scope
          @static_stack.pop
        end
      end

      def normalize_static_call_arguments(argument_nodes, requireds, keyword_only:)
        keyword_call = argument_nodes.length == 1 && argument_nodes.first.is_a?(Prism::KeywordHashNode)
        raise ArgumentError, 'static keyword helper requires keyword-labeled arguments' if keyword_only && !keyword_call && !requireds.empty?
        raise ArgumentError, 'static positional helper does not accept keyword arguments' if !keyword_only && keyword_call
        return argument_nodes unless keyword_call
        associations = argument_nodes.first.elements
        return argument_nodes unless associations.all? { |element| element.is_a?(Prism::AssocNode) && element.key.is_a?(Prism::SymbolNode) }
        labels = associations.map { |element| element.key.value.to_s }
        expected = requireds.map { |parameter| parameter.name.to_s }
        raise ArgumentError, 'static keyword call labels do not match declared parameter order' unless labels == expected
        associations.map(&:value)
      end

      def compile_sequence(node, continuation, renames = {})
        nodes = node.is_a?(Prism::StatementsNode) ? node.body : [node].compact
        return continuation || [:expr, [:nil]] if nodes.empty?
        result = continuation
        nodes.reverse_each do |statement|
          result = case statement
                   when Prism::ReturnNode
                     args = statement.arguments&.arguments || []
                     raise ArgumentError, 'multi-value return is outside the K subset' if args.length > 1
                     [:expr, args.empty? ? [:nil] : source_expr(args.first, renames)]
                   when Prism::IfNode
                     yes = compile_sequence(statement.statements, result, renames)
                     following = statement.subsequent
                     no = if following.is_a?(Prism::ElseNode)
                            compile_sequence(following.statements, result, renames)
                          elsif following.is_a?(Prism::IfNode)
                            compile_sequence(following, result, renames)
                          else
                            result || [:expr, [:nil]]
                          end
                     [:ite, source_expr(statement.predicate, renames), yes, no]
                   when Prism::LocalVariableWriteNode
                     value = source_expr(statement.value, renames)
                     name = renames.fetch(statement.name.to_s, statement.name.to_s)
                     result ? [:let, name, value, result] : [:expr, value]
                   else
                     raise ArgumentError, "discarded K statement unsupported: #{statement.class}" if result
                     [:expr, source_expr(statement, renames)]
                   end
        end
        result
      end

      def compile_ir_sequence(node, continuation, renames = {})
        nodes = node.is_a?(Prism::StatementsNode) ? node.body : [node].compact
        return continuation || [:expr, [:nil]] if nodes.empty?
        result = continuation
        nodes.reverse_each do |statement|
          result = case statement
                   when Prism::ReturnNode
                     args = statement.arguments&.arguments || []
                     raise ArgumentError, 'multi-value return is outside the K subset' if args.length > 1
                     [:expr, args.empty? ? [:nil] : ir_expr(args.first, renames)]
                   when Prism::IfNode
                     following = statement.subsequent
                     no = if following.is_a?(Prism::ElseNode)
                            compile_ir_sequence(following.statements, result, renames)
                          elsif following.is_a?(Prism::IfNode)
                            compile_ir_sequence(following, result, renames)
                          else
                            result || [:expr, [:nil]]
                          end
                     [:ite, ir_expr(statement.predicate, renames), compile_ir_sequence(statement.statements, result, renames), no]
                   when Prism::LocalVariableWriteNode
                     value = ir_expr(statement.value, renames)
                     name = renames.fetch(statement.name.to_s, statement.name.to_s)
                     result ? [:let, name, value, result] : [:expr, value]
                   when Prism::BeginNode
                     compile_ir_sequence(statement.statements, result, renames)
                   else
                     raise ArgumentError, "discarded K statement unsupported: #{statement.class}" if result
                     [:expr, ir_expr(statement, renames)]
                   end
        end
        result
      end

      def source_expr(node, renames = {})
        case node
        when Prism::ParenthesesNode
          body = node.body
          expressions = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
          raise ArgumentError, 'parentheses must contain one expression' unless expressions.length == 1
          source_expr(expressions.first, renames)
        when Prism::IntegerNode then [:int, node.value]
        when Prism::TrueNode then [:bool, true]
        when Prism::FalseNode then [:bool, false]
        when Prism::NilNode then [:nil]
        when Prism::LocalVariableReadNode then [:var, renames.fetch(node.name.to_s, node.name.to_s)]
        when Prism::AndNode then [:binary, '&&', source_expr(node.left, renames), source_expr(node.right, renames)]
        when Prism::OrNode then [:binary, '||', source_expr(node.left, renames), source_expr(node.right, renames)]
        when Prism::IfNode then control_as_expr(compile_sequence(node, nil, renames))
        when Prism::CallNode
          name = node.name.to_s
          if node.receiver.nil? && name == 'raise'
            raise ArgumentError, 'K raise primitive is shadowed by a target-class method' if @static_methods.key?('raise')
            raise ArgumentError, 'raise requires exactly one declared exception constant' unless node.arguments&.arguments&.length == 1
            exception = node.arguments.arguments.first
            exception_name = exception&.respond_to?(:name) ? exception.name.to_s : exception&.location&.slice
            raise ArgumentError, 'raise requires a declared exception constant' unless exception_name&.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
            raise ArgumentError, "undeclared exception #{exception_name}" unless @declared_exceptions.include?(exception_name)
            return [:raise, exception_name]
          end
          if node.receiver.is_a?(Prism::ConstantReadNode) && name == 'new'
            args = node.arguments&.arguments || []
            record_name = node.receiver.name.to_s
            fields = @record_declarations[record_name]
            raise ArgumentError, "record #{record_name} is not declared" unless fields
            raise ArgumentError, "record #{record_name} must declare at least one field" if fields.empty?
            raise ArgumentError, "record #{record_name} constructor arity mismatch" unless args.length == fields.length
            return [:record, record_name, fields, args.map { |arg| source_expr(arg, renames) }]
          end
          if node.receiver && node.arguments.nil?
            record_value = unwrap_parentheses(node.receiver)
            record_name = record_value.is_a?(Prism::CallNode) && record_value.name == :new ? record_value.receiver&.name&.to_s : nil
            record_name ||= @record_local_types[[@active_method_name, record_value.name.to_s]] if record_value.is_a?(Prism::LocalVariableReadNode)
            if record_value.is_a?(Prism::LocalVariableReadNode)
              parameter_name = renames.fetch(record_value.name.to_s, record_value.name.to_s)
              record_name ||= @parameter_record_types[parameter_name]
            end
            record_name ||= static_method_return_record(record_value.name.to_s) if record_value.is_a?(Prism::CallNode) && same_class_static_receiver?(record_value.receiver)
            record_name ||= record_result_type(record_value, @active_method_name, []) if record_value.is_a?(Prism::BeginNode)
            fields = @record_declarations[record_name] if record_name
            index = fields&.index(name)
            return field_projection(source_expr(node.receiver, renames), name, index) if index
          end
          if same_class_static_receiver?(node.receiver) && @static_methods.key?(name)
            return inline_static_call(name, node.arguments&.arguments || [], :source, renames)
          end
          if node.receiver && node.arguments.nil? && %w[! - -@].include?(name)
            [:unary, name == '-@' ? '-' : name, source_expr(node.receiver, renames)]
          elsif node.receiver && node.arguments&.arguments&.length == 1 && %w[+ - * == != < <= > >=].include?(name)
            [:binary, name, source_expr(node.receiver, renames), source_expr(node.arguments.arguments.first, renames)]
          else
            raise ArgumentError, "method call #{name} is outside the K primitive slice"
          end
        else
          raise ArgumentError, "K expression unsupported: #{node.class}"
        end
      end

      def ir_expr(node, renames = {})
        case node
        when Prism::ParenthesesNode
          body = node.body
          expressions = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
          raise ArgumentError, 'parentheses must contain one expression' unless expressions.length == 1
          ir_expr(expressions.first, renames)
        when Prism::IntegerNode then [:integer, node.value]
        when Prism::TrueNode then [:boolean, true]
        when Prism::FalseNode then [:boolean, false]
        when Prism::NilNode then [:nil]
        when Prism::LocalVariableReadNode then [:variable, renames.fetch(node.name.to_s, node.name.to_s)]
        when Prism::AndNode then [:andThen, ir_expr(node.left, renames), ir_expr(node.right, renames)]
        when Prism::OrNode then [:orElse, ir_expr(node.left, renames), ir_expr(node.right, renames)]
        when Prism::BeginNode
          body = compile_ir_sequence(node.statements, nil, renames)
          control_as_expr(body)
        when Prism::IfNode
          control_as_expr(compile_ir_sequence(node, nil, renames))
        when Prism::CallNode
          name = node.name.to_s
          if node.receiver.nil? && name == 'raise'
            raise ArgumentError, 'K raise primitive is shadowed by a target-class method' if @static_methods.key?('raise')
            raise ArgumentError, 'raise requires exactly one declared exception constant' unless node.arguments&.arguments&.length == 1
            exception = node.arguments.arguments.first
            exception_name = exception&.respond_to?(:name) ? exception.name.to_s : exception&.location&.slice
            raise ArgumentError, 'raise requires a declared exception constant' unless exception_name&.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)
            raise ArgumentError, "undeclared exception #{exception_name}" unless @declared_exceptions.include?(exception_name)
            [:raise, exception_name]
          elsif node.receiver.is_a?(Prism::ConstantReadNode) && name == 'new'
            args = node.arguments&.arguments || []
            record_name = node.receiver.name.to_s
            fields = @record_declarations[record_name]
            raise ArgumentError, "record #{record_name} is not declared" unless fields
            raise ArgumentError, "record #{record_name} must declare at least one field" if fields.empty?
            raise ArgumentError, "record #{record_name} constructor arity mismatch" unless args.length == fields.length
            [:record, record_name, fields, args.map { |arg| ir_expr(arg, renames) }]
          elsif node.receiver && node.arguments.nil? && unwrap_parentheses(node.receiver).is_a?(Prism::CallNode) && unwrap_parentheses(node.receiver).name == :new
            record_value = unwrap_parentheses(node.receiver)
            record_name = record_value.receiver&.name&.to_s
            fields = @record_declarations[record_name] if record_name
            index = fields&.index(name)
            index ? field_projection(ir_expr(node.receiver, renames), name, index) : (raise ArgumentError, "record field #{name} is undeclared")
          elsif node.receiver && node.arguments.nil? && !%w[! - -@].include?(name) && unwrap_parentheses(node.receiver).is_a?(Prism::LocalVariableReadNode)
            local_name = unwrap_parentheses(node.receiver).name.to_s
            parameter_name = renames.fetch(local_name, local_name)
            record_name = @record_local_types[[@active_method_name, local_name]] || @parameter_record_types[parameter_name]
            fields = @record_declarations[record_name] if record_name
            index = fields&.index(name)
            index ? field_projection(ir_expr(node.receiver, renames), name, index) : (raise ArgumentError, "record field #{name} has no unambiguous local record declaration")
          elsif node.receiver && node.arguments.nil? && !%w[! - -@].include?(name) && unwrap_parentheses(node.receiver).is_a?(Prism::CallNode) && same_class_static_receiver?(unwrap_parentheses(node.receiver).receiver)
            record_name = static_method_return_record(unwrap_parentheses(node.receiver).name.to_s)
            fields = @record_declarations[record_name] if record_name
            index = fields&.index(name)
            index ? field_projection(ir_expr(node.receiver, renames), name, index) : (raise ArgumentError, "record field #{name} has no static record result")
          elsif node.receiver && node.arguments.nil? && unwrap_parentheses(node.receiver).is_a?(Prism::BeginNode)
            record_name = record_result_type(unwrap_parentheses(node.receiver), @active_method_name, [])
            fields = @record_declarations[record_name] if record_name
            index = fields&.index(name)
            index ? field_projection(ir_expr(node.receiver, renames), name, index) : (raise ArgumentError, "record field #{name} has no emitted record result")
          elsif same_class_static_receiver?(node.receiver) && @static_methods.key?(name)
            inline_static_call(name, node.arguments&.arguments || [], :ir, renames)
          elsif node.receiver && node.arguments&.arguments&.length == 1 && %w[+ - * == != < <= > >=].include?(name)
            [:binary, name, ir_expr(node.receiver, renames), ir_expr(node.arguments.arguments.first, renames)]
          elsif node.receiver && node.arguments.nil? && %w[! - -@].include?(name)
            [:unary, name == '-@' ? '-' : name, ir_expr(node.receiver, renames)]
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

      def field_projection(record, name, index)
        raise ArgumentError, 'record field index is invalid' unless index.is_a?(Integer) && index >= 0
        [:field, name, index, record]
      end

      def record_projection(record, index)
        selected = record
        index.times { selected = [:second, selected] }
        [:first, selected]
      end

      def encode_record(fields)
        return [:pair, fields.first, [:nil]] if fields.length == 1
        [:pair, fields.first, encode_record(fields.drop(1))]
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
        when :record then "#{tree[1]}.new(#{tree[3].map { |value| emit_source(value) }.join(', ')})"
        when :inline then "(let #{tree[1]} := #{emit_source(tree[2])}; #{emit_source(tree[3])})"
        when :inline then "(let #{tree[1]} := #{emit_source(tree[2])}; #{emit_source(tree[3])})"
        when :first then "#{emit_source(tree[1])}.first"
        when :second then "#{emit_source(tree[1])}.second"
        when :field then "#{emit_source(tree[3])}.#{tree[1]}"
        when :call then "#{tree[1]}(#{emit_source(tree[2])})"
        when :raise then "raise(#{tree[1]})"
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
        when :record then "#{tree[1]}.new(#{tree[3].map { |value| emit_ruby_expr(value) }.join(', ')})"
        when :first, :second then "(#{emit_ruby_expr(tree[1])}).#{tree[0]}"
        when :field then "(#{emit_ruby_expr(tree[3])}).#{tree[1]}"
        when :inline then "(begin\n#{tree[1]} = #{emit_ruby_expr(tree[2])}\n#{emit_ruby_expr(tree[3])}\nend)"
        when :raise then "raise(#{tree[1]})"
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
        { 'Integer' => 'Int', 'Bool' => 'Bool', 'NilableInteger' => 'Option Int', 'Integer?' => 'Option Int' }.fetch(type) { raise ArgumentError, "unsupported K parameter type #{type}" }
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
              evalK functions environment (#{source_expr}) = evalIR functions environment (#{ir_expr}) ∧
              evalIR functions environment (#{ir_expr}) = evalRuby functions environment (eraseIR (#{ir_expr})) := by
            constructor
            · rw [eval_preserved]
              rfl
            · exact erased_preserved functions environment (#{ir_expr})
        LEAN
        semantics + instance
      end

      def boolean_equivalence_proof(source_tree, ir_tree, params)
        semantics_path = File.expand_path('../../../lean/RubyVow/KSemantics.lean', __dir__)
        semantics = File.binread(semantics_path).force_encoding(Encoding::UTF_8)
        raise ArgumentError, 'K semantics declaration file has invalid UTF-8' unless semantics.valid_encoding?
        bool_names = params.each_index.map { |index| "rubyvow_bool_#{index}" }
        binders = bool_names.map { |name| "(#{name} : Bool)" }.join(' ')
        environment = params.each_with_index.map { |name, index| "(#{name.to_s.dump}, Value.boolean #{bool_names[index]})" }.join(', ')
        cases = bool_names.map { |name| "cases #{name} <;> " }.join
        tactic = "#{cases}decide"
        source_expr = emit_k_ast(source_tree)
        ir_expr = emit_ir_ast(ir_tree)
        instance = <<~LEAN

          theorem rubyvow_k_boolean_equivalence #{binders} :
              evalK (fun _ _ => Outcome.invalid) [#{environment}] (#{source_expr}) =
              evalIR (fun _ _ => Outcome.invalid) [#{environment}] (#{ir_expr}) := by
            #{tactic}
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
        when :record then emit_k_expr(encode_record(tree[3]))
        when :inline then "KExpr.bind #{tree[1].to_s.dump} (#{emit_k_expr(tree[2])}) (#{emit_k_expr(tree[3])})"
        when :branch then "KExpr.branch (#{emit_k_expr(tree[1])}) (#{emit_k_expr(tree[2])}) (#{emit_k_expr(tree[3])})"
        when :first then "KExpr.first (#{emit_k_expr(tree[1])})"
        when :second then "KExpr.second (#{emit_k_expr(tree[1])})"
        when :field then emit_k_expr(record_projection(tree[3], tree[2]))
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
        when :record then emit_ir_expr_ast(encode_record(tree[3]))
        when :inline then "IRExpr.bind #{tree[1].to_s.dump} (#{emit_ir_expr_ast(tree[2])}) (#{emit_ir_expr_ast(tree[3])})"
        when :branch then "IRExpr.branch (#{emit_ir_expr_ast(tree[1])}) (#{emit_ir_expr_ast(tree[2])}) (#{emit_ir_expr_ast(tree[3])})"
        when :first then "IRExpr.first (#{emit_ir_expr_ast(tree[1])})"
        when :second then "IRExpr.second (#{emit_ir_expr_ast(tree[1])})"
        when :field then emit_ir_expr_ast(record_projection(tree[3], tree[2]))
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
