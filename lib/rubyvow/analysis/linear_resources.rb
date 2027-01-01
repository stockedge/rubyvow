# frozen_string_literal: true

require 'digest'
require 'prism'
require 'set'
require_relative 'services'
require_relative '../frontend/source'

module RubyVow
  module Analysis
    # Lowers a deliberately small, source-derived linear-resource body into the
    # same event model used by Services. Calls require explicit constant
    # receivers and are retained as instructions for the runtime executor.
    module LinearResources
      module_function

      def lower(body, linear_locals: [], local_names: nil, allowed_operations: [], result_locals: [])
        source = body.to_s
        source_locals = Array(local_names || linear_locals).map(&:to_s)
        parsed = Prism.parse("def __rubyvow_linear_probe(#{source_locals.join(', ')});\n#{source}\nend\n")
        return failure('LINEAR_SOURCE_PARSE', parsed.errors.first.message) unless parsed.success?
        top_level = parsed.value.statements&.body
        return failure('LINEAR_SOURCE_SHAPE', 'lowered source must contain exactly one synthetic method definition') unless
          top_level&.length == 1 && top_level.first.is_a?(Prism::DefNode) && top_level.first.name == :__rubyvow_linear_probe
        method_body = top_level.first.body
        return failure('LINEAR_SOURCE_CONTROL_FLOW', 'implicit method rescue or ensure is outside the linear source subset') unless
          method_body.nil? || method_body.is_a?(Prism::StatementsNode)
        nodes = method_body&.body || []
        return failure('LINEAR_SOURCE_EMPTY', 'resource source body is empty') if nodes.empty?
        events = Array(linear_locals).map { |name| { 'op' => 'acquire', 'name' => name.to_s } }
        instructions = []
        exception_paths = []
        outcome = 'normal'
        linear = Array(linear_locals).map(&:to_s).to_set
        locals = source_locals.to_set
        deferred = {}
        nodes.each do |node|
          if node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode) || node.is_a?(Prism::CaseNode) ||
              node.is_a?(Prism::BeginNode) || node.is_a?(Prism::WhileNode) || node.is_a?(Prism::UntilNode) ||
              node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode)
            return failure('LINEAR_SOURCE_CONTROL_FLOW', 'branches, loops, blocks, and explicit ensure are outside the linear source subset')
          end
          if node.is_a?(Prism::ReturnNode)
            return failure('LINEAR_SOURCE_RETURN', 'return may contain at most one value') if node.arguments&.arguments&.length.to_i > 1
            value = node.arguments&.arguments&.first
            if value.is_a?(Prism::CallNode) && value.name == :move && local_argument(value)
              name = local_argument(value)
              return failure('LINEAR_SOURCE_MOVE_AFTER_DEFER', "deferred linear resource #{name} cannot be returned by move") if deferred.include?(name)
              events << { 'op' => 'return_owned', 'name' => name }
              instructions << { 'op' => 'return_owned', 'name' => name }
            elsif value.is_a?(Prism::LocalVariableReadNode) && linear.include?(value.name.to_s)
              name = value.name.to_s
              events << { 'op' => 'escape', 'name' => name }
              instructions << { 'op' => 'return', 'name' => name }
            else
              return failure('LINEAR_SOURCE_RETURN', 'return may only return a non-linear value or move an owned linear value')
            end
            outcome = 'return'
            break
          end
          if node.is_a?(Prism::LocalVariableWriteNode)
            if linear.include?(node.name.to_s) && node.value.is_a?(Prism::CallNode) && node.value.name == :move
              source_name = local_argument(node.value)
              return failure('LINEAR_SOURCE_MOVE', 'move assignment needs a linear local source') unless source_name && linear.include?(source_name)
              return failure('LINEAR_SOURCE_MOVE_AFTER_DEFER', "deferred linear resource #{source_name} cannot be moved") if deferred.include?(source_name)
              events << { 'op' => 'move', 'name' => source_name, 'target' => node.name.to_s }
              instructions << { 'op' => 'move', 'name' => source_name, 'target' => node.name.to_s }
              linear << node.name.to_s
              linear.delete(source_name)
            elsif linear.include?(node.name.to_s)
              return failure('LINEAR_SOURCE_REASSIGN', 'linear local reassignment must use move')
            else
              template = value_template(node.value, linear)
              return failure('LINEAR_SOURCE_EXPRESSION', 'unsupported assignment expression') unless template
              return failure('LINEAR_SOURCE_ALIAS', 'linear resource aliases require an explicit move') if
                template[:kind] == 'local' && linear.include?(template[:name])
              return failure('LINEAR_SOURCE_LOCAL', "assignment reads undeclared local #{template[:name]}") if
                template[:kind] == 'local' && !locals.include?(template[:name])
              instructions << { 'op' => 'assign', 'name' => node.name.to_s, 'value' => template }
              locals << node.name.to_s
            end
            next
          end
          if node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[defer errdefer].include?(node.name)
            inner = node.arguments&.arguments&.fetch(0, nil)
            return failure('LINEAR_SOURCE_DEFER', 'defer requires one static consuming operation') unless node.arguments&.arguments&.length == 1
            lowered_call = operation_template(inner, linear, allowed_operations)
            return failure('LINEAR_SOURCE_DEFER', 'defer target must consume exactly one moved linear local') unless
              lowered_call && lowered_call[:args].count { |arg| arg[:kind] == 'move' } == 1
            return failure('LINEAR_SOURCE_LOCAL', 'deferred operation reads an undeclared local') if
              lowered_call[:args].any? { |arg| arg[:kind] == 'local' && !locals.include?(arg[:name]) }
            name = lowered_call[:args].find { |arg| arg[:kind] == 'move' }.fetch(:name)
            return failure('LINEAR_SOURCE_DEFER', "#{name} already has a deferred action") if deferred.key?(name)
            deferred[name] = node.name.to_s
            events << { 'op' => node.name.to_s, 'name' => name }
            instructions << { 'op' => node.name.to_s, 'name' => name, 'call' => lowered_call }
            next
          end
          if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :raise
            return failure('LINEAR_SOURCE_RAISE', 'raise needs a literal message or statically named exception') unless node.arguments&.arguments&.length == 1
            arg = value_template(node.arguments.arguments.first, linear)
            return failure('LINEAR_SOURCE_RAISE', 'dynamic exception expression is unsupported') unless arg
            instructions << { 'op' => 'raise', 'value' => arg }
            outcome = 'exception'
            break
          end
          if node.is_a?(Prism::CallNode) && node.name == :discard_error &&
              (node.receiver.nil? || constant_name(node.receiver) == 'RubyVow::Runtime::Result')
            args = node.arguments&.arguments || []
            positional = args.reject { |argument| argument.is_a?(Prism::KeywordHashNode) }
            keywords = args.find { |argument| argument.is_a?(Prism::KeywordHashNode) }
            reason_pair = keywords&.elements&.one? && keywords.elements.first
            keyword_reason = reason_pair.value if reason_pair.is_a?(Prism::AssocNode) &&
              reason_pair.key.is_a?(Prism::SymbolNode) && reason_pair.key.value == 'reason'
            reason = positional[1] || keyword_reason
            return failure('LINEAR_DISCARD_ERROR', 'discard_error requires one Result and a non-empty literal reason') unless
              (positional.length == 2 && keywords.nil? || positional.length == 1 && keyword_reason) &&
              reason.is_a?(Prism::StringNode) && !reason.unescaped.strip.empty?
            if references_linear_value?(positional.first, linear)
              return refutation('LINEAR_DISCARD_ERROR', 'discard_error cannot discard a linear value or a Result containing one')
            end
            unless positional.first.is_a?(Prism::LocalVariableReadNode) && result_locals.include?(positional.first.name.to_s)
              return refutation('LINEAR_DISCARD_ERROR', 'discard_error requires a statically known Result value')
            end
            return failure('LINEAR_SOURCE_LOCAL', 'discard_error reads an undeclared local') if
              positional.first.is_a?(Prism::LocalVariableReadNode) && !locals.include?(positional.first.name.to_s)
            value = value_template(positional.first, linear)
            return failure('LINEAR_SOURCE_EXPRESSION', 'discard_error accepts a supported Result local or literal') unless value
            instructions << { 'op' => 'discard_error', 'value' => value, 'reason' => reason.unescaped }
            next
          end
          if node.is_a?(Prism::CallNode)
            call = operation_template(node, linear, allowed_operations)
            return failure('LINEAR_SOURCE_CALL', 'resource calls need a static constant receiver and supported arguments') unless call
            return failure('LINEAR_SOURCE_LOCAL', 'resource operation reads an undeclared local') if
              call[:args].any? { |arg| arg[:kind] == 'local' && !locals.include?(arg[:name]) }
            moved = call[:args].select { |arg| arg[:kind] == 'move' }
            borrowed = call[:args].select { |arg| arg[:kind] == 'borrow' }
            return failure('LINEAR_SOURCE_MOVE_ARITY', 'one operation may move at most one linear resource') if moved.length > 1
            return failure('LINEAR_SOURCE_MOVE_AFTER_DEFER', 'deferred linear resource can only be borrowed before scope exit') if
              moved.any? { |arg| deferred.key?(arg[:name]) && deferred[arg[:name]] != 'errdefer' }
            # A moved resource is consumed only when the operation completes.
            # Its exceptional exit still owns the resource, so errdefer must
            # remain armed on that path.
            exception_events = events.dup
            moved.each { |arg| events << { 'op' => 'release', 'name' => arg.fetch(:name) } }
            borrowed.each { |arg| events << { 'op' => 'borrow', 'name' => arg.fetch(:name) } }
            call[:args].select { |arg| arg[:kind] == 'local' && linear.include?(arg[:name]) }.each do |arg|
              events << { 'op' => 'escape', 'name' => arg.fetch(:name) }
            end
            # Every external operation may raise unless a separate effect
            # contract proves otherwise. Capture its exception exit before
            # later source statements can register cleanup.
            exception_paths << { 'outcome' => 'exception', 'events' => exception_events + [{ 'op' => 'scope_exit' }] }
            instructions << { 'op' => 'call', 'call' => call }
            next
          end
          if node.is_a?(Prism::LocalVariableReadNode) && linear.include?(node.name.to_s)
            events << { 'op' => 'escape', 'name' => node.name.to_s }
            instructions << { 'op' => 'return', 'name' => node.name.to_s }
            outcome = 'return'
            break
          end
          if node.is_a?(Prism::LocalVariableReadNode) && !locals.include?(node.name.to_s)
            return failure('LINEAR_SOURCE_LOCAL', "read of undeclared local #{node.name}")
          end
          template = value_template(node, linear)
          return failure('LINEAR_SOURCE_NODE', "unsupported linear source node #{node.class}") unless template
          instructions << { 'op' => 'value', 'value' => template }
        end
        events << { 'op' => 'scope_exit' }
        { status: 'TESTED', path: { 'outcome' => outcome, 'events' => events },
          paths: exception_paths + [{ 'outcome' => outcome, 'events' => events }],
          instructions: instructions, linear_locals: Array(linear_locals).map(&:to_s) }
      rescue StandardError => error
        failure('LINEAR_SOURCE_LOWERING', "#{error.class}: #{error.message}")
      end

      def value_template(node, linear)
        case node
        when Prism::LocalVariableReadNode then { kind: 'local', name: node.name.to_s }
        when Prism::IntegerNode then { kind: 'literal', value: node.value }
        when Prism::StringNode then { kind: 'literal', value: node.unescaped }
        when Prism::TrueNode then { kind: 'literal', value: true }
        when Prism::FalseNode then { kind: 'literal', value: false }
        when Prism::NilNode then { kind: 'literal', value: nil }
        else nil
        end
      end
      private_class_method :value_template

      def references_linear_value?(node, linear)
        return false unless node
        return true if node.is_a?(Prism::LocalVariableReadNode) && linear.include?(node.name.to_s)
        node.compact_child_nodes.any? { |child| references_linear_value?(child, linear) }
      end
      private_class_method :references_linear_value?

      def operation_template(node, linear, allowed_operations)
        return nil unless node.is_a?(Prism::CallNode) && node.receiver
        receiver = constant_name(node.receiver)
        return nil unless receiver
        return nil unless Array(allowed_operations).map(&:to_s).include?("#{receiver}.#{node.name}")
        args = Array(node.arguments&.arguments).map do |argument|
          if argument.is_a?(Prism::CallNode) && %i[move borrow].include?(argument.name)
            name = local_argument(argument)
            next unless name && linear.include?(name)
            { kind: argument.name.to_s, name: name }
          else
            value_template(argument, linear)
          end
        end
        return nil if args.any?(&:nil?)
        { receiver: receiver, method: node.name.to_s, args: args }
      end
      private_class_method :operation_template

      def local_argument(node)
        args = node.arguments&.arguments || []
        return args.first.name.to_s if args.one? && args.first.is_a?(Prism::LocalVariableReadNode)
        return args.first.name.to_s if args.one? && args.first.is_a?(Prism::CallNode) && args.first.receiver.nil? && args.first.arguments.nil?
        return node.name.to_s if args.empty? && node.receiver.nil? && node.call_operator_loc.nil?
        nil
      end
      private_class_method :local_argument

      def constant_name(node)
        case node
        when Prism::ConstantReadNode then node.name.to_s
        when Prism::ConstantPathNode
          parent = constant_name(node.parent)
          parent && "#{parent}::#{node.name}"
        end
      end
      private_class_method :constant_name

      def one_method(source)
        lines = source.lines
        return [nil, nil] unless Frontend::Source.version_marker(source)&.dig(:version) == '2.0'
        headers = lines.each_index.select { |index| lines[index].match?(/\A\s*verified\s+def\s+/) }
        return [nil, nil] unless headers.one?
        start = headers.first
        indent = lines[start][/\A\s*/]
        header = lines[start].match(/\A\s*verified\s+def\s+([a-z_]\w*)\((.*?)\)\s*->\s*[A-Z]\w*\s*\z/)
        return [nil, nil] unless header
        finish = ((start + 1)...lines.length).find { |index| lines[index].match?(/\A#{Regexp.escape(indent)}end\s*\z/) }
        return [nil, nil] unless finish
        return [nil, nil] unless lines[0...start].all? { |line| line.strip.empty? || line.lstrip.start_with?('#') }
        return [nil, nil] unless lines[(finish + 1)..].to_a.all? { |line| line.strip.empty? || line.lstrip.start_with?('#') }
        params = split_parameters(header[2])
        return [nil, nil] unless params
        parsed_params = params.map { |text| text.match(/\A\s*([a-z_]\w*)\s*:\s*(.+?)\s*\z/) }
        return [nil, nil] unless parsed_params.all?
        names = parsed_params.map { |match| match[1] }
        return [nil, nil] unless names.uniq.length == names.length
        linear = parsed_params.filter_map do |match|
          # A Result/Option containing a linear payload is itself treated as
          # linear until the analyzer can prove a variant-specific extraction.
          match[1] if match[2].match?(/\Alinear\s+[A-Z]\w*\z/) || match[2].match?(/\blinear\s+[A-Z]\w*/)
        end
        result_locals = parsed_params.filter_map do |match|
          match[1] if match[2].match?(/\AResult\s*\[/)
        end
        body = lines[(start + 1)...finish].reject do |line|
          line.strip.empty? || line.lstrip.start_with?('#') || line.match?(/\A\s*(?:requires|ensures|fails|ensures_on|pure|modifies)\b/)
        end.join
        [{ name: header[1], params: linear.map { |name| { name: name, linear: true } }, local_names: names,
          result_locals: result_locals }, body]
      end
      private_class_method :one_method

      def split_parameters(text)
        parts = []
        start = 0
        depth = 0
        text.to_s.each_char.with_index do |char, index|
          depth += 1 if char == '['
          depth -= 1 if char == ']'
          return nil if depth.negative?
          if char == ',' && depth.zero?
            parts << text[start...index].strip
            start = index + 1
          end
        end
        return nil unless depth.zero?
        remainder = text[start..].to_s.strip
        parts << remainder unless remainder.empty?
        parts.empty? && text.to_s.strip.empty? ? [] : parts
      end
      private_class_method :split_parameters

      def analyze_source(source, target: nil, allowed_operations: [])
        header, body = one_method(source.to_s)
        return unknown('LINEAR_SOURCE_METHOD', 'expected exactly one supported verified method') unless header
        return unknown('LINEAR_SOURCE_TARGET', 'requested resource method does not match source') if target && target.to_s != header[:name]
        lowered = lower(body, linear_locals: header[:params].map { |param| param[:name] }, local_names: header[:local_names],
                        allowed_operations: allowed_operations, result_locals: header[:result_locals])
        if lowered[:status] == 'REFUTED'
          return { 'schema' => 1, 'status' => 'REFUTED', 'complete' => true, 'source_derived' => true,
            'source_digest' => Digest::SHA256.hexdigest(source.to_s.b),
            'target' => header[:name], 'errors' => [{ 'code' => lowered.fetch(:code), 'message' => lowered.fetch(:message) }] }
        end
        return unknown(lowered[:code], lowered[:message], source: source) unless lowered[:status] == 'TESTED'
        Services.analyze('resource_paths' => lowered.fetch(:paths)).merge(
          'source_derived' => true, 'source_digest' => Digest::SHA256.hexdigest(source.to_s.b),
          'target' => header[:name], 'runtime_program' => lowered[:instructions], 'parameters' => header[:local_names],
          'linear_locals' => lowered[:linear_locals]
        )
      rescue StandardError => error
        unknown('LINEAR_SOURCE_ANALYSIS', "#{error.class}: #{error.message}")
      end

      def analyze_file(path, allowed_operations: [])
        return unknown('LINEAR_SOURCE_PATH', 'linear resource source must be a .rbv file') unless File.extname(path) == '.rbv'
        source = File.binread(path)
        return unknown('LINEAR_SOURCE_DIALECT', 'linear resources require RubyVow 2.0') unless Frontend::Source.version_marker(source)&.dig(:version) == '2.0'
        analyze_source(source, allowed_operations: allowed_operations)
      rescue Errno::ENOENT => error
        unknown('LINEAR_SOURCE_PATH', error.message)
      end

      def unknown(code, message, source: nil)
        { 'schema' => 1, 'status' => 'UNKNOWN', 'complete' => false, 'source_derived' => !source.nil?,
          'source_digest' => source && Digest::SHA256.hexdigest(source.to_s.b),
          'errors' => [{ 'code' => code, 'message' => message }] }
      end
      private_class_method :unknown

      def failure(code, message)
        { status: 'UNKNOWN', code: code, message: message }
      end
      private_class_method :failure

      def refutation(code, message)
        { status: 'REFUTED', code: code, message: message }
      end
      private_class_method :refutation
    end
  end
end
