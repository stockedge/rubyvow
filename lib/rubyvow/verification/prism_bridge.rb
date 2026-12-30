# frozen_string_literal: true

require 'digest'
require 'json'
require 'prism'
require_relative 'lean'

module RubyVow
  module Verification
    # Independent verifier for the small Prism-node certificate exchanged by
    # the K producer. It reparses both byte strings, reconstructs normalized
    # semantic nodes, compares every payload/path/tag, then asks Lean to check
    # the certificate against the separate PrismBridge model.
    module PrismBridge
      TAGS = %w[sequence bind integer boolean nil variable add subtract multiply negate
                equal not_equal less less_equal greater greater_equal not and_then or_else
                branch first second pair call raise return unsupported].freeze
      LEAN_TAGS = {
        'not_equal' => 'notEqual', 'less_equal' => 'lessEqual', 'greater_equal' => 'greaterEqual',
        'and_then' => 'andThen', 'or_else' => 'orElse'
      }.freeze
      OPERATORS = {
        '+' => 'add', '-' => 'subtract', '*' => 'multiply', '==' => 'equal', '!=' => 'not_equal',
        '<' => 'less', '<=' => 'less_equal', '>' => 'greater', '>=' => 'greater_equal',
        '&&' => 'and_then', '||' => 'or_else'
      }.freeze
      DIGEST = /\A[0-9a-f]{64}\z/.freeze
      module_function

      def check_artifacts(source_ruby:, generated_ruby: nil, emitted_ruby: nil, target: nil, emitted_target: nil, rows: nil, translation_node_certificate: nil, timeout_seconds: 90)
        generated_ruby ||= emitted_ruby
        target ||= emitted_target
        rows ||= translation_node_certificate
        source_tree = selected_body(source_ruby, target)
        output_tree = selected_body(generated_ruby, target)
        if target.is_a?(Hash)
          expected_parameters = Array(stringify(target).fetch('parameters')).map(&:to_s)
          return rejected('PRISM_TARGET_SIGNATURE_MISMATCH', 'target metadata parameters differ from reparsed source') unless source_tree[1] == expected_parameters
        end
        return rejected('PRISM_TARGET_SIGNATURE_MISMATCH', 'source and generated target parameters differ') unless source_tree[1] == output_tree[1]
        source_rows = rows_for(source_tree)
        output_rows = rows_for(output_tree)
        return rejected('PRISM_NODE_TREE_MISMATCH', 'independently reparsed source and generated Ruby node trees differ') unless source_rows == output_rows
        normalized = normalize_rows(rows)
        return rejected('PRISM_NODE_CERTIFICATE_MISMATCH', 'producer node certificate differs from independently reparsed Prism nodes') unless normalized == source_rows
        check_trees(normalize_prism_body(source_tree[0]), normalize_prism_body(output_tree[0]), normalized,
          source_ruby: source_ruby, generated_ruby: generated_ruby, timeout_seconds: timeout_seconds)
      rescue ArgumentError, KeyError, TypeError => error
        rejected('PRISM_NODE_CERTIFICATE_INVALID', error.message)
      rescue StandardError => error
        { status: 'UNKNOWN', valid: false, promotion_eligible: false,
          errors: [{ code: 'PRISM_BRIDGE_INTERNAL', message: "#{error.class}: #{error.message}" }] }
      end

      # Check rows without source bytes. This is useful for the Lean bridge's
      # unit tests; release callers should use check_artifacts so producer
      # rows cannot stand in for Prism-derived observations.
      def check_rows(rows, timeout_seconds: 90)
        normalized = normalize_rows(rows)
        expression = expression_from_rows(normalized)
        check_trees(expression, expression, normalized, timeout_seconds: timeout_seconds)
      rescue ArgumentError, KeyError, TypeError => error
        rejected('PRISM_NODE_CERTIFICATE_INVALID', error.message)
      end

      def check_trees(source_view, output_view, normalized, source_ruby: nil, generated_ruby: nil, timeout_seconds: 90)
        root = File.expand_path('../../..', __dir__)
        semantics_path = File.join(root, 'lean', 'RubyVow', 'KSemantics.lean')
        bridge_path = File.join(root, 'lean', 'RubyVow', 'PrismBridge.lean')
        semantics = File.read(semantics_path, encoding: 'UTF-8')
        bridge = File.read(bridge_path, encoding: 'UTF-8').sub(/^import RubyVow\.KSemantics\s*/, '')
        source = [semantics, bridge, emitted_certificate(source_view, output_view, normalized)].join("\n")
        lean = Lean.new.check(source, timeout_seconds: timeout_seconds)
        return { status: 'KERNEL_CHECKED', valid: true, promotion_eligible: false,
          candidate_only: true, row_count: normalized.length,
          source_ruby_digest: source_ruby && Digest::SHA256.hexdigest(source_ruby.to_s),
          emitted_ruby_digest: generated_ruby && Digest::SHA256.hexdigest(generated_ruby.to_s),
          bridge_model: 'Prism-supported normalized terms; source/output AST parsing is independently replayed in Ruby',
          node_certificate_digest: Digest::SHA256.hexdigest(JSON.generate(normalized)),
          lean_source_digest: Digest::SHA256.hexdigest(source), used_axioms: lean[:used_axioms], errors: [] } if lean[:valid]
        { status: lean[:output].to_s.start_with?('Lean unavailable:') ? 'UNKNOWN' : 'REJECTED',
          valid: false, promotion_eligible: false, candidate_only: true,
          row_count: normalized.length, lean_output: lean[:output], errors: [{
            code: lean[:output].to_s.start_with?('Lean unavailable:') ? 'LEAN_UNAVAILABLE' : 'LEAN_BRIDGE_REJECTED',
            message: lean[:output].to_s
          }] }
      rescue Errno::ENOENT, EncodingError => error
        { status: 'UNKNOWN', valid: false, promotion_eligible: false,
          errors: [{ code: 'BRIDGE_INPUT_UNAVAILABLE', message: error.message }] }
      rescue ArgumentError, KeyError, TypeError => error
        rejected('PRISM_NODE_CERTIFICATE_INVALID', error.message)
      end

      def expression_from_rows(rows)
        by_path = rows.to_h { |row| [row['path'], row] }
        build = lambda do |path|
          row = by_path.fetch(path)
          tag = row['ast_tag']
          child = row['child_paths'].map { |child_path| build.call(child_path) }
          case tag
          when 'integer' then "BridgeExpr.integer (#{row['payload']})"
          when 'boolean' then "BridgeExpr.boolean #{row['payload']}"
          when 'nil' then 'BridgeExpr.nil'
          when 'variable' then "BridgeExpr.variable #{lean_string(row['payload'])}"
          when 'sequence' then "BridgeExpr.sequence \"_sequence\" #{child.fetch(0)} #{child.fetch(1)}"
          when 'add', 'subtract', 'multiply', 'equal', 'not_equal', 'less', 'less_equal', 'greater', 'greater_equal', 'and_then', 'or_else', 'pair'
            ctor = { 'not_equal' => 'notEqual', 'less_equal' => 'lessEqual', 'greater_equal' => 'greaterEqual', 'and_then' => 'andThen', 'or_else' => 'orElse' }.fetch(tag, tag)
            "BridgeExpr.#{ctor} #{child.fetch(0)} #{child.fetch(1)}"
          when 'negate', 'not', 'first', 'second', 'return' then "BridgeExpr.#{tag} #{child.fetch(0)}"
          when 'branch' then "BridgeExpr.branch #{child.fetch(0)} #{child.fetch(1)} #{child.fetch(2)}"
          when 'call' then "BridgeExpr.call #{lean_string(row['payload'])} #{child.fetch(0)}"
          when 'raise' then "BridgeExpr.raise #{lean_string(row['payload'])}"
          else raise ArgumentError, "unsupported typed bridge tag #{tag.inspect}"
          end
        end
        build.call([])
      end

      def lean_expr(view)
        tag = view.fetch(:tag)
        children = view.fetch(:children).map { |child| lean_expr(child) }
        # Serialize directly from independently reconstructed semantic nodes.
        expression = case tag
        when 'integer' then "BridgeExpr.integer (#{Integer(view.fetch(:payload), 10)})"
        when 'boolean' then "BridgeExpr.boolean #{view.fetch(:payload)}"
        when 'nil' then 'BridgeExpr.nil'
        when 'variable' then "BridgeExpr.variable #{lean_string(view.fetch(:payload))}"
        when 'sequence' then "BridgeExpr.sequence \"_sequence\" #{children.fetch(0)} #{children.fetch(1)}"
        when 'add', 'subtract', 'multiply', 'equal', 'not_equal', 'less', 'less_equal', 'greater', 'greater_equal', 'and_then', 'or_else', 'pair'
          ctor = { 'not_equal' => 'notEqual', 'less_equal' => 'lessEqual', 'greater_equal' => 'greaterEqual', 'and_then' => 'andThen', 'or_else' => 'orElse' }.fetch(tag, tag)
          "BridgeExpr.#{ctor} #{children.fetch(0)} #{children.fetch(1)}"
        when 'negate', 'not', 'first', 'second', 'return' then "BridgeExpr.#{tag} #{children.fetch(0)}"
        when 'branch' then "BridgeExpr.branch #{children.fetch(0)} #{children.fetch(1)} #{children.fetch(2)}"
        when 'call' then "BridgeExpr.call #{lean_string(view.fetch(:payload))} #{children.fetch(0)}"
        when 'raise' then "BridgeExpr.raise #{lean_string(view.fetch(:payload))}"
        else raise ArgumentError, "unsupported typed bridge tag #{tag.inspect}"
        end
        "(#{expression})"
      end

      def emitted_certificate(source_view, output_view, rows)
        source_expr = lean_expr(source_view)
        output_expr = lean_expr(output_view)
        lean_rows = rows.map do |row|
          "{ path := #{lean_nat_list(row['path'])}, childPaths := [#{row['child_paths'].map { |path| lean_nat_list(path) }.join(', ')}], astTag := .#{lean_tag(row['ast_tag'])}, kTag := .#{lean_tag(row['k_tag'])}, irTag := .#{lean_tag(row['ir_tag'])}, outputTag := .#{lean_tag(row['output_tag'])}, payload := #{lean_string(row['payload'])} }"
        end.join(', ')
        <<~LEAN
          open RubyVow.PrismBridge
          def prismCertificate : TranslationCertificate := {
            source := #{source_expr}, output := #{output_expr}, rows := [#{lean_rows}]
          }
          theorem prismCertificate_valid : certificateValid prismCertificate := by
            unfold certificateValid
            constructor
            · rfl
            constructor
            · rfl
            constructor
            · rfl
            · simp [prismCertificate]
          theorem prismCertificate_sound (functions : StaticCall) (environment : Environment) :
            evalK functions environment (toK prismCertificate.source) =
              evalRuby functions environment (eraseIR (lower (toK prismCertificate.output))) :=
            translation_certificate_sound prismCertificate prismCertificate_valid functions environment
        LEAN
      end

      def normalize_rows(rows)
        raise ArgumentError, 'node certificate must be a nonempty array' unless rows.is_a?(Array) && !rows.empty?
        normalized = rows.map do |raw|
          row = stringify(raw)
          required = %w[path child_paths ast_tag k_tag ir_tag output_tag payload]
          missing = required.reject { |key| row.key?(key) }
          raise ArgumentError, "node row fields missing: #{missing.join(', ')}" unless missing.empty?
          raise ArgumentError, 'node path must be an array of nonnegative integers' unless path?(row['path'])
          children = row['child_paths']
          raise ArgumentError, 'child_paths must be an array of paths' unless children.is_a?(Array) && children.all? { |path| path?(path) }
          %w[ast_tag k_tag ir_tag output_tag].each do |key|
            raise ArgumentError, "#{key} is unsupported: #{row[key].inspect}" unless TAGS.include?(row[key]) && row[key] != 'unsupported'
          end
          raise ArgumentError, 'node payload must be a string' unless row['payload'].is_a?(String)
          row.slice(*required)
        end
        paths = normalized.map { |row| row['path'] }
        raise ArgumentError, 'node certificate must include exactly one root path' unless paths.count([]) == 1
        raise ArgumentError, 'node paths must be unique' unless paths.uniq.length == paths.length
        normalized.each do |row|
          expected_children = row['child_paths'].each_index.map { |index| row['path'] + [index] }
          raise ArgumentError, 'child paths must be direct children in source order' unless row['child_paths'] == expected_children
          row['child_paths'].each do |child|
            raise ArgumentError, "missing child node #{child.inspect}" unless paths.include?(child)
          end
          next if row['path'].empty?
          parent = paths.include?(row['path'][0...-1]) && normalized.find { |candidate| candidate['path'] == row['path'][0...-1] }
          raise ArgumentError, "node #{row['path'].inspect} has no parent edge" unless parent && parent['child_paths'].include?(row['path'])
          expected_k = row['ast_tag'] == 'sequence' ? 'bind' : row['ast_tag']
          raise ArgumentError, 'node source/K/IR/output tags do not follow the supported mapping' unless
            row['k_tag'] == expected_k && row['ir_tag'] == expected_k && row['output_tag'] == row['ast_tag']
        end
        normalized
      end

      def selected_body(source, target)
        bytes = source.to_s
        parsed = Prism.parse(bytes)
        raise ArgumentError, 'source Ruby failed to parse' unless parsed.success?
        class_name, method_name = target_parts(target)
        class_node = find_nodes(parsed.value).find do |node|
          node.type == :class_node && slice(bytes, node.constant_path.location) == class_name
        end
        raise ArgumentError, "target class #{class_name} is missing" unless class_node
        method = find_nodes(class_node.body).find do |node|
          node.type == :def_node && node.name.to_s == method_name && node.receiver&.type == :self_node
        end
        raise ArgumentError, "target singleton method #{target} is missing" unless method
        params = Array(method.parameters&.requireds).map { |param| param.name.to_s }
        [method.body, params]
      end

      def rows_for(selected)
        body, = selected
        semantic = normalize_prism_body(body)
        output = []
        walk = lambda do |node, path|
          children = node.fetch(:children)
          tag = node.fetch(:tag)
          output << { 'path' => path, 'child_paths' => children.each_index.map { |i| path + [i] },
            'ast_tag' => tag, 'k_tag' => tag == 'sequence' ? 'bind' : tag,
            'ir_tag' => tag == 'sequence' ? 'bind' : tag, 'output_tag' => tag,
            'payload' => node.fetch(:payload) }
          children.each_with_index { |child, index| walk.call(child, path + [index]) }
        end
        walk.call(semantic, [])
        output
      end

      def normalize_prism_body(node)
        raise ArgumentError, 'method body is empty' unless node
        if node.type == :parentheses_node
          return normalize_prism_body(node.body)
        elsif node.type == :statements_node
          statements = node.body.compact
          raise ArgumentError, 'method body is empty' if statements.empty?
          return normalize_prism_body(statements.first) if statements.length == 1
          return view('sequence', '', statements.map { |item| normalize_prism_body(item) })
        end
        case node.type
        when :integer_node then view('integer', node.value.to_s, [])
        when :true_node then view('boolean', 'true', [])
        when :false_node then view('boolean', 'false', [])
        when :nil_node then view('nil', 'nil', [])
        when :local_variable_read_node then view('variable', node.name.to_s, [])
        when :local_variable_write_node then view('bind', node.name.to_s, [normalize_prism_body(node.value)])
        when :and_node then view('and_then', '&&', [normalize_prism_body(node.left), normalize_prism_body(node.right)])
        when :or_node then view('or_else', '||', [normalize_prism_body(node.left), normalize_prism_body(node.right)])
        when :if_node
          yes = node.statements ? normalize_prism_body(node.statements) : view('nil', 'nil', [])
          no = if node.subsequent
                 if node.subsequent.type == :else_node
                   normalize_prism_body(node.subsequent.statements)
                 else
                   normalize_prism_body(node.subsequent)
                 end
               else
                 view('nil', 'nil', [])
               end
          view('branch', 'if', [normalize_prism_body(node.predicate), yes, no])
        when :return_node
          args = Array(node.arguments&.arguments)
          return view('return', 'return', [view('nil', 'nil', [])]) if args.empty?
          raise ArgumentError, 'return with multiple values is outside K' unless args.length == 1
          view('return', 'return', [normalize_prism_body(args.first)])
        when :call_node
          normalize_call(node)
        else
          raise ArgumentError, "unsupported Prism node #{node.type}"
        end
      end

      def normalize_call(node)
        name = node.name.to_s
        args = Array(node.arguments&.arguments)
        if OPERATORS.key?(name) && node.receiver && args.length == 1
          return view(OPERATORS.fetch(name), name, [normalize_prism_body(node.receiver), normalize_prism_body(args.first)])
        end
        if name == '-@' && node.receiver && args.empty?
          return view('negate', '-', [normalize_prism_body(node.receiver)])
        end
        if name == '!' && node.receiver && args.empty?
          return view('not', '!', [normalize_prism_body(node.receiver)])
        end
        if name == 'raise'
          raise ArgumentError, 'dynamic raise is outside the closed bridge'
        end
        raise ArgumentError, "unsupported call #{name}" unless args.length <= 1
        children = []
        children << normalize_prism_body(node.receiver) if node.receiver
        children.concat(args.map { |arg| normalize_prism_body(arg) })
        view('call', name, children)
      end

      def target_parts(target)
        if target.is_a?(Hash)
          item = stringify(target)
          raise ArgumentError, 'emitted_target must identify singleton class method' unless item['singleton'] == true
          parts = [item.fetch('class_name'), item.fetch('method_name')]
        else
          parts = target.to_s.split('.')
        end
        raise ArgumentError, 'target must be Class.method' unless parts.length == 2 && parts.all? { |part| part.match?(/\A[A-Z]\w*\z|\A[a-z_]\w*\z/) }
        [parts.first, parts.last]
      end

      def find_nodes(root)
        results = []
        visit = lambda do |node|
          return unless node.respond_to?(:type)
          results << node
          node.child_nodes.each { |child| visit.call(child) }
        end
        visit.call(root)
        results
      end

      def slice(source, location)
        source.byteslice(location.start_offset, location.length).to_s
      end

      def view(tag, payload, children)
        { tag: tag, payload: payload.to_s, children: children }
      end

      def path?(value)
        value.is_a?(Array) && value.all? { |part| part.is_a?(Integer) && part >= 0 }
      end

      def lean_nat_list(values)
        "[#{values.join(', ')}]"
      end

      def lean_tag(value)
        raise ArgumentError, "unsupported Lean bridge tag #{value.inspect}" unless TAGS.include?(value) && value != 'unsupported'
        LEAN_TAGS.fetch(value, value)
      end

      def lean_string(value)
        "#{JSON.generate(value)}"
      end

      def stringify(value)
        case value
        when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
        when Array then value.map { |item| stringify(item) }
        else value
        end
      end

      def rejected(code, message)
        { status: 'REJECTED', valid: false, candidate_only: true, promotion_eligible: false,
          errors: [{ code: code, message: message }] }
      end
    end
  end
end
