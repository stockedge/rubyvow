# frozen_string_literal: true

require 'digest'
require 'json'
require 'prism'
require_relative 'lean'
require_relative '../frontend/source'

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

      def check_artifacts(source_ruby:, generated_ruby: nil, emitted_ruby: nil, target: nil, emitted_target: nil, rows: nil, translation_node_certificate: nil, source_k_tree: nil, reparsed_ir_tree: nil, coverage_certificate: nil, source_rubyv: nil, record_declarations: {}, declared_exceptions: [], parameter_types: {}, timeout_seconds: nil)
        begin
          timeout_seconds = trusted_lean_timeout(timeout_seconds)
        rescue ArgumentError, TypeError => error
          return rejected('LEAN_TIMEOUT_INVALID', error.message)
        end
        generated_ruby ||= emitted_ruby
        target ||= emitted_target
        rows ||= translation_node_certificate
        return rejected('K_IR_DERIVATION_MISSING', 'exact source K tree and reparsed IR tree are required') unless source_k_tree && reparsed_ir_tree
        source_tree = selected_body(source_ruby, target)
        output_tree = selected_body(generated_ruby, target)
        if target.is_a?(Hash)
          target_metadata = stringify(target)
          expected_parameters = Array(target_metadata.fetch('parameters')).map(&:to_s)
          return rejected('PRISM_TARGET_SIGNATURE_MISMATCH', 'target metadata parameters differ from reparsed source') unless source_tree[1] == expected_parameters
          expected_kind = target_metadata['parameter_kind']&.to_s
          return rejected('PRISM_TARGET_SIGNATURE_MISMATCH', 'target metadata parameter kind differs from reparsed source') if
            expected_kind && source_tree[4] != expected_kind
        end
        return rejected('PRISM_TARGET_SIGNATURE_MISMATCH', 'source and generated target parameter labels or kinds differ') unless
          source_tree[1] == output_tree[1] && source_tree[4] == output_tree[4]
        validate_record_runtime!(source_ruby, generated_ruby, record_declarations)
        validate_exception_runtime!(source_ruby, generated_ruby, declared_exceptions)
        source_context = normalization_context(source_tree[2], source_ruby, record_declarations: record_declarations, declared_exceptions: declared_exceptions, parameter_types: parameter_types)
        output_context = normalization_context(output_tree[2], generated_ruby, record_declarations: record_declarations, declared_exceptions: declared_exceptions, parameter_types: parameter_types,
          reserved_local_names: source_context[:used_local_names])
        source_view = normalize_prism_body(source_tree[0], context: source_context, terminal: true)
        output_view = normalize_prism_body(output_tree[0], context: output_context, terminal: true)
        source_rows = rows_for_view(source_view)
        output_rows = rows_for_view(output_view)
        unless source_rows == output_rows
          code = mismatch_reason(source_tree[0], source_rows, output_rows)
          return rejected(code, 'independently reparsed source and generated Ruby node trees differ')
        end
        normalized = normalize_rows(rows)
        return rejected('PRISM_NODE_CERTIFICATE_MISMATCH', 'producer node certificate differs from independently reparsed Prism nodes') unless normalized == source_rows
        return rejected('K_COVERAGE_CERTIFICATE_MISSING', 'selected source node, exit, and metadata coverage certificate is required') unless coverage_certificate.is_a?(Hash)
        expected_coverage = coverage_certificate_for(source_ruby: source_ruby, emitted_ruby: generated_ruby, target: target,
          rows: normalized, source_rubyv: source_rubyv, record_declarations: record_declarations,
          declared_exceptions: declared_exceptions, parameter_types: parameter_types)
        unless coverage_certificate.key?('rows') && normalize_rows(coverage_certificate.fetch('rows')) == normalized &&
               canonical_json(stringify(coverage_certificate)) == canonical_json(expected_coverage)
          return rejected('K_COVERAGE_CERTIFICATE_MISMATCH', 'coverage denominator or selected-source metadata differs from independently reparsed artifacts')
        end
        check_trees(source_view, output_view, normalized, source_k_tree: source_k_tree, reparsed_ir_tree: reparsed_ir_tree,
          source_ruby: source_ruby, generated_ruby: generated_ruby, timeout_seconds: timeout_seconds)
      rescue ArgumentError, KeyError, TypeError => error
        rejected('PRISM_NODE_CERTIFICATE_INVALID', error.message)
      rescue StandardError => error
        { status: 'UNKNOWN', valid: false, promotion_eligible: false,
          errors: [{ code: 'PRISM_BRIDGE_INTERNAL', message: "#{error.class}: #{error.message}" }] }
      end

      def trusted_lean_timeout(explicit)
        if explicit.nil?
          return 90 unless ENV.key?('RUBYVOW_LEAN_TIMEOUT_SECONDS')
          raw = ENV.fetch('RUBYVOW_LEAN_TIMEOUT_SECONDS')
          raise ArgumentError, 'bridge Lean environment timeout must be an integer between 90 and 600 seconds' unless raw.match?(/\A\d+\z/)
          timeout = Integer(raw, 10)
          raise ArgumentError, 'bridge Lean environment timeout must be between 90 and 600 seconds' unless timeout.between?(90, 600)
          return timeout
        end
        raw = explicit.to_s
        raise ArgumentError, 'bridge Lean timeout must be an integer between 1 and 600 seconds' unless raw.match?(/\A\d+\z/)
        timeout = Integer(raw, 10)
        raise ArgumentError, 'bridge Lean timeout must be between 1 and 600 seconds' unless timeout.between?(1, 600)
        timeout
      end
      def coverage_certificate_for(source_ruby:, emitted_ruby:, target:, rows:, source_rubyv: nil,
                                   record_declarations: {}, declared_exceptions: [], parameter_types: {})
        source_tree = selected_body(source_ruby, target)
        output_tree = selected_body(emitted_ruby, target)

        raise ArgumentError, 'coverage source and emitted target signatures differ' unless
          source_tree[1] == output_tree[1] && source_tree[4] == output_tree[4]
        source_context = normalization_context(source_tree[2], source_ruby,
          record_declarations: record_declarations, declared_exceptions: declared_exceptions, parameter_types: parameter_types)
        output_context = normalization_context(output_tree[2], emitted_ruby,
          record_declarations: record_declarations, declared_exceptions: declared_exceptions, parameter_types: parameter_types,
          reserved_local_names: source_context[:used_local_names])
        source_view = normalize_prism_body(source_tree[0], context: source_context, terminal: true)
        output_view = normalize_prism_body(output_tree[0], context: output_context, terminal: true)
        derived_source_rows = rows_for_view(source_view)
        derived_output_rows = rows_for_view(output_view)
        raise ArgumentError, 'coverage rows are not the exact selected source denominator' unless
          rows == derived_source_rows
        source_prism_rows = prism_inventory(source_tree[0], source_ruby.to_s)
        emitted_prism_rows = prism_inventory(output_tree[0], emitted_ruby.to_s)
        source_contract = source_rubyv && contract_metadata_from_rubyv(source_rubyv, target,
          record_declarations: record_declarations, declared_exceptions: declared_exceptions, parameter_types: parameter_types)
        metadata = {
          'target' => canonical_target(target, source_tree[1], parameter_kind: source_tree[4]),
          'record_declarations' => normalize_record_declarations(record_declarations),
          'declared_exceptions' => Array(declared_exceptions).map(&:to_s),
          'parameter_types' => parameter_types.to_h.transform_keys(&:to_s).transform_values(&:to_s).sort.to_h,
          'source_contract' => source_contract
        }
        {
          'schema' => 1,
          'target' => canonical_target(target, source_tree[1], parameter_kind: source_tree[4]),
          'source_parameters' => source_tree[1], 'emitted_parameters' => output_tree[1],
          'source_parameter_kind' => source_tree[4], 'emitted_parameter_kind' => output_tree[4],
          'source_prism_node_count' => prism_node_count(source_tree[0]),
          'emitted_prism_node_count' => prism_node_count(output_tree[0]),
          'source_prism_inventory_digest' => Digest::SHA256.hexdigest(canonical_json(source_prism_rows)),
          'emitted_prism_inventory_digest' => Digest::SHA256.hexdigest(canonical_json(emitted_prism_rows)),
          'k_node_count' => rows.length, 'emitted_semantic_node_count' => derived_output_rows.length,
          'source_paths_digest' => Digest::SHA256.hexdigest(JSON.generate(rows.map { |row| row['path'] })),
          'emitted_paths_digest' => Digest::SHA256.hexdigest(JSON.generate(derived_output_rows.map { |row| row['path'] })),
          'source_rows_digest' => Digest::SHA256.hexdigest(canonical_json(rows)),
          'emitted_rows_digest' => Digest::SHA256.hexdigest(canonical_json(derived_output_rows)),
          'source_exit_inventory' => syntax_exit_inventory(source_tree[0]),
          'emitted_exit_inventory' => syntax_exit_inventory(output_tree[0]),
          'semantic_exit_inventory' => semantic_exit_inventory(source_view),
          'metadata' => metadata,
          'metadata_digest' => Digest::SHA256.hexdigest(canonical_json(metadata)),
          'source_rubyv_digest' => source_rubyv && Digest::SHA256.hexdigest(source_rubyv.to_s.b),
          'rows' => rows, 'emitted_rows' => derived_output_rows,
          'source_prism_inventory' => source_prism_rows,
          'emitted_prism_inventory' => emitted_prism_rows
        }
      end

      # Check rows without source bytes. This is useful for the Lean bridge's
      # unit tests; release callers should use check_artifacts so producer
      # rows cannot stand in for Prism-derived observations.
      def check_rows(rows, timeout_seconds: 90)
        normalized = normalize_rows(rows)
        rejected('K_IR_DERIVATION_MISSING', 'rows alone cannot establish the source K and output IR derivations')
      rescue ArgumentError, KeyError, TypeError => error
        rejected('PRISM_NODE_CERTIFICATE_INVALID', error.message)
      end

      def check_trees(source_view, output_view, normalized, source_k_tree:, reparsed_ir_tree:, source_ruby: nil, generated_ruby: nil, timeout_seconds: 90)
        root = File.expand_path('../../..', __dir__)
        semantics_path = File.join(root, 'lean', 'RubyVow', 'KSemantics.lean')
        bridge_path = File.join(root, 'lean', 'RubyVow', 'PrismBridge.lean')
        semantics = File.read(semantics_path, encoding: 'UTF-8')
        bridge = File.read(bridge_path, encoding: 'UTF-8').sub(/^import RubyVow\.KSemantics\s*/, '')
        source = [semantics, bridge, emitted_certificate(source_view, output_view, source_k_tree, reparsed_ir_tree, normalized)].join("\n")
        lean = Lean.new.check(source, timeout_seconds: timeout_seconds)
        return { status: 'KERNEL_CHECKED', valid: true, promotion_eligible: false,
          candidate_only: true, row_count: normalized.length,
          source_bridge_expression: lean_expr(source_view), output_bridge_expression: lean_expr(output_view),
          source_ruby_digest: source_ruby && Digest::SHA256.hexdigest(source_ruby.to_s),
          emitted_ruby_digest: generated_ruby && Digest::SHA256.hexdigest(generated_ruby.to_s),
          bridge_model: 'Prism-supported normalized terms; source/output AST parsing is independently replayed in Ruby',
          node_certificate_digest: Digest::SHA256.hexdigest(JSON.generate(normalized)),
          lean_source_digest: Digest::SHA256.hexdigest(source), used_axioms: lean[:used_axioms], errors: [] } if lean[:valid]
        unavailable = lean[:failure_kind] == 'unavailable' || lean[:output].to_s.start_with?('Lean unavailable:')
        { status: unavailable ? 'UNKNOWN' : 'REJECTED',
          valid: false, promotion_eligible: false, candidate_only: true,
          row_count: normalized.length, lean_output: lean[:output], errors: [{
            code: unavailable ? 'LEAN_UNAVAILABLE' : 'LEAN_BRIDGE_REJECTED',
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
          when 'sequence' then "BridgeExpr.sequence #{lean_string(row['payload'])} #{child.fetch(0)} #{child.fetch(1)}"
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
        when 'sequence' then "BridgeExpr.sequence #{lean_string(view.fetch(:payload))} #{children.fetch(0)} #{children.fetch(1)}"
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

      def emitted_certificate(source_view, output_view, source_k_tree, reparsed_ir_tree, rows)
        source_expr = lean_expr(source_view)
        output_expr = lean_expr(output_view)
        k_expr = lean_k_control(source_k_tree)
        ir_expr = lean_ir_control(reparsed_ir_tree)
        lean_rows = rows.map do |row|
          "{ path := #{lean_nat_list(row['path'])}, childPaths := [#{row['child_paths'].map { |path| lean_nat_list(path) }.join(', ')}], astTag := .#{lean_tag(row['ast_tag'])}, kTag := .#{lean_tag(row['k_tag'])}, irTag := .#{lean_tag(row['ir_tag'])}, outputTag := .#{lean_tag(row['output_tag'])}, payload := #{lean_string(row['payload'])} }"
        end.join(', ')
        <<~LEAN
          open RubyVow.PrismBridge
          def prismCertificate : TranslationCertificate := {
            source := #{source_expr}, output := #{output_expr}, sourceK := #{k_expr},
            outputIR := #{ir_expr}, rows := [#{lean_rows}]
          }
          theorem prismCertificate_valid : certificateValid prismCertificate := by
            unfold certificateValid
            constructor
            · rfl
            constructor
            · rfl
            constructor
            · rfl
            constructor
            · rfl
            constructor
            · rfl
            · simp [prismCertificate]
          theorem prismCertificate_sound (functions : StaticCall) (environment : Environment) :
            evalK functions environment prismCertificate.sourceK =
              evalIR functions environment prismCertificate.outputIR ∧
            evalIR functions environment prismCertificate.outputIR =
              evalRuby functions environment (eraseIR prismCertificate.outputIR) :=
            translation_certificate_sound prismCertificate prismCertificate_valid functions environment
        LEAN
      end

      def lean_k_control(tree)
        raise ArgumentError, 'source K control tree must be a nonempty array' unless tree.is_a?(Array) && !tree.empty?
        case tree[0].to_s
        when 'expr' then lean_k_expr(tree.fetch(1))
        when 'let' then "KExpr.bind #{lean_string(tree.fetch(1).to_s)} (#{lean_k_expr(tree.fetch(2))}) (#{lean_k_control(tree.fetch(3))})"
        when 'ite' then "KExpr.branch (#{lean_k_expr(tree.fetch(1))}) (#{lean_k_control(tree.fetch(2))}) (#{lean_k_control(tree.fetch(3))})"
        else raise ArgumentError, "unsupported K control constructor #{tree[0].inspect}"
        end
      end

      def lean_ir_control(tree)
        raise ArgumentError, 'reparsed IR control tree must be a nonempty array' unless tree.is_a?(Array) && !tree.empty?
        case tree[0].to_s
        when 'expr' then lean_ir_expr(tree.fetch(1))
        when 'let' then "IRExpr.bind #{lean_string(tree.fetch(1).to_s)} (#{lean_ir_expr(tree.fetch(2))}) (#{lean_ir_control(tree.fetch(3))})"
        when 'ite' then "IRExpr.branch (#{lean_ir_expr(tree.fetch(1))}) (#{lean_ir_control(tree.fetch(2))}) (#{lean_ir_control(tree.fetch(3))})"
        else raise ArgumentError, "unsupported IR control constructor #{tree[0].inspect}"
        end
      end

      def lean_k_expr(tree)
        raise ArgumentError, 'source K expression tree must be a nonempty array' unless tree.is_a?(Array) && !tree.empty?
        case tree[0].to_s
        when 'int' then "KExpr.integer (#{Integer(tree.fetch(1))})"
        when 'bool' then "KExpr.boolean #{!!tree.fetch(1)}"
        when 'nil' then 'KExpr.nil'
        when 'var' then "KExpr.variable #{lean_string(tree.fetch(1).to_s)}"
        when 'pair' then "KExpr.pair (#{lean_k_expr(tree.fetch(1))}) (#{lean_k_expr(tree.fetch(2))})"
        when 'record' then lean_k_expr(encode_record_tree(tree.fetch(3)))
        when 'inline' then "KExpr.bind #{lean_string(tree.fetch(1).to_s)} (#{lean_k_expr(tree.fetch(2))}) (#{lean_k_expr(tree.fetch(3))})"
        when 'branch' then "KExpr.branch (#{lean_k_expr(tree.fetch(1))}) (#{lean_k_expr(tree.fetch(2))}) (#{lean_k_expr(tree.fetch(3))})"
        when 'first' then "KExpr.first (#{lean_k_expr(tree.fetch(1))})"
        when 'second' then "KExpr.second (#{lean_k_expr(tree.fetch(1))})"
        when 'field' then lean_k_expr(record_projection_tree(tree.fetch(3), Integer(tree.fetch(2))))
        when 'call' then "KExpr.call #{lean_string(tree.fetch(1).to_s)} (#{lean_k_expr(tree.fetch(2))})"
        when 'raise' then "KExpr.raise #{lean_string(tree.fetch(1).to_s)}"
        when 'unary' then "KExpr.#{unary_constructor(tree.fetch(1))} (#{lean_k_expr(tree.fetch(2))})"
        when 'binary' then "KExpr.#{binary_constructor(tree.fetch(1))} (#{lean_k_expr(tree.fetch(2))}) (#{lean_k_expr(tree.fetch(3))})"
        else raise ArgumentError, "unsupported K expression constructor #{tree[0].inspect}"
        end
      end

      def lean_ir_expr(tree)
        raise ArgumentError, 'reparsed IR expression tree must be a nonempty array' unless tree.is_a?(Array) && !tree.empty?
        tag = tree[0].to_s
        case tag
        when 'integer' then "IRExpr.integer (#{Integer(tree.fetch(1))})"
        when 'boolean' then "IRExpr.boolean #{!!tree.fetch(1)}"
        when 'nil' then 'IRExpr.nil'
        when 'variable'
          name = tree.fetch(1).to_s
          %w[true false].include?(name) ? "IRExpr.boolean #{name}" : "IRExpr.variable #{lean_string(name)}"
        when 'pair' then "IRExpr.pair (#{lean_ir_expr(tree.fetch(1))}) (#{lean_ir_expr(tree.fetch(2))})"
        when 'record' then lean_ir_expr(encode_record_tree(tree.fetch(3)))
        when 'inline' then "IRExpr.bind #{lean_string(tree.fetch(1).to_s)} (#{lean_ir_expr(tree.fetch(2))}) (#{lean_ir_expr(tree.fetch(3))})"
        when 'branch' then "IRExpr.branch (#{lean_ir_expr(tree.fetch(1))}) (#{lean_ir_expr(tree.fetch(2))}) (#{lean_ir_expr(tree.fetch(3))})"
        when 'first' then "IRExpr.first (#{lean_ir_expr(tree.fetch(1))})"
        when 'second' then "IRExpr.second (#{lean_ir_expr(tree.fetch(1))})"
        when 'field' then lean_ir_expr(record_projection_tree(tree.fetch(3), Integer(tree.fetch(2))))
        when 'call' then "IRExpr.call #{lean_string(tree.fetch(1).to_s)} (#{lean_ir_expr(tree.fetch(2))})"
        when 'raise' then "IRExpr.raise #{lean_string(tree.fetch(1).to_s)}"
        when 'unary' then "IRExpr.#{unary_constructor(tree.fetch(1))} (#{lean_ir_expr(tree.fetch(2))})"
        when 'binary' then "IRExpr.#{binary_constructor(tree.fetch(1))} (#{lean_ir_expr(tree.fetch(2))}) (#{lean_ir_expr(tree.fetch(3))})"
        when 'andThen' then "IRExpr.andThen (#{lean_ir_expr(tree.fetch(1))}) (#{lean_ir_expr(tree.fetch(2))})"
        when 'orElse' then "IRExpr.orElse (#{lean_ir_expr(tree.fetch(1))}) (#{lean_ir_expr(tree.fetch(2))})"
        else raise ArgumentError, "unsupported IR expression constructor #{tag.inspect}"
        end
      end

      def encode_record_tree(values)
        raise ArgumentError, 'record constructor has no fields' unless values.is_a?(Array) && !values.empty?
        return [:pair, values.first, [:nil]] if values.length == 1
        [:pair, values.first, encode_record_tree(values.drop(1))]
      end

      def record_projection_tree(record, index)
        raise ArgumentError, 'record projection index must be nonnegative' unless index >= 0
        selected = record
        index.times { selected = [:second, selected] }
        [:first, selected]
      end

      def unary_constructor(operator)
        { '!' => 'not', '-' => 'negate' }.fetch(operator.to_s) do
          raise ArgumentError, "unsupported unary operator #{operator.inspect}"
        end
      end

      def binary_constructor(operator)
        { '+' => 'add', '-' => 'subtract', '*' => 'multiply', '==' => 'equal', '!=' => 'notEqual',
          '<' => 'less', '<=' => 'lessEqual', '>' => 'greater', '>=' => 'greaterEqual',
          '&&' => 'andThen', '||' => 'orElse' }.fetch(operator.to_s) do
          raise ArgumentError, "unsupported binary operator #{operator.inspect}"
        end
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
        parameters = method.parameters
        requireds = Array(parameters&.requireds)
        keywords = Array(parameters&.keywords)
        valid_signature = parameters.nil? || (Array(parameters.optionals).empty? && Array(parameters.posts).empty? &&
          parameters.rest.nil? && parameters.keyword_rest.nil? && parameters.block.nil? &&
          !(requireds.any? && keywords.any?) && keywords.none? { |parameter| !parameter.is_a?(Prism::RequiredKeywordParameterNode) })
        raise ArgumentError, 'target method must use required positional or required keyword parameters only' unless valid_signature
        kind = if keywords.any?
                 'keywords'
               elsif requireds.any?
                 'positional'
               else
                 'none'
               end
        params = (keywords.any? ? keywords : requireds).map { |param| param.name.to_s }
        [method.body, params, class_node, bytes, kind]
      end

      def normalization_context(class_node, source, record_declarations: {}, declared_exceptions: [], parameter_types: {}, reserved_local_names: nil)
        methods = find_nodes(class_node&.body).select do |node|
          node.type == :def_node && node.receiver&.type == :self_node
        end.to_h { |method| [method.name.to_s, method] }
        records = record_declarations.to_h { |name, fields| [name.to_s, Array(fields).map(&:to_s)] }
        exceptions = Array(declared_exceptions).map(&:to_s)
        parameter_records = parameter_types.to_h.filter_map do |name, type|
          [name.to_s, type.to_s] if records.key?(type.to_s)
        end.to_h
        class_name = class_node && slice(source.to_s, class_node.constant_path.location)
        used_local_names = reserved_local_names || local_variable_names(source)
        { methods: methods, class_name: class_name, bindings: {}, stack: [], inline_count: 0,
          used_local_names: Array(used_local_names).map(&:to_s).uniq, source: source.to_s, records: records,
          declared_exceptions: exceptions, parameter_types: parameter_records, record_variables: {} }
      end

      def local_variable_names(source)
        root = Prism.parse(source.to_s).value
        return [] unless root
        names = []
        visit = lambda do |node|
          if %i[local_variable_read_node local_variable_write_node].include?(node.type)
            names << node.name.to_s
          end
          node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
        end
        visit.call(root)
        names.uniq
      end

      def fresh_inline_name(context, local)
        loop do
          context[:inline_count] += 1
          candidate = "__rubyvow_inline_#{context[:inline_count]}_#{local}"
          next if context[:used_local_names].include?(candidate)
          context[:used_local_names] << candidate
          return candidate
        end
      end

      def validate_record_runtime!(source, generated, declarations)
        declarations = stringify(declarations || {})
        return true if declarations.empty?
        raise ArgumentError, 'record declarations must map names to ordered field arrays' unless
          declarations.is_a?(Hash) && declarations.all? { |name, fields| name.match?(/\A[A-Z]\w*\z/) && fields.is_a?(Array) && fields.all? { |field| field.match?(/\A[a-z_]\w*\z/) } }
        expected = declarations.map { |name, fields| "#{name} = Data.define(#{fields.map { |field| ":#{field}" }.join(', ')})" }
        [source.to_s, generated.to_s].each do |bytes|
          raise ArgumentError, 'canonical record runtime is not bound to source and emitted artifact bytes' unless bytes.lines.first(expected.length).map(&:strip) == expected
        end
        true
      end

      def validate_exception_runtime!(source, generated, declarations)
        names = Array(declarations).map(&:to_s)
        raise ArgumentError, 'declared exceptions must be unique' unless names.uniq.length == names.length
        builtins = %w[ArgumentError TypeError RangeError RuntimeError StandardError NoMethodError ZeroDivisionError]
        custom = names.sort - builtins
        return true if custom.empty?
        invalid = custom.find { |name| !name.match?(/\A[A-Z]\w*\z/) }
        raise ArgumentError, "custom exception #{invalid.inspect} is outside the canonical runtime subset" if invalid
        [source.to_s, generated.to_s].each do |bytes|
          parsed = Prism.parse(bytes)
          raise ArgumentError, 'exception runtime artifact does not parse' unless parsed.success?
          top_level = parsed.value.statements&.body || []
          custom.each do |name|
            declarations = top_level.select do |node|
              node.is_a?(Prism::ClassNode) && node.constant_path.is_a?(Prism::ConstantReadNode) && node.constant_path.name.to_s == name
            end
            raise ArgumentError, "canonical exception runtime for #{name} is missing or duplicated" unless declarations.length == 1
            node = declarations.first
            body = node.body&.statements&.body || []
            superclass = node.superclass&.location&.slice
            expected = "class #{name} < StandardError\nend"
            raise ArgumentError, "canonical exception runtime for #{name} differs" unless body.empty? && superclass == 'StandardError' && node.location.slice.strip == expected
          end
        end
        true
      end

      def rows_for(selected, record_declarations: {}, declared_exceptions: [], parameter_types: {})
        body, = selected
        semantic = normalize_prism_body(body, context: normalization_context(selected[2], selected[3], record_declarations: record_declarations, declared_exceptions: declared_exceptions, parameter_types: parameter_types), terminal: true)
        rows_for_view(semantic)
      end

      def rows_for_view(semantic)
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

      def normalize_prism_body(node, context: nil, terminal: false)
        raise ArgumentError, 'method body is empty' unless node
        if node.type == :parentheses_node
          return normalize_prism_body(node.body, context: context, terminal: terminal)
        elsif node.type == :begin_node
          return normalize_prism_body(node.statements, context: context, terminal: terminal)
        elsif node.type == :statements_node
          statements = node.body.compact
          raise ArgumentError, 'method body is empty' if statements.empty?
          return normalize_statements(statements, context: context, terminal: terminal)
        end
        case node.type
        when :integer_node then view('integer', node.value.to_s, [])
        when :true_node then view('boolean', 'true', [])
        when :false_node then view('boolean', 'false', [])
        when :nil_node then view('nil', 'nil', [])
        when :local_variable_read_node
          name = context&.dig(:bindings, node.name.to_s) || node.name.to_s
          view('variable', name, [])
        when :local_variable_write_node
          name = context&.dig(:bindings, node.name.to_s) || node.name.to_s
          view('bind', name, [normalize_prism_body(node.value, context: context)])
        when :and_node then view('and_then', '&&', [normalize_prism_body(node.left, context: context), normalize_prism_body(node.right, context: context)])
        when :or_node then view('or_else', '||', [normalize_prism_body(node.left, context: context), normalize_prism_body(node.right, context: context)])
        when :if_node
          yes = node.statements ? normalize_prism_body(node.statements, context: context, terminal: true) : view('nil', 'nil', [])
          no = if node.subsequent
                 if node.subsequent.type == :else_node
                   normalize_prism_body(node.subsequent.statements, context: context, terminal: true)
                 else
                   normalize_prism_body(node.subsequent, context: context, terminal: true)
                 end
               else
                 view('nil', 'nil', [])
               end
          view('branch', 'if', [normalize_prism_body(node.predicate, context: context), yes, no])
        when :return_node
          args = Array(node.arguments&.arguments)
          return view('nil', 'nil', []) if args.empty?
          raise ArgumentError, 'return with multiple values is outside K' unless args.length == 1
          normalize_prism_body(args.first, context: context, terminal: true)
        when :call_node
          normalize_call(node, context: context)
        else
          raise ArgumentError, "unsupported Prism node #{node.type}"
        end
      end

      def normalize_statements(statements, context:, terminal:)
        return normalize_prism_body(statements.first, context: context, terminal: terminal) if statements.length == 1 && !statements.first.is_a?(Prism::LocalVariableWriteNode)
        if statements.length == 1 && statements.first.is_a?(Prism::LocalVariableWriteNode) && terminal
          return normalize_prism_body(statements.first.value, context: context, terminal: true)
        end
        first, *rest = statements
        if first.is_a?(Prism::IfNode) && !rest.empty? && (returned?(first.statements) || returned?(first.subsequent))
          yes = first.statements ? normalize_prism_body(first.statements, context: context, terminal: true) : view('nil', 'nil', [])
          no = if first.subsequent
                 normalize_prism_body(first.subsequent, context: context, terminal: true)
               else
                 normalize_statements(rest, context: context, terminal: true)
               end
          return view('branch', 'if', [normalize_prism_body(first.predicate, context: context), yes, no])
        end
        if first.is_a?(Prism::LocalVariableWriteNode)
          name = context&.dig(:bindings, first.name.to_s) || first.name.to_s
          if context && (record_type = infer_record_type(first.value, context))
            context[:record_variables][name] = record_type
          end
          body = normalize_statements(rest, context: context, terminal: terminal)
          return view('sequence', name, [normalize_prism_body(first.value, context: context), body])
        end
        raise ArgumentError, 'non-assignment statement sequencing is outside the closed bridge'
      end

      def returned?(node)
        return false unless node
        return node.body.any? { |child| returned?(child) } if node.type == :statements_node
        return true if node.type == :return_node
        return returned?(node.statements) if node.type == :else_node
        node.type == :if_node && (returned?(node.statements) || returned?(node.subsequent))
      end

      # Keep mutation failures actionable for conformance diagnostics. These
      # reason codes are derived only from the independently reparsed trees.
      def mismatch_reason(source_ast, source_rows, output_rows)
        output_at_path = output_rows.to_h { |row| [row['path'], row] }
        inverted_short_circuit = source_rows.any? do |row|
          output_tag = output_at_path.dig(row['path'], 'ast_tag')
          %w[and_then or_else].include?(row['ast_tag']) && %w[and_then or_else].include?(output_tag) &&
            row['ast_tag'] != output_tag
        end
        if inverted_short_circuit
          'PRISM_SHORT_CIRCUIT_INVERTED'
        elsif source_rows.any? { |row| row['ast_tag'] == 'raise' } && output_rows.none? { |row| row['ast_tag'] == 'raise' }
          'PRISM_EXCEPTION_SWALLOWED'
        elsif find_nodes(source_ast).any? { |node| node.type == :return_node }
          'PRISM_RETURN_OUTCOME_MISMATCH'
        else
          'PRISM_RESULT_SUBSTITUTED'
        end
      end

      def normalize_call(node, context: nil)
        name = node.name.to_s
        args = Array(node.arguments&.arguments)
        if OPERATORS.key?(name) && node.receiver && args.length == 1
          return view(OPERATORS.fetch(name), name, [normalize_prism_body(node.receiver, context: context), normalize_prism_body(args.first, context: context)])
        end
        if name == '-@' && node.receiver && args.empty?
          return view('negate', '-', [normalize_prism_body(node.receiver, context: context)])
        end
        if name == '!' && node.receiver && args.empty?
          return view('not', '!', [normalize_prism_body(node.receiver, context: context)])
        end
        if name == 'raise'
          if args.length == 1 && %i[constant_read_node constant_path_node].include?(args.first.type)
            exception_name = slice(context.fetch(:source), args.first.location)
            raise ArgumentError, "raise uses undeclared exception #{exception_name}" unless context.fetch(:declared_exceptions).include?(exception_name)
            return view('raise', exception_name, [])
          end
          raise ArgumentError, 'dynamic raise is outside the closed bridge'
        end
        record_receiver = unwrap_node(node.receiver) if node.receiver
        if record_receiver&.type == :constant_read_node && name == 'new' && context
          record_name = record_receiver.name.to_s
          fields = context[:records][record_name]
          raise ArgumentError, "record constructor #{record_name} is not declared" unless fields
          raise ArgumentError, "record constructor #{record_name} arity mismatch" unless args.length == fields.length
          values = args.map { |arg| normalize_prism_body(arg, context: context) }
          return encode_record_views(values)
        end
        if node.receiver && args.empty? && context
          constructor = unwrap_node(node.receiver)
          constructor_receiver = unwrap_node(constructor.receiver) if constructor&.type == :call_node
          if constructor&.type == :call_node && constructor.name.to_s == 'new' && constructor_receiver&.type == :constant_read_node
            record_name = constructor_receiver.name.to_s
            fields = context[:records][record_name]
            index = fields&.index(name)
            if index
              values = Array(constructor.arguments&.arguments).map { |arg| normalize_prism_body(arg, context: context) }
              raise ArgumentError, "record constructor #{record_name} arity mismatch" unless values.length == fields.length
              return project_record(encode_record_views(values), index)
            end
          end
          record_name = infer_record_type(node.receiver, context)
          fields = context[:records][record_name] if record_name
          index = fields&.index(name)
          if index
            return project_record(normalize_prism_body(node.receiver, context: context), index)
          end
        end
        static_receiver = node.receiver.nil? || node.receiver.type == :self_node ||
          (node.receiver.type == :constant_read_node && node.receiver.name.to_s == context&.dig(:class_name))
        if context && static_receiver && (helper = context[:methods][name])
          raise ArgumentError, "recursive static helper call #{name} is outside the closed bridge" if context[:stack].include?(name)
          params = Array(helper.parameters&.requireds).map { |param| param.name.to_s }
          parameters = helper.parameters
          supported_parameters = parameters.nil? || (parameters.keywords.empty? && parameters.optionals.empty? && parameters.posts.empty? && parameters.rest.nil? && parameters.keyword_rest.nil? && parameters.block.nil?)
          raise ArgumentError, "helper #{name} must use required positional parameters only" unless supported_parameters
          raise ArgumentError, "helper #{name} arity mismatch" unless params.length == args.length
          helper_names = []
          collect_names = lambda do |ast|
            if %i[local_variable_read_node local_variable_write_node].include?(ast.type)
              helper_names << ast.name.to_s
            end
            ast.child_nodes.compact.each { |child| collect_names.call(child) } if ast.respond_to?(:child_nodes)
          end
          collect_names.call(helper.body)
          alpha = helper_names.uniq.to_h do |local|
            [local, fresh_inline_name(context, local)]
          end
          params.each do |parameter|
            next if alpha.key?(parameter)
            alpha[parameter] = fresh_inline_name(context, parameter)
          end
          parameter_records = context[:parameter_types].dup
          params.each_with_index do |parameter, index|
            record_type = infer_record_type(args.fetch(index), context)
            parameter_records[alpha.fetch(parameter)] = record_type if record_type
          end
          child_context = context.merge(bindings: context[:bindings].merge(alpha),
            parameter_types: parameter_records, record_variables: context[:record_variables].dup,
            stack: context[:stack] + [name])
          arguments = args.map { |argument| normalize_prism_body(argument, context: context) }
          body = normalize_prism_body(helper.body, context: child_context, terminal: true)
          params.each_with_index.to_a.reverse_each do |(parameter, index)|
            body = view('sequence', alpha.fetch(parameter), [arguments.fetch(index), body])
          end
          return body
        end
        raise ArgumentError, "unsupported call #{name}" unless args.length <= 1
        children = []
        children << normalize_prism_body(node.receiver, context: context) if node.receiver
        children.concat(args.map { |arg| normalize_prism_body(arg, context: context) })
        view('call', name, children)
      end

      def infer_record_type(node, context)
        node = unwrap_node(node)
        return nil unless node
        if node.type == :call_node && node.name.to_s == 'new' && unwrap_node(node.receiver)&.type == :constant_read_node
          name = unwrap_node(node.receiver).name.to_s
          return name if context[:records].key?(name)
        elsif node.type == :local_variable_read_node
          name = context[:bindings][node.name.to_s] || node.name.to_s
          return context[:record_variables][name] || context[:parameter_types][name]
        elsif node.type == :call_node && node.receiver.nil? && (helper = context[:methods][node.name.to_s])
          return infer_record_type(helper.body, context)
        elsif node.type == :statements_node
          return infer_record_type(node.body.last, context)
        elsif node.type == :begin_node
          return infer_record_type(node.statements, context)
        elsif node.type == :parentheses_node
          return infer_record_type(node.body, context)
        end
        nil
      end

      def unwrap_node(node)
        loop do
          if node&.type == :parentheses_node
            node = node.body
          elsif node&.type == :statements_node && node.body.compact.length == 1
            node = node.body.compact.first
          else
            break
          end
        end
        node
      end

      def encode_record_views(values)
        raise ArgumentError, 'record constructor requires fields' if values.empty?
        return view('pair', 'pair', [values.first, view('nil', 'nil', [])]) if values.length == 1
        view('pair', 'pair', [values.first, encode_record_views(values.drop(1))])
      end

      def project_record(record, index)
        selected = record
        index.times { selected = view('second', 'second', [selected]) }
        view('first', 'first', [selected])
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

      def canonical_target(target, parameters, parameter_kind: nil)
        class_name, method_name = target_parts(target)
        { 'class_name' => class_name, 'method_name' => method_name, 'singleton' => true,
          'parameters' => Array(parameters).map(&:to_s), 'parameter_kind' => parameter_kind.to_s }
      end

      def normalize_record_declarations(declarations)
        stringify(declarations || {}).to_h do |name, fields|
          [name.to_s, Array(fields).map(&:to_s)]
        end.sort.to_h
      end

      def contract_metadata_from_rubyv(source, target, record_declarations:, declared_exceptions:, parameter_types:)
        bytes = source.to_s.dup.force_encoding(Encoding::UTF_8)
        raise ArgumentError, 'coverage source is not valid UTF-8' unless bytes.valid_encoding?
        parsed = Frontend::Source.new('coverage.rbv', bytes).parse
        raise ArgumentError, "coverage source parser rejected metadata: #{parsed.errors.map { |item| item[:code] }.join(',')}" unless parsed.errors.empty?
        method = parsed.methods.find { |item| item[:target] == target_parts(target).join('.') }
        raise ArgumentError, 'coverage source target is missing' unless method
        source_parameters = method[:params].to_h { |item| [item[:name].to_s, item[:type].to_s] }.sort.to_h
        supplied_parameters = parameter_types.to_h.transform_keys(&:to_s).transform_values(&:to_s).sort.to_h
        raise ArgumentError, 'coverage parameter type metadata differs from selected source' unless source_parameters == supplied_parameters
        source_records = parsed.records.to_h do |name, fields|
          [name.to_s, fields.map { |field| field[:name].to_s }]
        end
        raise ArgumentError, 'coverage record metadata differs from selected source' unless source_records == normalize_record_declarations(record_declarations)
        source_exceptions = method[:clauses].select { |item| item[:kind] == 'fails' }
          .flat_map { |item| item[:text].split(',').map(&:strip) }
        raise ArgumentError, 'coverage declared exception metadata differs from selected source' unless source_exceptions == Array(declared_exceptions).map(&:to_s)
        {
          'target' => method[:target], 'mode' => method[:mode], 'return_type' => method[:return_type].to_s,
          'return_ownership' => method[:return_ownership], 'parameters' => source_parameters,
          'clauses' => method[:clauses].reject { |item| item[:kind] == 'pure' }.map { |item| [item[:kind].to_s, item[:text].to_s] },
          'records' => source_records, 'declared_exceptions' => source_exceptions
        }
      end

      def prism_node_count(node)
        return 0 unless node&.respond_to?(:child_nodes)
        1 + node.child_nodes.compact.sum { |child| prism_node_count(child) }
      end

      def prism_inventory(node, source)
        rows = []
        visit = lambda do |child, path|
          return unless child&.respond_to?(:child_nodes)
          children = child.child_nodes.compact
          location = child.location
          rows << {
            'path' => path,
            'child_paths' => children.each_index.map { |index| path + [index] },
            'ast_tag' => child.type.to_s,
            'position' => { 'start_offset' => location.start_offset, 'end_offset' => location.end_offset },
            'content' => source.byteslice(location.start_offset...location.end_offset).to_s
          }
          children.each_with_index { |nested, index| visit.call(nested, path + [index]) }
        end
        visit.call(node, [])
        rows
      end

      def syntax_exit_inventory(node)
        exits = { 'return' => 0, 'raise' => [] }
        walk = lambda do |child|
          return unless child&.respond_to?(:child_nodes)
          exits['return'] += 1 if child.type == :return_node
          if child.type == :call_node && child.name == :raise
            exception = child.arguments&.arguments&.first
            name = exception&.location&.slice
            exits['raise'] << (name || 'dynamic')
          end
          child.child_nodes.compact.each { |nested| walk.call(nested) }
        end
        walk.call(node)
        { 'return_count' => exits['return'], 'raise_names' => exits['raise'].sort }
      end

      def semantic_exit_inventory(view)
        raises = []
        walk = lambda do |node, path|
          raises << { 'path' => path, 'exception' => node[:payload] } if node[:tag] == 'raise'
          node[:children].each_with_index { |child, index| walk.call(child, path + [index]) }
        end
        walk.call(view, [])
        { 'normal_result_present' => raises.length < count_semantic_paths(view), 'raise_paths' => raises }
      end

      def count_semantic_paths(view)
        return 0 if view[:tag] == 'raise'
        return count_semantic_paths(view[:children][1]) + count_semantic_paths(view[:children][2]) if view[:tag] == 'branch'
        return view[:children].sum { |child| count_semantic_paths(child) } if view[:children].any?
        1
      end

      def canonical_json(value)
        JSON.generate(sort_json(value))
      end

      def sort_json(value)
        case value
        when Hash then value.to_h { |key, item| [key.to_s, sort_json(item)] }.sort.to_h
        when Array then value.map { |item| sort_json(item) }
        else value
        end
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
