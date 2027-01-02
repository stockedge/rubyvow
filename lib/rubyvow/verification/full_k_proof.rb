# frozen_string_literal: true

require 'digest'
require 'json'
require_relative '../frontend/source'
require_relative '../ir/expression'
require_relative '../ir/ruby_flow'
require_relative 'k_correspondence'
require_relative 'prism_bridge'
require_relative 'lean'

module RubyVow
  module Verification
    # Independent, bounded proof producer for the total integer expression K
    # subset. It reparses the contract, asks KCorrespondence to reconstruct the
    # source/IR/Ruby terms, and emits a Lean certificate consumed by
    # fullK_accept_sound and fullK_accept_three_way_observation_correspondence. A successful result is a proof result only; it does
    # not carry approval or release-promotion authority.
    module FullKProof
      module_function

      DEFAULT_LEAN_TIMEOUT_SECONDS = 90
      MAX_LOCAL_LEAN_TIMEOUT_SECONDS = 600

      def prove(path, lean_timeout_seconds: nil)
        timeout = resolve_lean_timeout(lean_timeout_seconds)
        source_stat = File.lstat(path)
        return rejected('SOURCE_FILE_INVALID', 'source must be a non-symlink regular file') unless source_stat.file? && !source_stat.symlink?
        source_bytes = File.binread(path)
        source = source_bytes.dup.force_encoding(Encoding::UTF_8)
        return rejected('SOURCE_ENCODING', 'source is not valid UTF-8') unless source.valid_encoding?
        prism_inventory = prism_contract_inventory(source)
        frontend = Frontend::Source.new(path, source).parse
        return rejected('SOURCE_PARSE', frontend.errors.map { |item| item[:code] }.join(',')) unless frontend.errors.empty?
        methods = frontend.methods.select { |method| %w[verified total].include?(method[:mode]) }
        return rejected('TARGET_COVERAGE', 'proof producer requires at least one verified target') if methods.empty?
        coverage_inventory = source_coverage_inventory(source)

        targets = methods.map { |method| method[:target] }
        return rejected('TARGET_COVERAGE', 'targets must be unique') unless targets.uniq.length == targets.length
        expected_inventory = methods.to_h do |method|
          [method[:target], {
            clauses: method[:clauses].reject { |item| item[:kind] == 'pure' }.map do |item|
              item[:kind] == 'ensures_on' ? [item[:kind], item[:exception], item[:text]] : [item[:kind], item[:text]]
            end,
            singleton: method[:singleton],
            mode: method[:mode],
            params: method[:params].map { |item| [item[:name], item[:type]] },
            return_type: method[:return_type], body: method[:body].strip,
            declared_exceptions: method[:exceptions].keys.map(&:to_s).sort,
            records: method[:records].to_h { |name, fields| [name.to_s, fields.map { |field| [field[:name].to_s, field[:type].to_s] }] }.sort.to_h
          }]
        end
        return rejected('PRISM_SPEC_MISMATCH', 'raw Prism target, receiver, signature, clauses, or body differs from the frontend-derived proof input') unless
          prism_inventory == expected_inventory
        results = methods.map { |method| prove_method(source, path, method, lean_timeout_seconds: timeout.fetch(:seconds)) }
        results.each { |result| result[:proof_environment] = timeout }
        return rejected('SOURCE_CHANGED_DURING_PROOF', 'source bytes changed while proof was being produced') unless Digest::SHA256.file(path).hexdigest == Digest::SHA256.hexdigest(source_bytes)
        failed = results.reject { |item| item[:status] == 'PROVED' }
        return { status: failed.any? { |item| item[:status] == 'UNKNOWN' } ? 'UNKNOWN' : 'REJECTED', complete: false, independent_checker: true,
          promotion_eligible: false, targets: targets, methods: results,
          source_coverage_inventory: coverage_inventory.fetch(:rows), source_coverage_digest: coverage_inventory.fetch(:digest),
          proof_environment: timeout,
          errors: failed.flat_map { |item| item[:errors] } } unless failed.empty?

        tcb = %w[Prism RubyVow.FullKProof.contract_encoder RubyVow.KCorrespondence RubyVow.PrismBridge Lean.kernel CRuby.parser_model]
        if results.any? { |item| item[:proof].to_s.include?('typed_accept_translation_sound rubyvowTranslation rubyvowTranslationValid') }
          tcb << 'RubyVow.AcceptanceSoundness.typed_accept_translation_sound'
        end
        { status: 'PROVED', complete: true, independent_checker: true,
          replay_result: 'PROVED', promotion_eligible: false, targets: targets,
          source_coverage_inventory: coverage_inventory.fetch(:rows), source_coverage_digest: coverage_inventory.fetch(:digest),
          source_digest: Digest::SHA256.hexdigest(source_bytes), methods: results,
          proof_environment: timeout,
          proof_digest: Digest::SHA256.hexdigest(results.map { |item| item[:proof_digest] }.join("\n")),
          tcb: tcb, errors: [] }
      rescue StandardError => error
        rejected(error.message.start_with?('LEAN_TIMEOUT_INVALID:') ? 'LEAN_TIMEOUT_INVALID' : 'FULL_K_PROOF_FAILED', error.message)
      end

      # Source coverage is a separate AST-derived ledger. Each key binds the
      # selected target, syntax kind, exact position/content, path predicate,
      # callee or exit kind, and active dialect. Proof and replay consumers
      # compare this entire ledger; producer-supplied key lists are not its
      # authority.
      def source_for_prism_coverage(source)
        source.to_s.lines.map do |line|
          match = line.match(/\A([ \t]*)(?:verified|total)\s+def\s+(self\.)?([A-Za-z_]\w*[!?=]?)(\[[^\]]*\])?\s*(?:\((.*?)\))?\s*(?:->\s*([^ \t\r\n]+))?([ \t]*)(\r?\n)?\z/)
          next line unless match
          _indentation, receiver, name, _type_parameters, parameter_text = match.captures
          parameters = parameter_text.to_s.split(',').map { |parameter| parameter.strip.split(':', 2).first.to_s.strip }.reject(&:empty?)
          original = line.sub(/\r?\n\z/, '')
          def_offset = original.index(/\bdef\b/)
          prefix = original.byteslice(0, def_offset).to_s.gsub(/[^ \t]/, ' ')
          replacement = "#{prefix}def #{receiver}#{name}(#{parameters.join(', ')})"
          next line if replacement.bytesize > original.bytesize
          replacement.ljust(original.bytesize, ' ') + (match[8] || '')
        end.join
      end

      def source_coverage_inventory(source)
        source = source.to_s
        parsed = Prism.parse(source_for_prism_coverage(source))
        raise ArgumentError, 'PRISM_PARSE_FAILED' unless parsed.value
        dialect = source_dialect(source)
        rows = []
        operators = %i[+ - * / % ** == != < <= > >= <=> === =~ !~ [] []= ! ~ +@ -@ && || & | ^ << >> **]
        add_row = lambda do |target:, kind:, node:, content:, path:, exit_kind: nil, callee: nil, node_tag: nil|
          offset = node.location.start_offset
          before = source.byteslice(0, offset).to_s
          line = before.count("\n") + 1
          column = before.bytesize - (before.rindex("\n") || -1) - 1
          value = {
            'target' => target, 'kind' => kind, 'dialect' => dialect,
            'position' => { 'offset' => offset, 'line' => line, 'column' => column },
            'content' => content.to_s, 'path' => path, 'node_tag' => node_tag,
            'exit_kind' => exit_kind, 'callee' => callee
          }
          key_material = JSON.generate(value.sort.to_h)
          value['key'] = "#{target}:#{kind}:#{offset}:#{Digest::SHA256.hexdigest(key_material)}"
          rows << value
        end
        visit = lambda do |node, namespace|
          return unless node.respond_to?(:type)
          if node.type == :class_node
            name = node.constant_path.location.slice
            visit.call(node.body, namespace.empty? ? name : "#{namespace}::#{name}")
            return
          end
          if node.type == :module_node
            name = node.constant_path.location.slice
            visit.call(node.body, namespace.empty? ? name : "#{namespace}::#{name}")
            return
          end
          definition = if node.type == :call_node && %i[verified total].include?(node.name)
                         node.arguments&.arguments&.find { |child| child.type == :def_node }
                       elsif node.is_a?(Prism::DefNode)
                         node
                       end
          if definition
              receiver = definition.receiver&.location&.slice
              target = [namespace.empty? ? nil : namespace, receiver ? '.' : '#', definition.name].compact.join
              lambda_node = Array(definition.body&.body).find { |child| child.is_a?(Prism::LambdaNode) }
              statements = if node.is_a?(Prism::DefNode)
                             Array(definition.body&.body).compact
                           else
                             Array(lambda_node&.body&.body).compact
                           end
              clause_names = %i[pure requires ensures fails ensures_on no_raise decreases ensures_commit ensures_rollback]
              statements.each do |statement|
                next unless statement.is_a?(Prism::CallNode) && statement.receiver.nil? && clause_names.include?(statement.name)
                add_row.call(target: target, kind: 'clause', node: statement,
                  content: statement.location.slice.strip, path: [], callee: statement.name.to_s)
              end
              executable = statements.reject do |statement|
                statement.is_a?(Prism::CallNode) && statement.receiver.nil? && clause_names.include?(statement.name)
              end
              signature = source.lines[definition.location.start_line - 1].to_s.strip.sub(/\A(?:verified|total)\s+/, '')
              add_row.call(target: target, kind: 'method', node: definition, content: signature,
                path: [], callee: target)
              walk_calls = lambda do |value, path|
                return unless value.respond_to?(:type)
                if value.is_a?(Prism::CallNode) && value.name != :raise && !operators.include?(value.name)
                  callee = [value.receiver&.location&.slice, value.name].compact.join(value.receiver ? '.' : '')
                  add_row.call(target: target, kind: 'callee', node: value,
                    content: value.location.slice.strip, path: path, callee: callee)
                end
                value.compact_child_nodes.each { |child| walk_calls.call(child, path) } if value.respond_to?(:compact_child_nodes)
              end
              walk_ast = nil
              walk_ast = lambda do |value, path|
                return unless value.respond_to?(:type)
                add_row.call(target: target, kind: 'node', node: value,
                  content: value.location.slice.strip, path: path, node_tag: value.type.to_s)
                if value.is_a?(Prism::IfNode)
                  condition = value.predicate.location.slice.strip
                  walk_ast.call(value.predicate, path)
                  then_path = path + [{ 'condition' => condition, 'branch' => 'true' }]
                  else_path = path + [{ 'condition' => condition, 'branch' => 'false' }]
                  Array(value.statements&.body).compact.each { |child| walk_ast.call(child, then_path) }
                  if value.subsequent.is_a?(Prism::ElseNode)
                    walk_ast.call(value.subsequent, else_path)
                  elsif value.subsequent
                    walk_ast.call(value.subsequent, else_path)
                  end
                elsif value.is_a?(Prism::ElseNode)
                  Array(value.statements&.body).compact.each { |child| walk_ast.call(child, path) }
                else
                  value.compact_child_nodes.each { |child| walk_ast.call(child, path) } if value.respond_to?(:compact_child_nodes)
                end
              end
              executable.each { |statement| walk_ast.call(statement, []) }
              process_sequence = nil
              process_sequence = lambda do |sequence, path, fallback_node|
                sequence = Array(sequence).compact
                if sequence.empty?
                  add_row.call(target: target, kind: 'exit', node: fallback_node,
                    content: 'implicit normal exit', path: path, exit_kind: 'normal') if fallback_node
                  next
                end
                first, *rest = sequence
                if first.is_a?(Prism::ReturnNode)
                  add_row.call(target: target, kind: 'exit', node: first,
                    content: first.location.slice.strip, path: path, exit_kind: 'return')
                  walk_calls.call(first, path)
                elsif first.is_a?(Prism::CallNode) && first.receiver.nil? && first.name == :raise
                  raised_expression = first.arguments&.arguments&.first&.location&.slice&.strip
                  add_row.call(target: target, kind: 'exit', node: first,
                    content: first.location.slice.strip, path: path, exit_kind: 'raise', callee: raised_expression)
                elsif first.is_a?(Prism::IfNode)
                  condition = first.predicate.location.slice.strip
                  then_path = path + [{ 'condition' => condition, 'branch' => 'true' }]
                  else_path = path + [{ 'condition' => condition, 'branch' => 'false' }]
                  walk_calls.call(first.predicate, path)
                  process_sequence.call(Array(first.statements&.body) + rest, then_path, first)
                  if first.subsequent.is_a?(Prism::ElseNode)
                    process_sequence.call(Array(first.subsequent.statements&.body) + rest, else_path, first)
                  elsif first.subsequent.is_a?(Prism::IfNode)
                    process_sequence.call([first.subsequent] + rest, else_path, first)
                  else
                    process_sequence.call(rest, else_path, first)
                  end
                else
                  walk_calls.call(first, path)
                  if rest.empty?
                    add_row.call(target: target, kind: 'exit', node: first,
                      content: first.location.slice.strip, path: path, exit_kind: 'normal')
                  else
                    process_sequence.call(rest, path, fallback_node)
                  end
                end
              end
              process_sequence.call(executable, [], executable.last)
              return
          else
            node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
          end
        end
        parsed.value.compact_child_nodes.each { |node| visit.call(node, '') }
        keys = rows.map { |row| row.fetch('key') }
        raise ArgumentError, 'SOURCE_COVERAGE_DUPLICATE' unless keys.uniq.length == keys.length
        rows.sort_by! { |row| row.fetch('key') }
        canonical_rows = rows.map { |row| row.sort.to_h }
        { rows: rows, digest: Digest::SHA256.hexdigest(JSON.generate(canonical_rows)) }
      end

      def source_dialect(source)
        lines = source.to_s.lines
        index = 0
        index += 1 if lines[index]&.start_with?('#!')
        index += 1 while index < lines.length && lines[index].match?(/\A[ \t]*#.*(?:coding|encoding|frozen_string_literal|warn_indent|shareable_constant_value)[ \t]*:/i)
        match = lines[index]&.match(/\A[ \t]*# rubyvow:[ \t]*([^ \t\r\n]+)[ \t]*(?:\r?\n)?\z/)
        match && match[1]
      end

      def resolve_lean_timeout(explicit, environment: ENV)
        value = explicit
        source = 'explicit'
        if value.nil?
          value = environment['RUBYVOW_LEAN_TIMEOUT_SECONDS']
          source = 'environment' if value && !value.empty?
        end
        return { seconds: DEFAULT_LEAN_TIMEOUT_SECONDS, source: 'default' } if value.nil? || value == ''

        seconds = value.is_a?(Integer) ? value : Integer(value, 10)
        unless seconds.between?(DEFAULT_LEAN_TIMEOUT_SECONDS, MAX_LOCAL_LEAN_TIMEOUT_SECONDS)
          raise ArgumentError, "LEAN_TIMEOUT_INVALID: expected #{DEFAULT_LEAN_TIMEOUT_SECONDS}..#{MAX_LOCAL_LEAN_TIMEOUT_SECONDS} seconds"
        end
        { seconds: seconds, source: source }
      rescue ArgumentError => error
        raise if error.message.start_with?('LEAN_TIMEOUT_INVALID:')
        raise ArgumentError, "LEAN_TIMEOUT_INVALID: timeout must be an integer (#{error.message})"
      end

      # Assemble a separate schema-3 proof report from the trusted proof path
      # and freshly generated Core translation material. Core's report and
      # status are left untouched; this report is eligible only for subsequent
      # protected approval and independent replay.
      def release_report(path, repository_root: File.expand_path('../../..', __dir__))
        require_relative '../core' unless defined?(RubyVow::Core)
        root = File.realpath(repository_root)
        source_path = File.realpath(path)
        return rejected('SOURCE_OUTSIDE_REPOSITORY', 'release proof source must be inside repository root') unless source_path.start_with?(root + File::SEPARATOR)
        proof = prove(source_path)
        return proof unless proof[:status] == 'PROVED' && proof[:complete] == true

        raw = Core.check(source_path)
        return rejected('CORE_TRANSLATION_UNAVAILABLE', 'Core did not produce complete translation material') unless
          raw.is_a?(Hash) && raw[:errors].empty? && raw[:translation_checks].length == proof[:targets].length
        proof_by_target = proof[:methods].to_h { |item| [item[:target], item] }
        obligations = raw[:obligations].map do |obligation|
          target = obligation[:id].to_s.split(':ensures:', 2).first
          method_proof = proof_by_target[target]
          return rejected('PROOF_OBLIGATION_COVERAGE', "no trusted proof for #{obligation[:id]}") unless method_proof && method_proof[:status] == 'PROVED'
          ordinal = obligation[:id].split(':ensures:', 2).last.to_i
          return rejected('PROOF_OBLIGATION_COVERAGE', "invalid obligation ordinal #{obligation[:id]}") unless ordinal.positive?
          evidence = (obligation[:evidence] || {}).merge(
            lean_source: method_proof.fetch(:proof), lean_valid: true,
            used_axioms: method_proof.fetch(:used_axioms),
            approved_axiom_types: Verification::Lean::APPROVED_AXIOM_TYPES,
            proof_producer: 'full_k_accept_sound', full_k_proof_digest: method_proof.fetch(:proof_digest))
          obligation.merge(status: 'PROVED', backend: 'lean', assurance: 'full_k_accept_sound_kernel_proof',
            basis: 'relative_to_tcb', evidence: evidence,
            axioms: method_proof.fetch(:used_axioms),
            artifact_digest: Digest::SHA256.hexdigest(method_proof.fetch(:proof)))
        end
        targets = raw[:target]
        return rejected('PROOF_TARGET_COVERAGE', 'trusted proof targets differ from Core targets') unless targets.sort == proof[:targets].sort
        checks = raw[:translation_checks].map do |check|
          method_proof = proof_by_target.fetch(check[:target])
          check.merge(status: 'PROVED', full_k_proof_digest: method_proof.fetch(:proof_digest),
            bridge_status: method_proof.fetch(:bridge_status))
        end
        manifest_path = source_path.delete_prefix(root + File::SEPARATOR).tr('\\', '/')
        ids = obligations.map { |item| item[:id] }
        report = raw.merge(
          run_id: Digest::SHA256.hexdigest("#{source_path}\0#{proof[:proof_digest]}\0#{raw[:checker_digest]}")[0, 24],
          input_manifest: [{ path: manifest_path, digest: proof[:source_digest] }],
          obligations: obligations, expected_keys: ids, checked_keys: ids,
          proof_ref: obligations.map { |item| { obligation_id: item[:id], artifact_digest: item[:artifact_digest] } },
          status: 'PROVED', errors: [], translation_checks: checks,
          translation_proved: true, translation_complete: true,
          independent_checker: true, complete: true, replay_result: 'PROVED',
          promotion_eligible: false,
          full_k_proof: proof,
          tcb: (Array(raw[:tcb]) + Array(proof[:tcb])).uniq)
        report
      rescue Errno::ENOENT, ArgumentError => error
        rejected('RELEASE_REPORT_FAILED', error.message)
      end

      def prism_contract_inventory(source)
        parsed = Prism.parse(source)
        raise ArgumentError, 'PRISM_PARSE_FAILED' unless parsed.value
        declared_exceptions = Array(parsed.value.statements&.body).filter_map do |statement|
          next unless statement.is_a?(Prism::CallNode) && statement.receiver.nil? && statement.name == :exception
          exception = statement.arguments&.arguments&.first
          exception&.location&.slice
        end.sort
        record_declarations = Array(parsed.value.statements&.body).filter_map do |statement|
          next unless statement.is_a?(Prism::CallNode) && statement.receiver.nil? && statement.name == :record
          record = statement.arguments&.arguments&.first
          next unless record.is_a?(Prism::CallNode) && record.receiver.nil? && record.arguments
          fields = Array(record.arguments.arguments).flat_map do |argument|
            next [] unless argument.is_a?(Prism::KeywordHashNode)
            argument.elements.map do |association|
              next unless association.is_a?(Prism::AssocNode) && association.key.is_a?(Prism::SymbolNode)
              [association.key.location.slice.delete_suffix(':').to_s, association.value.location.slice.to_s]
            end.compact
          end
          [record.name.to_s, fields]
        end.sort.to_h
        inventory = {}
        visit = lambda do |node, namespace|
          return unless node.respond_to?(:type)
          if node.type == :class_node
            name = node.constant_path.location.slice
            nested = namespace.empty? ? name : "#{namespace}::#{name}"
            visit.call(node.body, nested)
            return
          end
          if node.type == :module_node
            name = node.constant_path.location.slice
            nested = namespace.empty? ? name : "#{namespace}::#{name}"
            visit.call(node.body, nested)
            return
          end
          if node.type == :call_node && %i[verified total].include?(node.name)
            definition = node.arguments&.arguments&.find { |child| child.type == :def_node }
            if definition
              receiver = definition.receiver&.location&.slice
              separator = receiver ? '.' : '#'
              target = [namespace.empty? ? nil : namespace, separator, definition.name].compact.join
              clauses = []
              walk = lambda do |child|
                return unless child.respond_to?(:type)
                if child.type == :call_node && %i[requires ensures fails].include?(child.name)
                  values = Array(child.arguments&.arguments).map { |argument| argument.location.slice.strip }
                  clauses << [child.name.to_s, values.join(', ')]
                elsif child.type == :call_node && child.name == :ensures_on
                  values = Array(child.arguments&.arguments).map { |argument| argument.location.slice.strip }
                  clauses << ['ensures_on', values.fetch(0), values.fetch(1)]
                elsif child.type == :call_node && child.name == :no_raise
                  clauses << ['no_raise', '']
                else
                  child.compact_child_nodes.each { |nested| walk.call(nested) } if child.respond_to?(:compact_child_nodes)
                end
              end
              walk.call(definition.body)
              params = prism_parameter_inventory(definition.parameters)
              return :invalid unless params
              body_statements = Array(definition.body&.body).compact
              lambda_body = body_statements.find { |child| child.is_a?(Prism::LambdaNode) }
              return :invalid unless lambda_body && body_statements.all? { |child| child.equal?(lambda_body) || child.is_a?(Prism::DefNode) }
              return_type = Array(lambda_body.parameters&.parameters&.requireds).map do |parameter|
                parameter.name.to_s
              end
              return :invalid unless return_type.length == 1
              statements = Array(lambda_body.body&.body).compact
              executable = statements.reject do |statement|
                statement.is_a?(Prism::DefNode) ||
                  (statement.is_a?(Prism::CallNode) &&
                    (%i[pure requires ensures decreases fails no_raise].include?(statement.name) || statement.name == :ensures_on))
              end
              return :invalid unless executable.length == 1
              body = executable.first.location.slice.lines.map(&:strip).join("\n").strip
              return :duplicate if inventory.key?(target)
              inventory[target] = {
                clauses: clauses, singleton: !receiver.nil?, params: params,
                declared_exceptions: declared_exceptions,
                records: record_declarations,
                return_type: return_type.first, body: body, mode: node.name.to_s
              }
              return
            end
          end
          node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
        end
        parsed.value.compact_child_nodes.each { |node| visit.call(node, '') }
        inventory
      end

      def prism_parameter_inventory(parameters)
        return [] unless parameters
        return nil unless Array(parameters.requireds).empty? && Array(parameters.optionals).empty? &&
          Array(parameters.posts).empty? && parameters.rest.nil? && parameters.keyword_rest.nil? && parameters.block.nil?

        Array(parameters.keywords).map do |parameter|
          return nil unless parameter.is_a?(Prism::OptionalKeywordParameterNode) && parameter.value
          type_node = parameter.value
          type = if type_node.is_a?(Prism::ConstantReadNode)
                   type_node.name.to_s
                 elsif type_node.is_a?(Prism::ConstantPathNode)
                   type_node.location.slice
                 end
          return nil unless type
          [parameter.name.to_s, type]
        end
      end

      # Convert the separate raw-Prism inventory into the narrow representation
      # consumed by the contract encoder. This is intentionally fed by the
      # independently walked Prism tree, not Frontend::Source method objects.
      def prism_method_contract(row)
        clauses = row.fetch(:clauses).map do |clause|
          if clause.first == 'ensures_on'
            { kind: 'ensures_on', exception: clause.fetch(1), text: clause.fetch(2) }
          else
            { kind: clause.first, text: clause.fetch(1) }
          end
        end
        records = row.fetch(:records).to_h do |name, fields|
          [name, fields.map { |field, type| { name: field, type: type } }]
        end
        { params: row.fetch(:params).map { |name, type| { name: name, type: type } },
          clauses: clauses, records: records }
      end

      def prism_k_expression_term(body, row)
        prism_k_expression_tree(body, row)
      end

      def prism_k_expression_tree(body, row)
        parsed = Prism.parse(body.to_s)
        raise ArgumentError, 'PRISM_SOURCE_EXPRESSION_INVALID' unless parsed.success?
        statements = Array(parsed.value.statements&.body).compact
        raise ArgumentError, 'PRISM_SOURCE_EXPRESSION_ARITY' unless statements.length == 1
        prism_k_node_term(statements.first, row, tail: true)
      end

      def prism_identifier_names(source)
        root = Prism.parse(source.to_s).value
        return [] unless root
        names = []
        visit = lambda do |node|
          if node.is_a?(Prism::LocalVariableReadNode) || node.is_a?(Prism::LocalVariableWriteNode)
            names << node.name.to_s
          end
          node.child_nodes.compact.each { |child| visit.call(child) } if node.respond_to?(:child_nodes)
        end
        visit.call(root)
        names.uniq
      end

      def prism_k_node_term(node, row, tail: false, renames: {}, call_stack: [], inline_state: nil)
        inline_state ||= { counter: 0, used: Array(row[:inline_reserved_names]).map(&:to_s).dup }
        case node
        when Prism::IntegerNode then ".integer (#{node.value})"
        when Prism::TrueNode then '.boolean true'
        when Prism::FalseNode then '.boolean false'
        when Prism::NilNode then '.nil'
        when Prism::LocalVariableReadNode
          renames.fetch(node.name.to_s) { ".variable #{lean_string(node.name.to_s)}" }
        when Prism::ParenthesesNode
          statements = Array(node.body&.body).compact
          raise ArgumentError, 'PRISM_PARENTHESES_ARITY' unless statements.length == 1
          prism_k_node_term(statements.first, row, tail: tail, renames: renames, call_stack: call_stack, inline_state: inline_state)
        when Prism::ReturnNode
          arguments = Array(node.arguments&.arguments)
          raise ArgumentError, 'PRISM_RETURN_ARITY' unless arguments.length == 1
          raise ArgumentError, 'PRISM_NONTERMINAL_RETURN' unless tail
          prism_k_node_term(arguments.first, row, renames: renames, call_stack: call_stack, inline_state: inline_state)
        when Prism::IfNode
          yes = Array(node.statements&.body).compact
          no = node.subsequent.is_a?(Prism::ElseNode) ? Array(node.subsequent.statements&.body).compact : []
          raise ArgumentError, 'PRISM_BRANCH_EMPTY' if yes.empty? || no.length > 1 || yes.length > 1
          yes_term = prism_k_node_term(yes.first, row, tail: tail, renames: renames, call_stack: call_stack, inline_state: inline_state)
          no_term = no.empty? ? '.nil' : prism_k_node_term(no.first, row, tail: tail, renames: renames, call_stack: call_stack, inline_state: inline_state)
          ".branch (#{prism_k_node_term(node.predicate, row, renames: renames, call_stack: call_stack, inline_state: inline_state)}) (#{yes_term}) (#{no_term})"
        when Prism::CallNode
          if node.receiver.nil? && node.arguments.nil?
            return renames.fetch(node.name.to_s) { ".variable #{lean_string(node.name.to_s)}" }
          end
          if node.name == :raise && node.receiver.nil?
            argument = Array(node.arguments&.arguments).first
            raise ArgumentError, 'PRISM_RAISE_ARGUMENT' unless argument.is_a?(Prism::ConstantReadNode)
            return ".raise #{lean_string(argument.name.to_s)}"
          end
          operators = { :+ => 'add', :- => 'subtract', :* => 'multiply', :== => 'equal', :!= => 'notEqual',
            :< => 'less', :<= => 'lessEqual', :> => 'greater', :>= => 'greaterEqual', :'&&' => 'andThen', :'||' => 'orElse' }
          if operators.key?(node.name) && node.receiver
            arguments = Array(node.arguments&.arguments)
            raise ArgumentError, 'PRISM_OPERATOR_ARITY' unless arguments.length == 1
            return ".#{operators.fetch(node.name)} (#{prism_k_node_term(node.receiver, row, renames: renames, call_stack: call_stack, inline_state: inline_state)}) (#{prism_k_node_term(arguments.first, row, renames: renames, call_stack: call_stack, inline_state: inline_state)})"
          end
          if node.name == :! && node.receiver
            return ".not (#{prism_k_node_term(node.receiver, row, renames: renames, call_stack: call_stack, inline_state: inline_state)})"
          end
          if node.name == :-@ && node.receiver
            return ".negate (#{prism_k_node_term(node.receiver, row, renames: renames, call_stack: call_stack, inline_state: inline_state)})"
          end
          target_class = row.fetch(:static_methods_class).to_s
          if node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name.to_s == target_class && node.arguments && node.block.nil?
            name = node.name.to_s
            helper = row.fetch(:static_methods, {})[name]
            raise ArgumentError, 'PRISM_STATIC_CALL_UNRESOLVED' unless helper
            raise ArgumentError, 'PRISM_STATIC_CALL_RECURSIVE' if call_stack.include?(name)
            arguments = Array(node.arguments.arguments)
            raise ArgumentError, 'PRISM_STATIC_CALL_ARITY' unless arguments.length == helper.fetch(:params).length
            lowered = arguments.map { |argument| prism_k_node_term(argument, row, renames: renames, call_stack: call_stack, inline_state: inline_state) }
            alpha = helper.fetch(:params).to_h do |parameter|
              inline_state[:counter] += 1
              candidate = "__rubyvow_inline_#{inline_state[:counter]}_#{parameter}"
              while inline_state[:used].include?(candidate)
                inline_state[:counter] += 1
                candidate = "__rubyvow_inline_#{inline_state[:counter]}_#{parameter}"
              end
              inline_state[:used] << candidate
              [parameter, candidate]
            end
            nested = renames.merge(alpha.transform_values { |local| ".variable #{lean_string(local)}" })
            statements = Array(helper.fetch(:body).body).compact
            raise ArgumentError, 'PRISM_STATIC_CALL_BODY' unless statements.length == 1
            body = prism_k_node_term(statements.first, row, tail: true, renames: nested, call_stack: call_stack + [name], inline_state: inline_state)
            alpha.to_a.each_with_index.to_a.reverse_each do |((_parameter, local), index)|
              body = ".bind #{lean_string(local)} (#{lowered.fetch(index)}) (#{body})"
            end
            return body
          end
          if node.receiver && node.arguments.nil?
            receiver_name = node.receiver.is_a?(Prism::CallNode) && node.receiver.receiver.nil? && node.receiver.arguments.nil? ? node.receiver.name.to_s : nil
            parameter = Array(row[:params]).find { |name, _type| name == receiver_name }
            if parameter
              fields = row.fetch(:records)[parameter.last]
              index = Array(fields).index { |name, _type| name == node.name.to_s }
              if index
                value = ".variable #{lean_string(receiver_name)}"
                index.times { value = ".second (#{value})" }
                return ".first (#{value})"
              end
            end
          end
          raise ArgumentError, "PRISM_SOURCE_NODE_UNSUPPORTED:#{node.name}"
        else
          raise ArgumentError, "PRISM_SOURCE_NODE_UNSUPPORTED:#{node.class.name}"
        end
      end

      def lean_policy_shapes(method)
        method[:params].map do |parameter|
          type = parameter[:type]
          fields = method[:records][type]
          shape = if fields
                    values = fields.map { |field| lean_scalar_shape(field[:type]) }
                    values = values + ['.nil']
                    values.reverse.reduce { |tail, head| ".pair #{head} (#{tail})" }
                  else
                    lean_scalar_shape(type)
                  end
          "(#{lean_string(parameter[:name])}, #{shape})"
        end.join(', ')
      end

      def prism_static_methods(source, target)
        class_name, method_name = target.to_s.split('.', 2)
        methods = {}
        seen = []
        invalid = []
        dynamic_dispatch = false
        root = Prism.parse(source.to_s).value
        visit = lambda do |node, in_target_class|
          return unless node.respond_to?(:compact_child_nodes)
          scope = in_target_class
          scope = node.constant_path&.location&.slice.to_s == class_name if node.is_a?(Prism::ClassNode)
          if scope && node.is_a?(Prism::SingletonClassNode)
            dynamic_dispatch = true
          end
          if scope && node.is_a?(Prism::CallNode) &&
             %i[alias alias_method define_method define_singleton_method remove_method undef_method
                prepend include extend class_eval module_eval eval using refine const_set
                method_added singleton_method_added attr attr_reader attr_writer attr_accessor
                private protected public private_class_method public_class_method module_function
                send public_send __send__ method singleton_method public_method instance_method
                public_instance_method method_missing respond_to_missing? instance_eval instance_exec
                module_exec class_exec autoload remove_const require require_relative load].include?(node.name)
            dynamic_dispatch = true
          end
          dynamic_dispatch = true if scope && %i[alias_method_node undef_node].include?(node.type)
          if scope && node.is_a?(Prism::DefNode) && node.receiver.is_a?(Prism::SelfNode) && node.name.to_s != method_name
            dynamic_dispatch = true if %w[method_added singleton_method_added].include?(node.name.to_s)
            parameters = node.parameters
            positional = parameters && Array(parameters.requireds).none?(&:nil?) &&
              Array(parameters.optionals).empty? && Array(parameters.posts).empty? && parameters.rest.nil? &&
              parameters.keyword_rest.nil? && parameters.block.nil? && Array(parameters.keywords).empty?
            helper_name = node.name.to_s
            invalid << helper_name if seen.include?(helper_name)
            seen << helper_name
            helper_parameters = Array(parameters&.requireds).map { |item| item.name.to_s }
            if positional && !helper_parameters.empty? &&
               prism_static_helper_body?(node.body, helper_parameters)
              methods[helper_name] = { params: Array(parameters.requireds).map { |item| item.name.to_s }, body: node.body }
            else
              invalid << helper_name
            end
          end
          node.compact_child_nodes.each { |child| visit.call(child, scope) }
        end
        visit.call(root, false)
        invalid.uniq.each { |name| methods.delete(name) }
        return {} if dynamic_dispatch
        methods
      end

      def prism_static_helper_body?(body, parameter_names)
        parameter_names = Array(parameter_names).map(&:to_s)
        statements = Array(body&.body).compact
        return false unless statements.length == 1
        node = statements.first
        case node
        when Prism::IntegerNode then true
        when Prism::LocalVariableReadNode then parameter_names.include?(node.name.to_s)
        when Prism::ParenthesesNode
          children = Array(node.body&.body).compact
          children.length == 1 && prism_static_helper_expression?(children.first, parameter_names)
        when Prism::CallNode
          if node.receiver.nil? && node.arguments.nil?
            parameter_names.include?(node.name.to_s)
          elsif node.receiver && node.block.nil? && %i[+ - *].include?(node.name) &&
                Array(node.arguments&.arguments).length == 1
            prism_static_helper_expression?(node.receiver, parameter_names) &&
              prism_static_helper_expression?(node.arguments.arguments.first, parameter_names)
          else
            false
          end
        else
          false
        end
      end

      def prism_static_helper_expression?(node, parameter_names)
        prism_static_helper_body?(Struct.new(:body).new([node]), parameter_names)
      end

      def lean_admission_exact(method, indent: 0)
        parameter_shapes = []
        method[:params].each do |parameter|
          fields = method[:records][parameter[:type]]
          if fields
            shape = fields.map { |field| lean_scalar_shape(field[:type]) }
            shape = shape.reverse.reduce { |tail, head| "#{head} (#{tail})" }
            shape = ".pair #{shape} .nil" if fields.length == 1
            if fields.length > 1
              # Each declared record is represented as an ordered nested pair
              # whose final tail is nil.
              shape = shape.sub(/\(([^()]*)\)\z/, '( .nil )') if false
              shape = fields.map { |field| lean_scalar_shape(field[:type]) }.reverse.reduce('.nil') do |tail, head|
                ".pair #{head} (#{tail})"
              end
            end
          else
            shape = lean_scalar_shape(parameter[:type])
          end
          parameter_shapes << shape
        end
        walk_shape = nil
        walk_bindings = nil
        shape_witnesses = []
        walk_shape = lambda do |value_name, shape, continuation, indent|
          lines = []
          branches = { '.integer' => 'integer', '.boolean' => 'boolean', '.nil' => 'nil', '.pair' => 'pair' }
          constructor = branches.fetch(shape.split.first)
          lines << "#{' ' * indent}cases #{value_name} <;> simp [bindingsMatchShapes, valueMatchesShape, policy] at hshape"
          if constructor == 'pair'
            lines << "#{' ' * indent}case pair #{value_name}_head #{value_name}_tail =>"
            # Pair shapes are emitted as `.pair SHAPE (TAIL)`; split only at
            # the outer constructor and recurse over the corresponding values.
            left, right = shape.sub(/^\.pair\s+/, '').then do |text|
              depth = 0; split = nil
              text.chars.each_with_index do |char, index|
                depth += 1 if char == '('
                depth -= 1 if char == ')'
                if char == ' ' && depth.zero?
                  split = index
                  break
                end
              end
              raise ArgumentError, 'invalid generated K shape' unless split
              [text[0...split], text[(split + 1)..].sub(/^\(/, '').sub(/\)$/, '')]
            end
            lines.concat(walk_shape.call("#{value_name}_head", left, ->(*_) { walk_shape.call("#{value_name}_tail", right, continuation, indent + 4) }, indent + 2))
          else
            case_binder = constructor == 'nil' ? '' : " #{value_name}_typed"
            lines << "#{' ' * indent}case #{constructor}#{case_binder} =>"
            shape_witnesses << "#{value_name}_typed" unless constructor == 'nil'
            lines.concat(continuation.call(value_name, constructor, indent + 2))
          end
          lines
        end
        walk_bindings = lambda do |index, environment_name, indent|
          if index >= method[:params].length
            return ["#{' ' * indent}cases #{environment_name} with",
              "#{' ' * (indent + 2)}| nil =>", "#{' ' * (indent + 4)}refine ⟨#{shape_witnesses.join(', ')}, ?_⟩",
              "#{' ' * (indent + 4)}simp_all [bindingsMatchShapes, valueMatchesShape, policy]",
              "#{' ' * (indent + 2)}| cons _ _ => simp [bindingsMatchShapes, valueMatchesShape, policy] at hshape"]
          end
          value_id = "rv_admitted_value_#{index}"
          name_id = "rv_admitted_name_#{index}"
          rest_id = "rv_admitted_tail_#{index}"
          continuation = lambda do |_name, _constructor, next_indent|
            walk_bindings.call(index + 1, rest_id, next_indent)
          end
          ["#{' ' * indent}cases #{environment_name} with",
           "#{' ' * (indent + 2)}| nil => simp [bindingsMatchShapes, valueMatchesShape, policy] at hshape",
           "#{' ' * (indent + 2)}| cons rv_admitted_binding_#{index} #{rest_id} =>",
           "#{' ' * (indent + 4)}rcases rv_admitted_binding_#{index} with ⟨#{name_id}, #{value_id}⟩"] +
            walk_shape.call(value_id, parameter_shapes[index], continuation, indent + 4)
        end
        binders = if method[:params].empty?
                    '_unit'
                  elsif method[:params].any? { |parameter| method[:records].key?(parameter[:type]) }
                    fields = method[:params].first.then { |parameter| method[:records][parameter[:type]] }
                    fields.each_index.map { |index| "rv_record_field_#{index}" }.join(', ')
                  else
                    method[:params].map { |parameter| parameter[:name] }.join(', ')
                  end
        reverse = walk_bindings.call(0, 'environment', indent + 6).join("\n")
        if method[:params].empty?
          # The empty environment still needs an explicit witness for the
          # admission predicate, represented by Unit rather than an untyped
          # anonymous existential binder.
          reverse = reverse.sub('refine ⟨, ?_⟩', 'refine ⟨(), ?_⟩')
        end
        ["#{' ' * (indent + 2)}admissionExact := by",
          "#{' ' * (indent + 4)}intro environment",
          "#{' ' * (indent + 4)}constructor",
          "#{' ' * (indent + 4)}· intro hadmitted",
          "#{' ' * (indent + 6)}rcases hadmitted with ⟨#{binders}, henv⟩",
          "#{' ' * (indent + 6)}subst environment",
          "#{' ' * (indent + 6)}simp [bindingsMatchShapes, valueMatchesShape, policy]",
          "#{' ' * (indent + 4)}· intro hshape",
          reverse].join("\n")
      end

      def lean_scalar_shape(type)
        { 'Integer' => '.integer', 'Bool' => '.boolean', 'Nil' => '.nil' }.fetch(type) do
          raise ArgumentError, "unsupported protected parameter shape #{type}"
        end
      end

      def prove_method(source, path, method, lean_timeout_seconds: DEFAULT_LEAN_TIMEOUT_SECONDS)
        unsupported = validate_method(method)
        return method_result(method, 'OUTSIDE_K', nil, [unsupported]) if unsupported

        translated = KCorrespondence.new.check_frontend(source, target: method[:target], path: path,
          lean_timeout_seconds: lean_timeout_seconds)
        unless translated[:status] == 'CONDITIONAL' && translated[:obligations].length == 1
          codes, diagnostics = translation_failure_details(translated)
          status = codes.include?('LEAN_TIMEOUT') || codes.include?('LEAN_UNAVAILABLE') ? 'UNKNOWN' : 'REJECTED'
          return method_result(method, status, nil, codes, diagnostics: diagnostics)
        end
        translation = translated[:obligations].first.fetch(:evidence)
        source_tree = translation.fetch(:source_k_tree)
        ir_tree = translation.fetch(:reparsed_ir_tree)
        emitted = translation.fetch(:emitted_ruby)
        if method[:return_type] == 'Bool' && method[:params].any? { |item| item[:type] != 'Bool' } &&
           translation[:source_k_type].to_s != 'boolean'
          return method_result(method, 'REJECTED', nil, ['BOOLEAN_BODY_REQUIRED'])
        end
        return method_result(method, 'REJECTED', nil, ['TRANSLATION_BYTES_INVALID']) unless
          Digest::SHA256.hexdigest(emitted) == translation.fetch(:emitted_ruby_digest) &&
          translation.fetch(:emitted_ruby_reparsed) == true

        bridge = PrismBridge.check_artifacts(
          source_ruby: translation.fetch(:translation_source_ruby), generated_ruby: emitted,
          emitted_target: translation.fetch(:emitted_target),
          translation_node_certificate: translation.fetch(:translation_node_certificate),
          source_k_tree: source_tree, reparsed_ir_tree: ir_tree,
          coverage_certificate: translation.fetch(:translation_coverage_certificate),
          source_rubyv: translation[:source_rubyv],
          record_declarations: translation.fetch(:record_declarations),
          declared_exceptions: translation.fetch(:declared_exceptions),
          parameter_types: translation.fetch(:parameter_types), timeout_seconds: lean_timeout_seconds)
        unless bridge[:status] == 'KERNEL_CHECKED' && bridge[:valid] == true && bridge[:promotion_eligible] == false
          errors = Array(bridge[:errors])
          codes = errors.map { |item| item[:code] || item['code'] || item[:message] || item['message'] }.compact
          diagnostics = errors.filter_map do |item|
            code = item[:code] || item['code']
            next unless %w[LEAN_BRIDGE_REJECTED LEAN_UNAVAILABLE].include?(code)
            sanitized_lean_diagnostic(item[:message] || item['message'])
          end
          status = diagnostics.include?('LEAN_TIMEOUT') || diagnostics.include?('LEAN_UNAVAILABLE') ? 'UNKNOWN' : 'REJECTED'
          return method_result(method, status, nil, codes.empty? ? ['K_BRIDGE_REJECTED'] : codes, diagnostics: diagnostics)
        end

        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        trusted_row = prism_contract_inventory(source).fetch(method[:target])
        trusted_method = prism_method_contract(trusted_row)
        expected_contract_term = lean_full_k_contract(trusted_method)
        # Reconstruct the static call independently from raw Prism and compare
        # it with KCorrespondence's source tree. This binds inlining to the
        # helper body in the original bytes; the generated proof still has to
        # prove the caller's contract over the inlined result.
        raw_static_methods = prism_static_methods(source, method[:target])
        raw_source_tree = prism_k_expression_tree(trusted_row.fetch(:body),
          trusted_row.merge(static_methods: raw_static_methods, static_methods_class: method[:class_name],
            inline_reserved_names: prism_identifier_names(source)))
        expected_source_term = raw_source_tree
        expected_shapes_term = lean_policy_shapes(trusted_method)
        expected_total = trusted_row.fetch(:mode) == 'total' ? 'true' : 'false'
        witness = if method[:return_type] == 'Bool' && method[:params].length == 1 &&
                     method[:records].key?(method[:params].first[:type])
                    find_record_witness(method[:params].first, method[:records].fetch(method[:params].first[:type]), requires)
                  else
                    find_witness(method[:params], requires)
                  end
        return method_result(method, 'NOT_PROVED', nil, ['NONVACUOUS_DOMAIN_NOT_ESTABLISHED']) unless witness

        proof = if method[:clauses].any? { |item| item[:kind] == 'fails' } && method[:clauses].any? { |item| item[:kind] == 'ensures' }
                  emit_mixed_exception_proof(method, source_tree, ir_tree, expected_contract_term,
                    expected_source_term, expected_shapes_term, expected_total)
                elsif method[:clauses].any? { |item| item[:kind] == 'fails' }
                  emit_exception_proof(method, source_tree, ir_tree, expected_contract_term,
                    expected_source_term, expected_shapes_term, expected_total)
                elsif method[:return_type] == 'Bool'
                  if method[:params].all? { |item| item[:type] == 'Bool' }
                    emit_boolean_proof(method, source_tree, ir_tree, expected_contract_term,
                      expected_source_term, expected_shapes_term, expected_total)
                  else
                    emit_record_boolean_proof(method, source_tree, ir_tree, expected_contract_term,
                      expected_source_term, expected_shapes_term, expected_total)
                  end
                else
                  emit_proof(method, source_tree, ir_tree, emitted, expected_contract_term,
                    expected_source_term, expected_shapes_term, expected_total)
                end
        typed_composition = if %w[Integer Bool].include?(method[:return_type].to_s) &&
                               method[:params].all? { |parameter| %w[Integer Bool].include?(parameter[:type].to_s) }
                              emit_typed_acceptance_composition(method, source_tree)
                            end
        proof = append_translation_composition(proof, bridge.fetch(:source_bridge_expression),
          bridge.fetch(:output_bridge_expression), typed_composition: typed_composition)
        checked = Lean.new.check(proof, timeout_seconds: lean_timeout_seconds)
        unless checked[:valid]
          diagnostic = sanitized_lean_diagnostic(checked[:output])
          status = diagnostic == 'LEAN_TIMEOUT' || diagnostic == 'LEAN_UNAVAILABLE' ? 'UNKNOWN' : 'NOT_PROVED'
          return method_result(method, status, nil, [diagnostic == 'LEAN_TIMEOUT' ? 'LEAN_TIMEOUT' : 'LEAN_KERNEL_REJECTED'],
            diagnostics: [diagnostic].compact, bridge_status: bridge[:status], bridge_digest: bridge[:lean_source_digest])
        end
        method_result(method, 'PROVED', proof, [],
          source_k_digest: Digest::SHA256.hexdigest(JSON.generate(source_tree)),
          ir_digest: Digest::SHA256.hexdigest(JSON.generate(ir_tree)),
          emitted_ruby_digest: Digest::SHA256.hexdigest(emitted),
          bridge_status: bridge[:status], bridge_digest: bridge[:lean_source_digest],
          used_axioms: checked[:used_axioms] || [])
      end

      def validate_method(method)
        return 'STATIC_METHOD_REQUIRED' unless method[:class_name] && method[:singleton]
        if method[:clauses].any? { |item| %w[fails ensures_on].include?(item[:kind]) }
          return validate_mixed_exception_method(method) if method[:clauses].any? { |item| item[:kind] == 'ensures' }
          return validate_exception_method(method)
        end
        if method[:return_type] == 'Bool'
          return validate_boolean_method(method) if method[:params].all? { |item| item[:type] == 'Bool' }
          return validate_record_boolean_method(method)
        end
        return 'INTEGER_RETURN_REQUIRED' unless method[:return_type] == 'Integer'
        return 'INTEGER_PARAMETERS_REQUIRED' unless method[:params].all? { |item| item[:type] == 'Integer' }
        return 'POSTCONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures' }
        return 'PRECONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'requires' }
        return 'UNSUPPORTED_CLAUSE' unless (method[:clauses].map { |item| item[:kind] } - %w[pure requires ensures]).empty?

        names = method[:params].map { |item| item[:name] }
        (method[:clauses].reject { |item| item[:kind] == 'pure' }).each do |clause|
          expression = IR::Expression.new(clause[:text])
          allowed = names + (clause[:kind] == 'ensures' ? ['result'] : [])
          found = variables(expression.tree)
          return 'CONTRACT_FREE_VARIABLE' unless (found - allowed).empty?
          environment = names.to_h { |name| [name, :integer] }
          environment['result'] = :integer if clause[:kind] == 'ensures'
          return 'CONTRACT_TYPE_UNSUPPORTED' unless expression.inferred_type(expression.tree, environment) == :boolean
        end
        body = IR::Expression.new(method[:body])
        return nil if static_integer_helper_call?(method, body.tree)
        return 'BODY_FREE_VARIABLE' unless (variables(body.tree) - names).empty?
        return 'INTEGER_BODY_REQUIRED' unless body.inferred_type(body.tree, names.to_h { |name| [name, :integer] }) == :integer
        nil
      rescue IR::ParseError
        return nil if static_integer_helper_call?(method)
        'UNSUPPORTED_EXPRESSION'
      end

      # Calls are admitted only in the narrow form that KCorrespondence can
      # resolve to a same-class static helper and the typed Full K proof can
      # check after alpha-safe inlining. The helper body itself is parsed and
      # bound from the same source bytes by that lowerer; unresolved, dynamic,
      # keyword, splat, and block calls remain outside this slice.
      def static_integer_helper_call?(method, expression_tree = nil)
        parsed = Prism.parse(method[:body].to_s)
        return false unless parsed.success?
        statements = Array(parsed.value.statements&.body).compact
        return false unless statements.length == 1 && statements.first.is_a?(Prism::CallNode)
        call = statements.first
        return false unless call.receiver.is_a?(Prism::ConstantReadNode) &&
          call.receiver.name.to_s == method[:class_name].to_s && call.block.nil? && !call.safe_navigation?
        names = method[:params].map { |parameter| parameter[:name].to_s }
        arguments = Array(call.arguments&.arguments)
        return false unless arguments.length.positive?
        return false unless arguments.all? do |argument|
          argument.is_a?(Prism::IntegerNode) ||
            (argument.is_a?(Prism::LocalVariableReadNode) && names.include?(argument.name.to_s)) ||
            (argument.is_a?(Prism::CallNode) && argument.receiver.nil? && argument.arguments.nil? && names.include?(argument.name.to_s))
        end
        return false if expression_tree && !variables(expression_tree).empty?
        true
      end

      def validate_exception_method(method)
        return 'CONTRADICTORY_PURE_EFFECT' if method[:clauses].any? { |item| item[:kind] == 'pure' } &&
          method[:clauses].any? { |item| item[:kind] == 'fails' && item[:text] != 'none' }
        return 'INTEGER_RETURN_REQUIRED' unless method[:return_type] == 'Integer'
        return 'INTEGER_PARAMETERS_REQUIRED' unless method[:params].all? { |item| item[:type] == 'Integer' }
        return 'INTEGER_PARAMETER_REQUIRED' if method[:params].empty?
        return 'DIRECT_DECLARED_RAISE_REQUIRED' unless direct_raise_name(method[:body])
        return 'FAILS_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'fails' }
        return 'EXCEPTION_POST_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures_on' }
        return 'UNSUPPORTED_CLAUSE' unless (method[:clauses].map { |item| item[:kind] } - %w[pure requires fails ensures_on]).empty?

        failures = method[:clauses].select { |item| item[:kind] == 'fails' }.flat_map { |item| item[:text].split(',').map(&:strip) }.uniq
        posts = method[:clauses].select { |item| item[:kind] == 'ensures_on' }.map { |item| item[:exception].to_s }
        return 'EXCEPTION_POST_MISMATCH' unless failures.sort == posts.sort && failures.uniq.length == failures.length && posts.uniq.length == posts.length
        builtin = %w[ArgumentError TypeError RangeError RuntimeError StandardError NoMethodError ZeroDivisionError]
        declared = method[:exceptions].keys.map(&:to_s)
        return 'UNDECLARED_EXCEPTION' unless failures.all? { |name| builtin.include?(name) || declared.include?(name) }
        raise_name = direct_raise_name(method[:body])
        return 'RAISE_NOT_DECLARED' unless failures.include?(raise_name)
        # This proof route models exactly one direct, unconditional raise. A
        # larger fails set would claim exception exits that the K term cannot
        # produce, so keep the contract and the observed exit set identical.
        return 'EXCEPTION_OUTCOME_SET_MISMATCH' unless failures == [raise_name]

        names = method[:params].map { |item| item[:name] }
        environment = names.to_h { |name| [name, :integer] }
        method[:clauses].select { |item| item[:kind] == 'requires' || item[:kind] == 'ensures_on' }.each do |clause|
          expression = IR::Expression.new(clause[:text])
          allowed = names
          return 'CONTRACT_FREE_VARIABLE' unless (variables(expression.tree) - allowed).empty?
          return 'CONTRACT_TYPE_UNSUPPORTED' unless expression.inferred_type(expression.tree, environment) == :boolean
        end
        nil
      rescue IR::ParseError
        'UNSUPPORTED_EXPRESSION'
      end

      def validate_mixed_exception_method(method)
        return 'CONTRADICTORY_PURE_EFFECT' if method[:clauses].any? { |item| item[:kind] == 'pure' } &&
          method[:clauses].any? { |item| item[:kind] == 'fails' && item[:text] != 'none' }
        return 'INTEGER_RETURN_REQUIRED' unless method[:return_type] == 'Integer'
        return 'INTEGER_PARAMETERS_REQUIRED' unless method[:params].all? { |item| item[:type] == 'Integer' }
        return 'INTEGER_PARAMETER_REQUIRED' if method[:params].empty?
        return 'PRECONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'requires' }
        return 'POSTCONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures' }
        return 'FAILS_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'fails' }
        return 'EXCEPTION_POST_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures_on' }
        return 'UNSUPPORTED_CLAUSE' unless (method[:clauses].map { |item| item[:kind] } - %w[pure requires ensures fails ensures_on]).empty?

        branch = direct_mixed_exit_branch(method[:body])
        return 'MIXED_EXIT_BRANCH_REQUIRED' unless branch
        failures = method[:clauses].select { |item| item[:kind] == 'fails' }.flat_map { |item| item[:text].split(',').map(&:strip) }
        posts = method[:clauses].select { |item| item[:kind] == 'ensures_on' }
        return 'EXCEPTION_OUTCOME_SET_MISMATCH' unless failures == [branch[:exception]] && posts.map { |item| item[:exception].to_s } == failures
        builtin = %w[ArgumentError TypeError RangeError RuntimeError StandardError NoMethodError ZeroDivisionError]
        declared = method[:exceptions].keys.map(&:to_s)
        return 'UNDECLARED_EXCEPTION' unless failures.all? { |name| builtin.include?(name) || declared.include?(name) }

        names = method[:params].map { |item| item[:name] }
        environment = names.to_h { |name| [name, :integer] }
        condition = IR::Expression.new(branch[:condition])
        return 'BRANCH_FREE_VARIABLE' unless (variables(condition.tree) - names).empty?
        return 'BRANCH_CONDITION_REQUIRED' unless condition.inferred_type(condition.tree, environment) == :boolean
        returned = IR::Expression.new(branch[:return_expression])
        return 'RETURN_FREE_VARIABLE' unless (variables(returned.tree) - names).empty?
        return 'INTEGER_BODY_REQUIRED' unless returned.inferred_type(returned.tree, environment) == :integer

        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        exception_guard = branch[:raise_when_true] ? branch[:condition] : "!(#{branch[:condition]})"
        normal_guard = branch[:raise_when_true] ? "!(#{branch[:condition]})" : branch[:condition]
        return 'MIXED_EXIT_NONVACUOUS_NOT_ESTABLISHED' unless
          find_witness(method[:params], requires + [exception_guard]) && find_witness(method[:params], requires + [normal_guard])

        method[:clauses].select { |item| %w[requires ensures ensures_on].include?(item[:kind]) }.each do |clause|
          expression = IR::Expression.new(clause[:text])
          allowed = names + (clause[:kind] == 'ensures' ? ['result'] : [])
          return 'CONTRACT_FREE_VARIABLE' unless (variables(expression.tree) - allowed).empty?
          typed_environment = environment.dup
          typed_environment['result'] = :integer if clause[:kind] == 'ensures'
          return 'CONTRACT_TYPE_UNSUPPORTED' unless expression.inferred_type(expression.tree, typed_environment) == :boolean
        end
        nil
      rescue IR::ParseError
        'UNSUPPORTED_EXPRESSION'
      end

      def direct_mixed_exit_branch(body)
        parsed = Prism.parse(body.to_s)
        return nil unless parsed.success?
        statements = Array(parsed.value.statements&.body)
        return nil unless statements.length == 1 && statements.first.is_a?(Prism::IfNode)
        branch = statements.first
        return nil unless branch.subsequent.is_a?(Prism::ElseNode)
        yes = Array(branch.statements&.body)
        no = Array(branch.subsequent.statements&.body)
        return nil unless yes.length == 1 && no.length == 1
        exits = [yes.first, no.first]
        raise_node = exits.find do |node|
          node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :raise &&
            Array(node.arguments&.arguments).length == 1 && node.arguments.arguments.first.is_a?(Prism::ConstantReadNode)
        end
        return_node = exits.find do |node|
          node.is_a?(Prism::ReturnNode) && Array(node.arguments&.arguments).length == 1
        end
        return nil unless raise_node && return_node && exits.uniq.length == 2
        {
          condition: branch.predicate.location.slice.strip,
          exception: raise_node.arguments.arguments.first.name.to_s,
          return_expression: return_node.arguments.arguments.first.location.slice.strip,
          raise_when_true: yes.first.equal?(raise_node)
        }
      end

      def direct_raise_name(body)
        parsed = Prism.parse(body.to_s)
        return nil unless parsed.success?
        statements = Array(parsed.value.statements&.body)
        return nil unless statements.length == 1
        node = statements.first
        return nil unless node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :raise
        arguments = Array(node.arguments&.arguments)
        return nil unless arguments.length == 1 && arguments.first.is_a?(Prism::ConstantReadNode)
        arguments.first.name.to_s
      end

      def validate_boolean_method(method)
        return 'POSTCONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures' }
        return 'PRECONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'requires' }
        return 'UNSUPPORTED_CLAUSE' unless (method[:clauses].map { |item| item[:kind] } - %w[pure requires ensures]).empty?

        names = method[:params].map { |item| item[:name] }
        environment = names.to_h { |name| [name, :boolean] }
        (method[:clauses].reject { |item| item[:kind] == 'pure' }).each do |clause|
          expression = IR::Expression.new(clause[:text])
          allowed = names + (clause[:kind] == 'ensures' ? ['result'] : [])
          return 'CONTRACT_FREE_VARIABLE' unless (variables(expression.tree) - allowed).empty?
          typed_environment = environment.dup
          typed_environment['result'] = :boolean if clause[:kind] == 'ensures'
          return 'CONTRACT_TYPE_UNSUPPORTED' unless expression.inferred_type(expression.tree, typed_environment) == :boolean
          return 'CONTRACT_EXPRESSION_UNSUPPORTED' unless boolean_expression_supported?(expression.tree, typed_environment)
        end
        body = IR::Expression.new(method[:body])
        return 'BODY_FREE_VARIABLE' unless (variables(body.tree) - names).empty?
        return 'BOOLEAN_BODY_REQUIRED' unless body.inferred_type(body.tree, environment) == :boolean
        return 'BODY_EXPRESSION_UNSUPPORTED' unless boolean_expression_supported?(body.tree, environment)
        nil
      rescue IR::ParseError
        'UNSUPPORTED_EXPRESSION'
      end

      def validate_record_boolean_method(method)
        return 'RECORD_PARAMETER_REQUIRED' unless method[:params].length == 1
        parameter = method[:params].first
        fields = method[:records][parameter[:type]]
        return 'DECLARED_RECORD_REQUIRED' unless fields.is_a?(Array) && !fields.empty?
        return 'RECORD_FIELD_TYPES_UNSUPPORTED' unless fields.all? { |field| %w[Integer Bool].include?(field[:type]) }
        return 'POSTCONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'ensures' }
        return 'PRECONDITION_REQUIRED' unless method[:clauses].any? { |item| item[:kind] == 'requires' }
        return 'UNSUPPORTED_CLAUSE' unless (method[:clauses].map { |item| item[:kind] } - %w[pure requires ensures]).empty?

        field_environment = fields.to_h do |field|
          [record_field_placeholder(field[:name]), field[:type] == 'Integer' ? :integer : :boolean]
        end
        (method[:clauses].reject { |item| item[:kind] == 'pure' }).each do |clause|
          text = normalize_record_contract_text(clause[:text], parameter[:name], fields)
          return 'RECORD_CONTRACT_FIELD_UNSUPPORTED' unless text
          expression = IR::Expression.new(text)
          allowed = field_environment.keys + (clause[:kind] == 'ensures' ? ['result'] : [])
          return 'CONTRACT_FREE_VARIABLE' unless (variables(expression.tree) - allowed).empty?
          environment = field_environment.dup
          environment['result'] = :boolean if clause[:kind] == 'ensures'
          return 'CONTRACT_TYPE_UNSUPPORTED' unless expression.inferred_type(expression.tree, environment) == :boolean
          return 'CONTRACT_EXPRESSION_UNSUPPORTED' unless typed_contract_expression_supported?(expression.tree, environment)
        end
        nil
      rescue IR::ParseError
        'UNSUPPORTED_EXPRESSION'
      end

      def record_field_placeholder(field_name)
        "rv_record_field_#{field_name}"
      end

      def normalize_record_contract_text(text, parameter_name, fields)
        normalized = text.to_s.dup
        fields.each do |field|
          reference = /(?<![A-Za-z0-9_])#{Regexp.escape(parameter_name)}\.#{Regexp.escape(field[:name])}(?![A-Za-z0-9_])/
          normalized.gsub!(reference, record_field_placeholder(field[:name]))
        end
        # A record parameter itself is not a scalar contract value. Every use
        # must select a declared field, which also makes unknown field names
        # fail closed instead of being interpreted as free scalar variables.
        return nil if normalized.match?(/(?<![A-Za-z0-9_])#{Regexp.escape(parameter_name)}\b/)
        normalized
      end

      def typed_contract_expression_supported?(node, environment)
        case node[0]
        when :integer then true
        when :nil then true
        when :var
          %w[true false].include?(node[1]) || environment.key?(node[1])
        when :unary
          operand = IR::Expression.new(node_to_expression(node[2]))
          type = operand.inferred_type(operand.tree, environment)
          (node[1] == '!' && type == :boolean) || (node[1] == '-' && type == :integer)
        when :binary
          left_expression = IR::Expression.new(node_to_expression(node[2]))
          right_expression = IR::Expression.new(node_to_expression(node[3]))
          left = left_expression.inferred_type(left_expression.tree, environment)
          right = right_expression.inferred_type(right_expression.tree, environment)
          case node[1]
          when '&&', '||' then left == :boolean && right == :boolean
          when '==', '!=' then left == right && %i[integer boolean nil].include?(left)
          when '<', '<=', '>', '>=' then left == :integer && right == :integer
          when '+', '-', '*' then left == :integer && right == :integer
          else false
          end
        else false
        end
      rescue IR::ParseError
        false
      end

      def node_to_expression(node)
        case node[0]
        when :integer then node[1].to_s
        when :nil then 'nil'
        when :var then node[1]
        when :unary then "(#{node[1]}#{node_to_expression(node[2])})"
        when :binary then "(#{node_to_expression(node[2])} #{node[1]} #{node_to_expression(node[3])})"
        else raise IR::ParseError, 'unsupported contract node'
        end
      end

      def boolean_expression_supported?(node, environment)
        case node[0]
        when :integer, :nil then false
        when :var
          %w[true false].include?(node[1]) || environment[node[1]] == :boolean
        when :unary
          node[1] == '!' && boolean_expression_supported?(node[2], environment)
        when :binary
          if %w[&& ||].include?(node[1])
            boolean_expression_supported?(node[2], environment) && boolean_expression_supported?(node[3], environment)
          elsif %w[== !=].include?(node[1])
            boolean_value_expression_supported?(node[2], environment) && boolean_value_expression_supported?(node[3], environment)
          else
            false
          end
        else false
        end
      end

      def boolean_value_expression_supported?(node, environment)
        case node[0]
        when :nil then true
        when :var then %w[true false].include?(node[1]) || environment[node[1]] == :boolean
        when :unary then node[1] == '!' && boolean_expression_supported?(node[2], environment)
        when :binary
          %w[&& ||].include?(node[1]) && boolean_expression_supported?(node[2], environment) && boolean_expression_supported?(node[3], environment) ||
            %w[== !=].include?(node[1]) && boolean_value_expression_supported?(node[2], environment) && boolean_value_expression_supported?(node[3], environment)
        else false
        end
      end

      def emit_boolean_proof(method, source_tree, ir_tree, expected_contract_term = nil, expected_source_term = nil, expected_shapes_term = nil, expected_total = nil)
        root = File.expand_path('../../..', __dir__)
        semantics = File.read(File.join(root, 'lean', 'RubyVow', 'KSemantics.lean'), encoding: 'UTF-8')
        params = method[:params].map { |item| item[:name] }
        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        ensures = method[:clauses].select { |item| item[:kind] == 'ensures' }.map { |item| item[:text] }
        contract_term = lean_full_k_contract(method)
        expected_contract_term ||= contract_term
        expected_source_term ||= PrismBridge.lean_k_control(source_tree)
        expected_shapes_term ||= lean_policy_shapes(method)
        expected_total ||= 'true'
        environment_bindings = params.map { |name| "(#{lean_string(name)}, .boolean #{name})" }.join(', ')
        existential = params.map { |name| "(#{name} : Bool)" }.join(' ')
        existential = '(_unit : Unit)' if existential.empty?
        admitted_environment = params.empty? ? 'environment = []' : "environment = [#{environment_bindings}]"
        admitted_pattern = params.empty? ? '_unit, henv' : "#{params.join(', ')}, henv"
        witness = find_witness(method[:params], requires)
        raise ArgumentError, 'NO_NONVACUOUS_INPUT' unless witness
        witness_pre = requires.map do |text|
          rendered = text.dup
          params.zip(witness).sort_by { |name, _value| -name.length }.each do |name, value|
            rendered = rendered.gsub(/\b#{Regexp.escape(name)}\b/, value ? 'true' : 'false')
          end
          "((#{lean_boolean_contract(rendered, [])}) = true)"
        end.map { |term| "(#{term})" }.join(' ∧ ')
        witness_pre = 'True' if witness_pre.empty?
        witness_bindings = params.zip(witness).map { |name, value| "(#{lean_string(name)}, .boolean #{value ? 'true' : 'false'})" }.join(', ')
        source_term = PrismBridge.lean_k_control(source_tree)
        output_term = PrismBridge.lean_ir_control(ir_tree)
        generated = <<~LEAN
          set_option autoImplicit false
          open RubyVow RubyVow.Soundness
          def boolAt (environment : Environment) (name : String) : Bool :=
            match lookup environment name with
            | some (.boolean value) => value
            | _ => false
          def sourceTerm : KExpr := #{source_term}
          def outputTerm : IRExpr := #{output_term}
          def functions : StaticCall := fun _ _ => .invalid
          def isAdmitted (environment : Environment) : Prop := ∃ #{existential}, #{admitted_environment}
          def contract : FullKContract := #{contract_term}
          def expectedContract : FullKContract := #{expected_contract_term}
          def expectedSource : KExpr := #{expected_source_term}
          def expectedTargets : List String := [#{lean_string(method[:target])}]
          def expectedShapes : List (String × KShape) := [#{expected_shapes_term}]
          def expectedTotal : Bool := #{expected_total}
          def precondition (environment : Environment) : Prop := fullKPre functions contract environment
          def contractAllowed (environment : Environment) (outcome : Outcome) : Prop := fullKAllowed functions contract environment outcome
          def policy : FullKPolicy := { requiredTargets := [#{lean_string(method[:target])}], parameterShapes := [#{lean_policy_shapes(method)}], admitted := isAdmitted, requiresTotal := #{method[:mode] == 'total' ? 'true' : 'false'} }
          def certificate : FullKCertificate functions policy sourceTerm contract outputTerm where
            targetKeys := [#{lean_string(method[:target])}]
#{lean_admission_exact(method, indent: 10)}
            contractAllowed := by
              intro environment hadmitted hpre outcome observed
              rcases hadmitted with ⟨#{admitted_pattern}⟩
              subst environment
              simp [observationsIR] at observed
              subst outcome
              simp_all [contractAllowed, precondition, fullKAllowed, fullKPre, contractFormula, contractFormulas,
                contract, boolAt, lookup, assign, evalK, evalIR, outputTerm, rubyTruthy] <;> omega
            nonVacuous := by
              refine ⟨[#{witness_bindings}], ?_, ?_⟩
              · exact ⟨#{params.empty? ? '()' : witness.map { |value| value ? 'true' : 'false' }.join(', ')}, rfl⟩
              · simp [precondition, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup,
                  intAt] <;> omega
            totality := by
              intro environment _ _
              exact ⟨evalIR functions environment outputTerm, rfl⟩
          theorem accepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal sourceTerm contract outputTerm certificate = true := by rfl
          theorem full_proof : fullKCovers policy certificate ∧
              (∃ environment, policy.admitted environment ∧ precondition environment) ∧
              (∀ environment, policy.admitted environment → precondition environment →
                observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                (∀ outcome, outcome ∈ observationsIR functions environment outputTerm → contractAllowed environment outcome) ∧
                (policy.requiresTotal = true → terminates functions environment outputTerm)) := by
            have hbase := fullK_accept_sound functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            have hthreeWay := fullK_accept_three_way_observation_correspondence functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            rcases hbase with ⟨hcovered, hnonvacuous, hbaseCorrespondence⟩
            rcases hthreeWay with ⟨_hthreeCovered, _hthreeNonvacuous, hcorrespondence⟩
            refine ⟨hcovered, hnonvacuous, ?_⟩
            intro environment hadmitted hpre
            have hbaseObservations := hbaseCorrespondence environment hadmitted hpre
            have hobservations := hcorrespondence environment hadmitted hpre
            rcases hobservations with ⟨hkir, hiruby, hkUnique, hiUnique, hrUnique, hallowed, hinvalid, htotality⟩
            refine ⟨hbaseObservations.1, ?_, ?_⟩
            · intro outcome observed
              exact hallowed outcome (by rw [hbaseObservations.1]; exact observed)
            · intro htotal
              exact htotality htotal

        LEAN
        [semantics, generated].join("\n")
      end

      def emit_record_boolean_proof(method, source_tree, ir_tree, expected_contract_term = nil, expected_source_term = nil, expected_shapes_term = nil, expected_total = nil)
        root = File.expand_path('../../..', __dir__)
        semantics = File.read(File.join(root, 'lean', 'RubyVow', 'KSemantics.lean'), encoding: 'UTF-8')
        parameter = method[:params].fetch(0)
        fields = method[:records].fetch(parameter[:type])
        binders = fields.each_with_index.map do |field, index|
          { name: "rv_record_field_#{index}", type: field[:type], field: field[:name] }
        end
        lean_type = { 'Integer' => 'Int', 'Bool' => 'Bool' }
        existential = binders.map { |binder| "(#{binder[:name]} : #{lean_type.fetch(binder[:type])})" }.join(' ')
        value_terms = binders.map { |binder| lean_record_field_value(binder[:type], binder[:name]) }
        witness = find_record_witness(parameter, fields,
          method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] })
        raise ArgumentError, 'NO_NONVACUOUS_INPUT' unless witness
        witness_terms = binders.map.with_index do |binder, index|
          lean_record_field_value(binder[:type], witness.fetch(index).to_s)
        end
        environment_value = lean_ordered_record_value(value_terms)
        witness_value = lean_ordered_record_value(witness_terms)
        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        ensures = method[:clauses].select { |item| item[:kind] == 'ensures' }.map { |item| item[:text] }
        contract_term = lean_full_k_contract(method)
        expected_contract_term ||= contract_term
        expected_source_term ||= PrismBridge.lean_k_control(source_tree)
        expected_shapes_term ||= lean_policy_shapes(method)
        expected_total ||= 'true'
        witness_pre_terms = requires.map do |text|
          rendered = normalize_record_contract_text(text, parameter[:name], fields)
          fields.zip(witness).each do |field, value|
            rendered.gsub!(/\b#{Regexp.escape(record_field_placeholder(field[:name]))}\b/, value.to_s)
          end
          IR::Expression.new(rendered).lean
        end
        witness_pre = witness_pre_terms.empty? ? 'True' : witness_pre_terms.map { |term| "(#{term})" }.join(' ∧ ')
        source_term = PrismBridge.lean_k_control(source_tree)
        output_term = PrismBridge.lean_ir_control(ir_tree)
        generated = <<~LEAN
          set_option autoImplicit false
          open RubyVow RubyVow.Soundness
          def recordNth : Value → Nat → Value
            | .pair head _, 0 => head
            | .pair _ tail, index + 1 => recordNth tail index
            | _, _ => .nil
          def recordIntAt (environment : Environment) (name : String) (index : Nat) : Int :=
            match lookup environment name with
            | some value => match recordNth value index with
              | .integer integer => integer
              | _ => 0
            | none => 0
          def recordBoolAt (environment : Environment) (name : String) (index : Nat) : Bool :=
            match lookup environment name with
            | some value => match recordNth value index with
              | .boolean boolean => boolean
              | _ => false
            | none => false
          def boolAt (environment : Environment) (name : String) : Bool :=
            match lookup environment name with
            | some (.boolean value) => value
            | _ => false
          def sourceTerm : KExpr := #{source_term}
          def outputTerm : IRExpr := #{output_term}
          def functions : StaticCall := fun _ _ => .invalid
          def isAdmitted (environment : Environment) : Prop := ∃ #{existential}, environment = [(#{lean_string(parameter[:name])}, #{environment_value})]
          def contract : FullKContract := #{contract_term}
          def expectedContract : FullKContract := #{expected_contract_term}
          def expectedSource : KExpr := #{expected_source_term}
          def expectedTargets : List String := [#{lean_string(method[:target])}]
          def expectedShapes : List (String × KShape) := [#{expected_shapes_term}]
          def expectedTotal : Bool := #{expected_total}
          def precondition (environment : Environment) : Prop := fullKPre functions contract environment
          def contractAllowed (environment : Environment) (outcome : Outcome) : Prop := fullKAllowed functions contract environment outcome
          def policy : FullKPolicy := { requiredTargets := [#{lean_string(method[:target])}], parameterShapes := [#{lean_policy_shapes(method)}], admitted := isAdmitted, requiresTotal := #{method[:mode] == 'total' ? 'true' : 'false'} }
          def certificate : FullKCertificate functions policy sourceTerm contract outputTerm where
            targetKeys := [#{lean_string(method[:target])}]
#{lean_admission_exact(method, indent: 10)}
            contractAllowed := by
              intro environment hadmitted hpre outcome observed
              rcases hadmitted with ⟨#{binders.map { |binder| binder[:name] }.join(', ')}, henv⟩
              subst environment
              simp [observationsIR] at observed
              subst outcome
              simp_all [contractAllowed, precondition, fullKAllowed, fullKPre, contractFormula, contractFormulas,
                contract, recordIntAt, recordBoolAt, recordNth, lookup, assign, evalK, evalIR, outputTerm, rubyTruthy,
                decide_eq_true_eq] <;> omega
            nonVacuous := by
              refine ⟨[(#{lean_string(parameter[:name])}, #{witness_value})], ?_, ?_⟩
              · exact ⟨#{witness.map { |value| value == true || value == false ? value.to_s : value.to_s }.join(', ')}, rfl⟩
              · have witness_holds : #{witness_pre} := by first | omega | decide
                simpa [precondition, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup] using witness_holds
            totality := by
              intro environment _ _
              exact ⟨evalIR functions environment outputTerm, rfl⟩
          theorem accepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal sourceTerm contract outputTerm certificate = true := by rfl
          theorem full_proof : fullKCovers policy certificate ∧
              (∃ environment, policy.admitted environment ∧ precondition environment) ∧
              (∀ environment, policy.admitted environment → precondition environment →
                observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                (∀ outcome, outcome ∈ observationsIR functions environment outputTerm → contractAllowed environment outcome) ∧
                (policy.requiresTotal = true → terminates functions environment outputTerm)) := by
            have hbase := fullK_accept_sound functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            have hthreeWay := fullK_accept_three_way_observation_correspondence functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            rcases hbase with ⟨hcovered, hnonvacuous, hbaseCorrespondence⟩
            rcases hthreeWay with ⟨_hthreeCovered, _hthreeNonvacuous, hcorrespondence⟩
            refine ⟨hcovered, hnonvacuous, ?_⟩
            intro environment hadmitted hpre
            have hbaseObservations := hbaseCorrespondence environment hadmitted hpre
            have hobservations := hcorrespondence environment hadmitted hpre
            rcases hobservations with ⟨hkir, hiruby, hkUnique, hiUnique, hrUnique, hallowed, hinvalid, htotality⟩
            refine ⟨hbaseObservations.1, ?_, ?_⟩
            · intro outcome observed
              exact hallowed outcome (by rw [hbaseObservations.1]; exact observed)
            · intro htotal
              exact htotality htotal

        LEAN
        [semantics, generated].join("\n")
      end

      def lean_record_field_value(type, value)
        case type
        when 'Integer' then "Value.integer (#{value})"
        when 'Bool' then "Value.boolean #{value}"
        else raise ArgumentError, "unsupported record field type #{type}"
        end
      end

      def lean_record_contract(text, parameter, fields, result_name: nil)
        normalized = normalize_record_contract_text(text, parameter[:name], fields)
        raise ArgumentError, 'record contract references an unsupported field' unless normalized
        expression = IR::Expression.new(normalized)
        names = variables(expression.tree)
        field_names = fields.map { |field| record_field_placeholder(field[:name]) }
        allowed = field_names + (result_name ? [result_name] : [])
        raise ArgumentError, 'record contract has an unbound variable' unless (names - allowed).empty?
        term = expression.lean
        fields.each_with_index do |field, index|
          accessor = field[:type] == 'Integer' ? 'recordIntAt' : 'recordBoolAt'
          replacement = "#{accessor} environment #{lean_string(parameter[:name])} #{index}"
          term = term.gsub(/\b#{Regexp.escape(record_field_placeholder(field[:name]))}\b/, replacement)
        end
        term
      end

      def find_record_witness(parameter, fields, requires)
        expressions = requires.map do |text|
          normalized = normalize_record_contract_text(text, parameter[:name], fields)
          return nil unless normalized
          IR::Expression.new(normalized)
        end
        names = fields.map { |field| record_field_placeholder(field[:name]) }
        integer_candidates = (-2..2).to_a
        expressions.each do |expression|
          collect_integer_literals(expression.tree).each do |literal|
            integer_candidates.concat([literal - 1, literal, literal + 1])
          end
        end
        integer_candidates.uniq!
        domains = fields.map { |field| field[:type] == 'Bool' ? [false, true] : integer_candidates }
        domains.reduce([[]]) do |prefixes, domain|
          prefixes.flat_map { |prefix| domain.map { |value| prefix + [value] } }
        end.find do |tuple|
          environment = names.zip(tuple).to_h
          expressions.all? { |expression| expression.evaluate(environment) == true }
        end
      rescue IR::ParseError
        nil
      end

      def collect_integer_literals(node)
        case node[0]
        when :integer then [node[1]]
        when :unary then collect_integer_literals(node[2])
        when :binary then collect_integer_literals(node[2]) + collect_integer_literals(node[3])
        else []
        end
      end

      def lean_ordered_record_value(values)
        raise ArgumentError, 'record proof needs ordered fields' if values.empty?
        return "Value.pair (#{values.first}) Value.nil" if values.length == 1
        "Value.pair (#{values.first}) (#{lean_ordered_record_value(values.drop(1))})"
      end

      def emit_exception_proof(method, source_tree, ir_tree, expected_contract_term = nil, expected_source_term = nil, expected_shapes_term = nil, expected_total = nil)
        root = File.expand_path('../../..', __dir__)
        semantics = File.read(File.join(root, 'lean', 'RubyVow', 'KSemantics.lean'), encoding: 'UTF-8')
        params = method[:params].map { |item| item[:name] }
        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        posts = method[:clauses].select { |item| item[:kind] == 'ensures_on' }
        contract_term = lean_full_k_contract(method)
        expected_contract_term ||= contract_term
        expected_source_term ||= PrismBridge.lean_k_control(source_tree)
        expected_shapes_term ||= lean_policy_shapes(method)
        expected_total ||= 'true'
        pre_prop = requires.map { |text| "(#{lean_contract(text, params)})" }.join(' ∧ ')
        pre_prop = 'True' if pre_prop.empty?
        post_prop = posts.map do |clause|
          "(exception = #{lean_string(clause[:exception])} ∧ (#{lean_contract(clause[:text], params)}))"
        end.join(' ∨ ')
        environment_bindings = params.map { |name| "(#{lean_string(name)}, .integer #{name})" }.join(', ')
        existential = params.map { |name| "(#{name} : Int)" }.join(' ')
        witness = find_witness(method[:params], requires)
        raise ArgumentError, 'NO_NONVACUOUS_INPUT' unless witness
        witness_pre = requires.map do |text|
          rendered = text.dup
          params.zip(witness).sort_by { |name, _value| -name.length }.each do |name, value|
            rendered = rendered.gsub(/\b#{Regexp.escape(name)}\b/, value.to_s)
          end
          IR::Expression.new(rendered).lean
        end.map { |term| "(#{term})" }.join(' ∧ ')
        witness_pre = 'True' if witness_pre.empty?
        witness_bindings = params.zip(witness).map { |name, value| "(#{lean_string(name)}, .integer (#{value}))" }.join(', ')
        source_term = PrismBridge.lean_k_control(source_tree)
        output_term = PrismBridge.lean_ir_control(ir_tree)
        generated = <<~LEAN
          set_option autoImplicit false
          open RubyVow RubyVow.Soundness
          def sourceTerm : KExpr := #{source_term}
          def outputTerm : IRExpr := #{output_term}
          def functions : StaticCall := fun _ _ => .invalid
          def isAdmitted (environment : Environment) : Prop := ∃ #{existential}, environment = [#{environment_bindings}]
          def contract : FullKContract := #{contract_term}
          def expectedContract : FullKContract := #{expected_contract_term}
          def expectedSource : KExpr := #{expected_source_term}
          def expectedTargets : List String := [#{lean_string(method[:target])}]
          def expectedShapes : List (String × KShape) := [#{expected_shapes_term}]
          def expectedTotal : Bool := #{expected_total}
          def precondition (environment : Environment) : Prop := fullKPre functions contract environment
          def contractAllowed (environment : Environment) (outcome : Outcome) : Prop := fullKAllowed functions contract environment outcome
          def policy : FullKPolicy := { requiredTargets := [#{lean_string(method[:target])}], parameterShapes := [#{lean_policy_shapes(method)}], admitted := isAdmitted, requiresTotal := #{method[:mode] == 'total' ? 'true' : 'false'} }
          def certificate : FullKCertificate functions policy sourceTerm contract outputTerm where
            targetKeys := [#{lean_string(method[:target])}]
#{lean_admission_exact(method, indent: 10)}
            contractAllowed := by
              intro environment hadmitted hpre outcome observed
              rcases hadmitted with ⟨#{params.join(', ')}, henv⟩
              subst environment
              simp [observationsIR] at observed
              subst outcome
              simp_all [contractAllowed, precondition, fullKAllowed, fullKPre, contractFormula, contractFormulas,
                contract, lookup, assign, intAt, evalK, evalIR, outputTerm]
            nonVacuous := by
              refine ⟨[#{witness_bindings}], ?_, ?_⟩
              · exact ⟨#{witness.join(', ')}, rfl⟩
              · simp [precondition, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup,
                  intAt] <;> omega
            totality := by
              intro environment _ _
              exact ⟨evalIR functions environment outputTerm, rfl⟩
          theorem accepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal sourceTerm contract outputTerm certificate = true := by rfl
          theorem full_proof : fullKCovers policy certificate ∧
              (∃ environment, policy.admitted environment ∧ precondition environment) ∧
              (∀ environment, policy.admitted environment → precondition environment →
                observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                (∀ outcome, outcome ∈ observationsIR functions environment outputTerm → contractAllowed environment outcome) ∧
                (policy.requiresTotal = true → terminates functions environment outputTerm)) := by
            have hbase := fullK_accept_sound functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            have hthreeWay := fullK_accept_three_way_observation_correspondence functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            rcases hbase with ⟨hcovered, hnonvacuous, hbaseCorrespondence⟩
            rcases hthreeWay with ⟨_hthreeCovered, _hthreeNonvacuous, hcorrespondence⟩
            refine ⟨hcovered, hnonvacuous, ?_⟩
            intro environment hadmitted hpre
            have hbaseObservations := hbaseCorrespondence environment hadmitted hpre
            have hobservations := hcorrespondence environment hadmitted hpre
            rcases hobservations with ⟨hkir, hiruby, hkUnique, hiUnique, hrUnique, hallowed, hinvalid, htotality⟩
            refine ⟨hbaseObservations.1, ?_, ?_⟩
            · intro outcome observed
              exact hallowed outcome (by rw [hbaseObservations.1]; exact observed)
            · intro htotal
              exact htotality htotal

        LEAN
        [semantics, generated].join("\n")
      end

      def emit_mixed_exception_proof(method, source_tree, ir_tree, expected_contract_term = nil, expected_source_term = nil, expected_shapes_term = nil, expected_total = nil)
        root = File.expand_path('../../..', __dir__)
        semantics = File.read(File.join(root, 'lean', 'RubyVow', 'KSemantics.lean'), encoding: 'UTF-8')
        params = method[:params].map { |item| item[:name] }
        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        ensures = method[:clauses].select { |item| item[:kind] == 'ensures' }.map { |item| item[:text] }
        posts = method[:clauses].select { |item| item[:kind] == 'ensures_on' }
        contract_term = lean_full_k_contract(method)
        expected_contract_term ||= contract_term
        expected_source_term ||= PrismBridge.lean_k_control(source_tree)
        expected_shapes_term ||= lean_policy_shapes(method)
        expected_total ||= 'true'
        pre_prop = requires.map { |text| "(#{lean_contract(text, params)})" }.join(' ∧ ')
        pre_prop = 'True' if pre_prop.empty?
        normal_prop = ensures.map { |text| "(#{lean_contract(text, params, result_name: 'result')})" }.join(' ∧ ')
        exception_prop = posts.map do |clause|
          "(exception = #{lean_string(clause[:exception])} ∧ (#{lean_contract(clause[:text], params)}))"
        end.join(' ∨ ')
        branch = direct_mixed_exit_branch(method[:body])
        raise ArgumentError, 'MIXED_EXIT_BRANCH_REQUIRED' unless branch
        exception_guard = branch[:raise_when_true] ? branch[:condition] : "!(#{branch[:condition]})"
        normal_guard = branch[:raise_when_true] ? "!(#{branch[:condition]})" : branch[:condition]
        exception_witness = find_witness(method[:params], requires + [exception_guard])
        normal_witness = find_witness(method[:params], requires + [normal_guard])
        raise ArgumentError, 'MIXED_EXIT_NONVACUOUS_NOT_ESTABLISHED' unless exception_witness && normal_witness
        env_bindings = params.map { |name| "(#{lean_string(name)}, .integer #{name})" }.join(', ')
        admitted_environment = "[#{env_bindings}]"
        existential = params.map { |name| "(#{name} : Int)" }.join(' ')
        witness = find_witness(method[:params], requires)
        raise ArgumentError, 'NO_NONVACUOUS_INPUT' unless witness
        normal_result = IR::Expression.new(branch[:return_expression]).evaluate(params.zip(normal_witness).to_h)
        raise ArgumentError, 'INTEGER_BODY_REQUIRED' unless normal_result.is_a?(Integer)
        witness_pre = requires.map do |text|
          rendered = text.dup
          params.zip(witness).sort_by { |name, _value| -name.length }.each do |name, value|
            rendered.gsub!(/\b#{Regexp.escape(name)}\b/, value.to_s)
          end
          "(#{IR::Expression.new(rendered).lean})"
        end.join(' ∧ ')
        witness_pre = 'True' if witness_pre.empty?
        witness_bindings = params.zip(witness).map { |name, value| "(#{lean_string(name)}, .integer (#{value}))" }.join(', ')
        normal_bindings = params.zip(normal_witness).map { |name, value| "(#{lean_string(name)}, .integer (#{value}))" }.join(', ')
        exception_bindings = params.zip(exception_witness).map { |name, value| "(#{lean_string(name)}, .integer (#{value}))" }.join(', ')
        normal_quantified = normal_witness.join(', ')
        exception_quantified = exception_witness.join(', ')
        source_term = PrismBridge.lean_k_control(source_tree)
        output_term = PrismBridge.lean_ir_control(ir_tree)
        guard_prop = IR::Expression.new(branch[:condition]).lean
        normal_result_term = lean_contract(branch[:return_expression], params).gsub('intAt environment', "intAt #{admitted_environment}")
        raised_outcome = ".raised #{lean_string(branch[:exception])}"
        normal_outcome = ".normal (.integer (#{normal_result_term}))"
        true_outcome = branch[:raise_when_true] ? raised_outcome : normal_outcome
        false_outcome = branch[:raise_when_true] ? normal_outcome : raised_outcome
        contract_allowed_proof = <<~LEAN
          by_cases hguard : #{guard_prop}
          · have h_eval : evalIR functions #{admitted_environment} outputTerm = #{true_outcome} := by
              simp [evalIR, outputTerm, intAt, lookup, rubyTruthy, hguard]
            have h_observed : outcome = evalIR functions #{admitted_environment} outputTerm := by
              simpa [observationsIR] using observed
            rw [h_eval] at h_observed
            subst outcome
            simp_all [contractAllowed, precondition, fullKAllowed, fullKPre, contractFormula, contractFormulas,
              contract, intAt, lookup, assign, evalK, hguard] <;> omega
          · have h_eval : evalIR functions #{admitted_environment} outputTerm = #{false_outcome} := by
              simp [evalIR, outputTerm, intAt, lookup, rubyTruthy, hguard]
            have h_observed : outcome = evalIR functions #{admitted_environment} outputTerm := by
              simpa [observationsIR] using observed
            rw [h_eval] at h_observed
            subst outcome
            simp_all [contractAllowed, precondition, fullKAllowed, fullKPre, contractFormula, contractFormulas,
              contract, intAt, lookup, assign, evalK, hguard] <;> omega
        LEAN
        generated = <<~LEAN
          set_option autoImplicit false
          open RubyVow RubyVow.Soundness
          def sourceTerm : KExpr := #{source_term}
          def outputTerm : IRExpr := #{output_term}
          def functions : StaticCall := fun _ _ => .invalid
          def isAdmitted (environment : Environment) : Prop := ∃ #{existential}, environment = [#{env_bindings}]
          def contract : FullKContract := #{contract_term}
          def expectedContract : FullKContract := #{expected_contract_term}
          def expectedSource : KExpr := #{expected_source_term}
          def expectedTargets : List String := [#{lean_string(method[:target])}]
          def expectedShapes : List (String × KShape) := [#{expected_shapes_term}]
          def expectedTotal : Bool := #{expected_total}
          def precondition (environment : Environment) : Prop := fullKPre functions contract environment
          def contractAllowed (environment : Environment) (outcome : Outcome) : Prop := fullKAllowed functions contract environment outcome
          def policy : FullKPolicy := { requiredTargets := [#{lean_string(method[:target])}], parameterShapes := [#{lean_policy_shapes(method)}], admitted := isAdmitted, requiresTotal := #{method[:mode] == 'total' ? 'true' : 'false'} }
          def normalWitnessEnvironment : Environment := [#{normal_bindings}]
          def exceptionWitnessEnvironment : Environment := [#{exception_bindings}]
          def certificate : FullKCertificate functions policy sourceTerm contract outputTerm where
            targetKeys := [#{lean_string(method[:target])}]
#{lean_admission_exact(method, indent: 10)}
            contractAllowed := by
              intro environment hadmitted hpre outcome observed
              rcases hadmitted with ⟨#{params.join(', ')}, henv⟩
              subst environment
#{contract_allowed_proof.lines.map { |line| "              #{line}" }.join}
            nonVacuous := by
              refine ⟨[#{witness_bindings}], ?_, ?_⟩
              · exact ⟨#{witness.join(', ')}, rfl⟩
              · simp [precondition, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup,
                  intAt] <;> omega
            totality := by
              intro environment _ _
              exact ⟨evalIR functions environment outputTerm, rfl⟩
          theorem accepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal sourceTerm contract outputTerm certificate = true := by rfl
          theorem normal_exit_nonvacuous : isAdmitted normalWitnessEnvironment ∧
              precondition normalWitnessEnvironment ∧
              evalIR functions normalWitnessEnvironment outputTerm = .normal (.integer (#{normal_result})) := by
            refine ⟨?_, ?_, ?_⟩
            · exact ⟨#{normal_quantified}, rfl⟩
            · simp [precondition, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup,
                intAt] <;> omega
            · simp [evalIR, outputTerm, intAt, lookup, rubyTruthy, normalWitnessEnvironment]
          theorem exception_exit_nonvacuous : isAdmitted exceptionWitnessEnvironment ∧
              precondition exceptionWitnessEnvironment ∧
              evalIR functions exceptionWitnessEnvironment outputTerm = .raised #{lean_string(branch[:exception])} := by
            refine ⟨?_, ?_, ?_⟩
            · exact ⟨#{exception_quantified}, rfl⟩
            · simp [precondition, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup,
                intAt] <;> omega
            · simp [evalIR, outputTerm, intAt, lookup, rubyTruthy, exceptionWitnessEnvironment]
          theorem full_proof : fullKCovers policy certificate ∧
              (∃ environment, policy.admitted environment ∧ precondition environment) ∧
              (∀ environment, policy.admitted environment → precondition environment →
                observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                (∀ outcome, outcome ∈ observationsIR functions environment outputTerm → contractAllowed environment outcome) ∧
                (policy.requiresTotal = true → terminates functions environment outputTerm)) := by
            have hbase := fullK_accept_sound functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            have hthreeWay := fullK_accept_three_way_observation_correspondence functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            rcases hbase with ⟨hcovered, hnonvacuous, hbaseCorrespondence⟩
            rcases hthreeWay with ⟨_hthreeCovered, _hthreeNonvacuous, hcorrespondence⟩
            refine ⟨hcovered, hnonvacuous, ?_⟩
            intro environment hadmitted hpre
            have hbaseObservations := hbaseCorrespondence environment hadmitted hpre
            have hobservations := hcorrespondence environment hadmitted hpre
            rcases hobservations with ⟨hkir, hiruby, hkUnique, hiUnique, hrUnique, hallowed, hinvalid, htotality⟩
            refine ⟨hbaseObservations.1, ?_, ?_⟩
            · intro outcome observed
              exact hallowed outcome (by rw [hbaseObservations.1]; exact observed)
            · intro htotal
              exact htotality htotal

        LEAN
        [semantics, generated].join("\n")
      end

      def emit_proof(method, source_tree, ir_tree, emitted, expected_contract_term = nil, expected_source_term = nil, expected_shapes_term = nil, expected_total = nil)
        root = File.expand_path('../../..', __dir__)
        semantics = File.read(File.join(root, 'lean', 'RubyVow', 'KSemantics.lean'), encoding: 'UTF-8')
        params = method[:params].map { |item| item[:name] }
        requires = method[:clauses].select { |item| item[:kind] == 'requires' }.map { |item| item[:text] }
        ensures = method[:clauses].select { |item| item[:kind] == 'ensures' }.map { |item| item[:text] }
        contract_term = lean_full_k_contract(method)
        expected_contract_term ||= contract_term
        expected_source_term ||= PrismBridge.lean_k_control(source_tree)
        expected_shapes_term ||= lean_policy_shapes(method)
        expected_total ||= 'true'
        pre_terms = requires.map { |text| lean_contract(text, params) }
        pre_prop = pre_terms.map { |term| "(#{term})" }.join(' ∧ ')
        pre_prop = 'True' if pre_prop.empty?
        parameter_pre_prop = requires.map { |text| IR::Expression.new(text).lean }.map { |term| "(#{term})" }.join(' ∧ ')
        parameter_pre_prop = 'True' if parameter_pre_prop.empty?
        post_terms = ensures.map { |text| lean_contract(text, params, result_name: 'result') }
        post_prop = post_terms.map { |term| "(#{term})" }.join(' ∧ ')
        env_bindings = params.map do |name|
          "(#{lean_string(name)}, .integer #{name})"
        end.join(', ')
        existential = params.map { |name| "(#{name} : Int)" }.join(' ')
        existential = '(_unit : Unit)' if existential.empty?
        admitted_environment = params.empty? ? 'environment = []' : "environment = [#{env_bindings}]"
        admitted_pattern = params.empty? ? '_unit, henv' : "#{params.join(', ')}, henv"
        witness = find_witness(params, requires)
        raise ArgumentError, 'NO_NONVACUOUS_INPUT' unless witness
        witness_pre_prop = requires.map do |text|
          rendered = text.dup
          params.zip(witness).sort_by { |name, _value| -name.length }.each do |name, value|
            rendered = rendered.gsub(/\b#{Regexp.escape(name)}\b/, value.to_s)
          end
          IR::Expression.new(rendered).lean
        end.map { |term| "(#{term})" }.join(' ∧ ')
        witness_pre_prop = 'True' if witness_pre_prop.empty?
        witness_bindings = params.zip(witness).map { |name, value| "(#{lean_string(name)}, .integer (#{value}))" }.join(', ')
        k_term = PrismBridge.lean_k_control(source_tree)
        ir_term = PrismBridge.lean_ir_control(ir_tree)
        body_expression_tree = inline_integer_source_tree(source_tree)
        theorem_lines = ensures.each_with_index.map do |claim, index|
          claim_expression = IR::Expression.new(claim)
          formula_tree = substitute_expression_variable(claim_expression.tree, 'result', body_expression_tree)
          formula = claim_expression.send(:emit, formula_tree, :lean)
          "theorem rubyvow_post_#{index + 1} #{params.map { |name| "(#{name} : Int)" }.join(' ')} (hpre : #{pre_prop}) : #{formula} := by omega"
        end
        generated = <<~LEAN
          set_option autoImplicit false
          open RubyVow RubyVow.Soundness

          def sourceTerm : KExpr := #{k_term}
          def outputTerm : IRExpr := #{ir_term}
          def functions : StaticCall := fun _ _ => .invalid
          def isAdmitted (environment : Environment) : Prop := ∃ #{existential}, #{admitted_environment}
          def contract : FullKContract := #{contract_term}
          def expectedContract : FullKContract := #{expected_contract_term}
          def expectedSource : KExpr := #{expected_source_term}
          def expectedTargets : List String := [#{lean_string(method[:target])}]
          def expectedShapes : List (String × KShape) := [#{expected_shapes_term}]
          def expectedTotal : Bool := #{expected_total}
          def precondition (environment : Environment) : Prop := fullKPre functions contract environment
          def contractAllowed (environment : Environment) (outcome : Outcome) : Prop := fullKAllowed functions contract environment outcome
          def policy : FullKPolicy := {
            requiredTargets := [#{lean_string(method[:target])}], parameterShapes := [#{lean_policy_shapes(method)}],
            admitted := isAdmitted, requiresTotal := #{method[:mode] == 'total' ? 'true' : 'false'}
          }
          def certificate : FullKCertificate functions policy sourceTerm contract outputTerm where
            targetKeys := [#{lean_string(method[:target])}]
#{lean_admission_exact(method, indent: 10)}
            contractAllowed := by
              intro environment hadmitted hpre outcome observed
              rcases hadmitted with ⟨#{admitted_pattern}⟩
              subst environment
              simp [observationsIR] at observed
              subst outcome
              simp [contractAllowed, precondition, fullKAllowed, fullKPre, contractFormula, contractFormulas,
                contract, intAt, lookup, assign, evalK, evalIR, outputTerm] at hpre ⊢ <;> omega
            nonVacuous := by
              refine ⟨[#{witness_bindings}], ?_, ?_⟩
              · exact ⟨#{params.empty? ? '()' : witness.join(', ')}, rfl⟩
              · simp [precondition, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup,
                  intAt] <;> omega
            totality := by
              intro environment _ _
              exact ⟨evalIR functions environment outputTerm, rfl⟩
          theorem accepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal sourceTerm contract outputTerm certificate = true := by rfl
          theorem full_proof : fullKCovers policy certificate ∧
              (∃ environment, policy.admitted environment ∧ precondition environment) ∧
              (∀ environment, policy.admitted environment → precondition environment →
                observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                (∀ outcome, outcome ∈ observationsIR functions environment outputTerm → contractAllowed environment outcome) ∧
                (policy.requiresTotal = true → terminates functions environment outputTerm)) := by
            have hbase := fullK_accept_sound functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            have hthreeWay := fullK_accept_three_way_observation_correspondence functions policy sourceTerm contract outputTerm expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
            rcases hbase with ⟨hcovered, hnonvacuous, hbaseCorrespondence⟩
            rcases hthreeWay with ⟨_hthreeCovered, _hthreeNonvacuous, hcorrespondence⟩
            refine ⟨hcovered, hnonvacuous, ?_⟩
            intro environment hadmitted hpre
            have hbaseObservations := hbaseCorrespondence environment hadmitted hpre
            have hobservations := hcorrespondence environment hadmitted hpre
            rcases hobservations with ⟨hkir, hiruby, hkUnique, hiUnique, hrUnique, hallowed, hinvalid, htotality⟩
            refine ⟨hbaseObservations.1, ?_, ?_⟩
            · intro outcome observed
              exact hallowed outcome (by rw [hbaseObservations.1]; exact observed)
            · intro htotal
              exact htotality htotal

          #{theorem_lines.map { |line| line.sub("(hpre : #{pre_prop})", "(hpre : #{parameter_pre_prop})") }.join("\n")}
        LEAN
        [semantics, generated].join("\n")
      end

      def inline_integer_source_tree(tree)
        raise ArgumentError, 'FULL_K_CALL_RESULT_UNSUPPORTED' unless tree.is_a?(Array)
        case tree[0].to_sym
        when :expr then inline_integer_source_tree(tree.fetch(1))
        when :int then [:integer, Integer(tree.fetch(1))]
        when :var then [:var, tree.fetch(1).to_s]
        when :binary then [:binary, tree.fetch(1).to_s,
          inline_integer_source_tree(tree.fetch(2)), inline_integer_source_tree(tree.fetch(3))]
        when :unary then [:unary, tree.fetch(1).to_s, inline_integer_source_tree(tree.fetch(2))]
        when :inline
          bound = tree.fetch(1).to_s
          value = inline_integer_source_tree(tree.fetch(2))
          substitute_expression_variable(inline_integer_source_tree(tree.fetch(3)), bound, value)
        else
          raise ArgumentError, 'FULL_K_CALL_RESULT_UNSUPPORTED'
        end
      end

      def substitute_expression_variable(tree, name, replacement)
        case tree[0]
        when :var
          tree[1].to_s == name.to_s ? replacement : tree
        when :unary
          [:unary, tree[1], substitute_expression_variable(tree[2], name, replacement)]
        when :binary
          [:binary, tree[1], substitute_expression_variable(tree[2], name, replacement),
            substitute_expression_variable(tree[3], name, replacement)]
        when :if
          [:if, *tree.drop(1).map { |child| substitute_expression_variable(child, name, replacement) }]
        else
          tree
        end
      end

      def append_translation_composition(generated, source_expression, output_expression, typed_composition: nil)
        root = File.expand_path('../../..', __dir__)
        bridge = File.read(File.join(root, 'lean', 'RubyVow', 'PrismBridge.lean'), encoding: 'UTF-8')
          .sub(/^import RubyVow\.KSemantics\s*/, '')
        composition = <<~LEAN

          open RubyVow.PrismBridge
          def rubyvowBridgeSource : BridgeExpr := #{source_expression}
          def rubyvowBridgeOutput : BridgeExpr := #{output_expression}
          def rubyvowTranslation : TranslationCertificate := {
            source := rubyvowBridgeSource, output := rubyvowBridgeOutput,
            sourceK := sourceTerm, outputIR := outputTerm, rows := flatten rubyvowBridgeSource
          }
          theorem rubyvowTranslationValid : certificateValid rubyvowTranslation := by
            simp [certificateValid, rubyvowTranslation, rubyvowBridgeSource, rubyvowBridgeOutput, sourceTerm, outputTerm,
              toK, lower, flatten, flattenAt, rowAt]
          theorem rubyvowFullKTranslationComposition :
              (fullKCovers policy certificate ∧
               (∃ environment, policy.admitted environment ∧ fullKPre functions contract environment) ∧
               (∀ environment, policy.admitted environment → fullKPre functions contract environment →
                 (observationsK functions environment sourceTerm = observationsIR functions environment outputTerm ∧
                  observationsIR functions environment outputTerm =
                    observationsRuby functions environment (eraseIR outputTerm) ∧
                  (∀ outcome, outcome ∈ observationsRuby functions environment (eraseIR outputTerm) →
                    fullKAllowed functions contract environment outcome) ∧
                  Outcome.invalid ∉ observationsRuby functions environment (eraseIR outputTerm) ∧
                  (policy.requiresTotal = true → terminates functions environment outputTerm)))) ∧
              (∀ environment, policy.admitted environment → fullKPre functions contract environment →
                observationsK functions environment sourceTerm =
                  observationsRuby functions environment (toRuby rubyvowBridgeOutput)) := by
            exact fullK_accept_with_source_generated_ast_correspondence rubyvowTranslation rubyvowTranslationValid
              functions policy contract expectedTargets expectedSource expectedContract expectedShapes
              expectedTotal certificate accepted
        LEAN
        acceptance = if typed_composition
                       File.read(File.join(root, 'lean', 'RubyVow', 'AcceptanceSoundness.lean'), encoding: 'UTF-8')
                         .split(/\n(?=def positiveExamplePolicy)/, 2).first
                         .sub(/^import RubyVow\.PrismBridge\s*/, '')
                     else
                       ''
                     end
        [generated, bridge, acceptance, composition, typed_composition].compact.reject(&:empty?).join("\n")
      end

      def emit_typed_acceptance_composition(method, source_tree)
        context = method[:params].reduce('emptyTypeContext') do |current, parameter|
          "(extendTypeContext #{current} #{lean_string(parameter[:name])} #{lean_k_type_term(parameter[:type] == 'Bool' ? :boolean : :integer)})"
        end
        variable_types = method[:params].to_h do |parameter|
          [parameter[:name].to_s, parameter[:type] == 'Bool' ? :boolean : :integer]
        end
        outcome_type = method[:return_type] == 'Bool' ? :boolean : :integer
        source_proof = lean_typed_control_proof(source_tree, 'typedContext', variable_types)
        return nil unless source_proof && lean_k_control_type(source_tree, variable_types) == outcome_type
        witness = find_witness(method[:params], method[:clauses].select { |clause| clause[:kind] == 'requires' }.map { |clause| clause[:text] })
        return nil unless witness
        witness_bindings = method[:params].zip(witness).map do |parameter, value|
          "(#{lean_string(parameter[:name])}, #{lean_typed_value_term(value, parameter[:type])})"
        end.join(', ')
        witness_terms = method[:params].zip(witness).map do |parameter, value|
          lean_typed_value_term(value, parameter[:type]).delete_prefix('.integer ').delete_prefix('.boolean ')
        end.join(', ')
        witness_terms = '()' if method[:params].empty?
        typed_environment_proof = lean_typed_environment_proof(method[:params], witness)
        output_type_term = lean_k_type_term(outcome_type)

        <<~LEAN

          def typedContext : TypeContext := #{context}
          def typedSignatures : KCallContext := fun _ => none
          def typedSource : KOutcomeTyped typedContext typedSignatures sourceTerm (.normal #{output_type_term}) :=
            KOutcomeTyped.normal (#{source_proof})
          def typedContract : TypedOutcomeContract typedContext typedSignatures (.normal #{output_type_term}) := {
            pre := fun environment => fullKPre functions contract environment,
            post := fun environment outcome => fullKAllowed functions contract environment outcome
          }
          def typedPolicy : TypedAcceptancePolicy typedContext := {
            requiredTargets := policy.requiredTargets,
            admitted := policy.admitted,
            requiresTotal := policy.requiresTotal
          }
          def typedWitnessEnvironment : Environment := [#{witness_bindings}]
          theorem typedWitnessAdmitted : typedPolicy.admitted typedWitnessEnvironment := by
            exact ⟨#{witness_terms}#{witness_terms.empty? ? '' : ', '}rfl⟩
          theorem typedWitnessHasType : HasTypedEnvironment typedWitnessEnvironment typedContext := by
            #{typed_environment_proof.lines.map { |line| "#{line}" }.join}
          theorem typedWitnessPrecondition : typedContract.pre typedWitnessEnvironment := by
            simp [typedContract, fullKPre, contractFormulas, contractFormula, contract, evalK, lookup, intAt,
              typedWitnessEnvironment] <;> omega
          def typedCallsRespect : CallsRespectTypes functions typedSignatures := by
            intro name signature argument signaturePresent argumentTyped
            simp [typedSignatures] at signaturePresent
          def typedEvidence :
              TypedAcceptanceEvidence typedPolicy functions typedContract sourceTerm outputTerm := {
            targetKeys := certificate.targetKeys,
            postcondition := by
              intro environment hadmitted environmentTyped precondition outcome observed
              have acceptedFacts := of_decide_eq_true accepted
              rcases acceptedFacts with ⟨_, _, _, _, _, _, _, _, outputMatches⟩
              have contractPost := certificate.contractAllowed environment hadmitted precondition outcome observed
              have typedEvaluation := typed_call_or_raise_evaluation_total_unique functions typedSignatures
                typedCallsRespect typedSource environment environmentTyped
              rcases typedEvaluation with ⟨sourceOutcome, evaluatedK, sourceOutcomeTyped, _⟩
              have evaluatedIR : evalIR functions environment outputTerm = sourceOutcome := by
                rw [outputMatches]
                exact (typed_k_ir_outcome_correspond functions environment sourceTerm sourceOutcome).mp evaluatedK
              have outcomeMatches : outcome = sourceOutcome := by
                have singleton := List.mem_singleton.mp observed
                rw [evaluatedIR] at singleton
                exact singleton
              subst outcome
              exact ⟨sourceOutcomeTyped, contractPost⟩
          }
          theorem typedAcceptAccepted :
              typedAccept typedPolicy functions typedContract sourceTerm outputTerm typedEvidence = true := by
            unfold typedAccept
            rw [decide_eq_true_eq]
            have acceptedFacts := of_decide_eq_true accepted
            rcases acceptedFacts with ⟨targetKeysMatch, _, _, _, _, _, targetsUnique, targetsNonempty, outputMatches⟩
            exact ⟨targetsNonempty, targetsUnique, by simpa [typedEvidence, typedPolicy] using targetKeysMatch, outputMatches⟩
          theorem typedTranslationAcceptance : typedCovers typedPolicy typedEvidence := by
            have result := typed_accept_translation_sound rubyvowTranslation rubyvowTranslationValid
              functions typedSignatures typedCallsRespect typedSource typedPolicy typedContract typedEvidence
              typedAcceptAccepted typedWitnessEnvironment typedWitnessAdmitted typedWitnessHasType
              typedWitnessPrecondition
            exact result.1
        LEAN
      rescue ArgumentError, TypeError, KeyError
        nil
      end

      def lean_typed_control_proof(tree, context, variables)
        case tree&.first&.to_s
        when 'expr'
          lean_typed_expression_proof(tree.fetch(1), context, variables)
        when 'ite'
          condition = lean_typed_expression_proof(tree.fetch(1), context, variables)
          yes = lean_typed_control_proof(tree.fetch(2), context, variables)
          no = lean_typed_control_proof(tree.fetch(3), context, variables)
          condition_type = lean_k_expression_type(tree.fetch(1), variables)
          yes_type = lean_k_control_type(tree.fetch(2), variables)
          no_type = lean_k_control_type(tree.fetch(3), variables)
          return nil unless condition && condition_type == :boolean && yes && no && yes_type == no_type
          "KTypedIn.branch (#{condition}) (#{yes}) (#{no})"
        else
          nil
        end
      end

      def lean_typed_expression_proof(tree, context, variables)
        tag = tree&.first&.to_s
        case tag
        when 'int'
          "KTypedIn.integer #{context} (#{Integer(tree.fetch(1))})"
        when 'bool'
          "KTypedIn.boolean #{context} #{!!tree.fetch(1)}"
        when 'var'
          name = tree.fetch(1).to_s
          type = variables[name]
          return nil unless type
          "KTypedIn.var #{context} #{lean_string(name)} #{lean_k_type_term(type)} (by simp [typedContext, extendTypeContext, emptyTypeContext])"
        when 'unary'
          child = lean_typed_expression_proof(tree.fetch(2), context, variables)
          constructor = { '-' => 'negate', '!' => 'not' }[tree.fetch(1).to_s]
          child && constructor && "KTypedIn.#{constructor} (#{child})"
        when 'binary'
          left = lean_typed_expression_proof(tree.fetch(2), context, variables)
          right = lean_typed_expression_proof(tree.fetch(3), context, variables)
          constructor = { '+' => 'add', '-' => 'subtract', '*' => 'multiply', '==' => 'equal', '!=' => 'notEqual',
            '<' => 'less', '<=' => 'lessEqual', '>' => 'greater', '>=' => 'greaterEqual',
            '&&' => 'andThen', '||' => 'orElse' }[tree.fetch(1).to_s]
          left && right && constructor && "KTypedIn.#{constructor} (#{left}) (#{right})"
        else
          nil
        end
      rescue ArgumentError, KeyError, TypeError
        nil
      end

      def lean_k_control_type(tree, variables)
        case tree&.first&.to_s
        when 'expr' then lean_k_expression_type(tree.fetch(1), variables)
        when 'ite'
          yes = lean_k_control_type(tree.fetch(2), variables)
          no = lean_k_control_type(tree.fetch(3), variables)
          yes == no ? yes : nil
        else nil
        end
      rescue ArgumentError, KeyError, TypeError
        nil
      end

      def lean_k_expression_type(tree, variables)
        case tree&.first&.to_s
        when 'int' then :integer
        when 'bool' then :boolean
        when 'var' then variables[tree.fetch(1).to_s]
        when 'unary'
          { '-' => :integer, '!' => :boolean }[tree.fetch(1).to_s]
        when 'binary'
          operator = tree.fetch(1).to_s
          left = lean_k_expression_type(tree.fetch(2), variables)
          right = lean_k_expression_type(tree.fetch(3), variables)
          return nil unless left && right
          %w[== != < <= > >= && ||].include?(operator) ? :boolean : %w[+ - *].include?(operator) ? :integer : nil
        else nil
        end
      rescue ArgumentError, KeyError, TypeError
        nil
      end

      def lean_k_type_term(type)
        { integer: '.integer', boolean: '.boolean', nil: '.nil' }.fetch(type.to_sym)
      end

      def lean_typed_value_term(value, type)
        type.to_s == 'Bool' || type.to_sym == :boolean ? ".boolean #{value ? 'true' : 'false'}" : ".integer (#{Integer(value)})"
      end

      def lean_typed_environment_proof(params, witness)
        lines = ['intro name type contextHasType']
        emit_case = nil
        emit_case = lambda do |index, indent|
          if index >= params.length
            rejected_names = params.each_index.map { |item| "sameName#{item}" }.join(', ')
            lines << "#{indent}simp [typedContext, extendTypeContext, emptyTypeContext, #{rejected_names}] at contextHasType"
            next
          end
          parameter = params.fetch(index)
          lines << "#{indent}by_cases sameName#{index} : name = #{lean_string(parameter[:name])}"
          lines << "#{indent}· subst name"
          type_term = lean_k_type_term(parameter[:type] == 'Bool' ? :boolean : :integer)
          lines << "#{indent}  have sameType : type = #{type_term} := (Option.some.inj (by simpa [typedContext, extendTypeContext, emptyTypeContext] using contextHasType)).symm"
          lines << "#{indent}  subst type"
          value_term = lean_typed_value_term(witness[index], parameter[:type])
          value_type_proof = if parameter[:type] == 'Bool'
                               ".boolean #{witness[index] ? 'true' : 'false'}"
                             else
                               ".integer (#{Integer(witness[index])})"
                             end
          lines << "#{indent}  exact ⟨#{value_term}, by simp [typedWitnessEnvironment, lookup], #{value_type_proof}⟩"
          lines << "#{indent}·"
          emit_case.call(index + 1, "#{indent}  ")
        end
        emit_case.call(0, '  ')
        lines.join("\n")
      end

      def find_witness(params, requires)
        expressions = requires.map { |text| IR::Expression.new(text) }
        names = params.map { |parameter| parameter.is_a?(Hash) ? parameter[:name] : parameter }
        domains = params.map do |parameter|
          type = parameter.is_a?(Hash) ? parameter[:type] : 'Integer'
          case type
          when 'Bool' then [false, true]
          when 'Nil' then [nil]
          else (-8..8).to_a
          end
        end
        tuples = domains.reduce([[]]) { |prefixes, domain| prefixes.flat_map { |prefix| domain.map { |value| prefix + [value] } } }
        tuples.find do |tuple|
          environment = names.zip(tuple).to_h
          expressions.all? { |expression| expression.evaluate(environment) == true }
        end
      end

      def lean_boolean_contract(text, params, result_name: nil)
        tree = IR::Expression.new(text).tree
        environment = params.to_h { |parameter| [parameter.is_a?(Hash) ? parameter[:name] : parameter, :boolean] }
        environment[result_name] = :boolean if result_name
        lean_boolean_term(tree, environment, result_name: result_name)
      end

      # Render user contract expressions as K syntax. The Lean checker receives
      # only these data constructors and evaluates them itself; it never trusts
      # a producer-supplied `Environment → Prop` or `Outcome → Prop` closure.
      def lean_contract_data(text, params, result_name: nil, records: {})
        normalized = text.to_s
        records.each do |parameter, fields|
          fields.each do |field|
            normalized.gsub!(/(?<![A-Za-z0-9_])#{Regexp.escape(parameter)}\.#{Regexp.escape(field[:name])}(?![A-Za-z0-9_])/,
              record_field_placeholder(field[:name]))
          end
        end
        expression = IR::Expression.new(normalized)
        field_locations = records.flat_map do |parameter, fields|
          fields.each_with_index.map { |field, index| [record_field_placeholder(field[:name]), [parameter, index]] }
        end.to_h
        contract_data_node(expression.tree, field_locations, result_name: result_name)
      end

      def lean_full_k_contract(method)
        records = method[:params].each_with_object({}) do |parameter, out|
          fields = method[:records][parameter[:type]]
          out[parameter[:name]] = fields if fields
        end
        formulas = ->(kind, result: false) do
          method[:clauses].select { |clause| clause[:kind] == kind }.map do |clause|
            "(#{lean_contract_data(clause[:text], method[:params].map { |item| item[:name] }, result_name: (result ? 'result' : nil), records: records)})"
          end
        end
        pre = formulas.call('requires').join(', ')
        ensures = formulas.call('ensures', result: true).join(', ')
        fails = method[:clauses].select { |clause| clause[:kind] == 'fails' }.map do |clause|
          lean_string(clause[:text].split(/[\s,]+/).first)
        end.join(', ')
        on = method[:clauses].select { |clause| clause[:kind] == 'ensures_on' }.map do |clause|
          expression = lean_contract_data(clause[:text], method[:params].map { |item| item[:name] }, records: records)
          "(#{lean_string(clause[:exception])}, [#{expression}])"
        end.join(', ')
        "{ preconditions := [#{pre}], ensures := [#{ensures}], fails := [#{fails}], ensuresOn := [#{on}] }"
      end

      def contract_data_node(node, field_locations, result_name: nil)
        case node[0]
        when :integer then ".integer (#{node[1]})"
        when :nil then '.nil'
        when :var
          return ".boolean #{node[1]}" if %w[true false].include?(node[1])
          return ".variable #{lean_string('result')}" if node[1] == result_name
          if (location = field_locations[node[1]])
            parameter, index = location
            value = ".variable #{lean_string(parameter)}"
            index.times { value = ".second (#{value})" }
            return ".first (#{value})"
          end
          ".variable #{lean_string(node[1])}"
        when :unary
          constructor = node[1] == '!' ? 'not' : 'negate'
          ".#{constructor} (#{contract_data_node(node[2], field_locations, result_name: result_name)})"
        when :if
          ".branch (#{contract_data_node(node[1], field_locations, result_name: result_name)}) " \
            "(#{contract_data_node(node[2], field_locations, result_name: result_name)}) " \
            "(#{contract_data_node(node[3], field_locations, result_name: result_name)})"
        when :binary
          constructor = { '+' => 'add', '-' => 'subtract', '*' => 'multiply', '==' => 'equal', '!=' => 'notEqual',
            '<' => 'less', '<=' => 'lessEqual', '>' => 'greater', '>=' => 'greaterEqual', '&&' => 'andThen', '||' => 'orElse' }.fetch(node[1])
          ".#{constructor} (#{contract_data_node(node[2], field_locations, result_name: result_name)}) " \
            "(#{contract_data_node(node[3], field_locations, result_name: result_name)})"
        else raise ArgumentError, "unsupported contract data node #{node[0]}"
        end
      end

      def lean_boolean_term(node, environment, result_name: nil)
        case node[0]
        when :var
          if node[1] == 'true'
            'true'
          elsif node[1] == 'false'
            'false'
          elsif node[1] == result_name
            'result'
          elsif environment[node[1]] == :boolean
            "boolAt environment #{lean_string(node[1])}"
          else
            raise ArgumentError, "unsupported Boolean contract variable #{node[1]}"
          end
        when :unary
          raise ArgumentError, 'only Boolean negation is supported in Boolean contracts' unless node[1] == '!'
          "(!#{lean_boolean_term(node[2], environment, result_name: result_name)})"
        when :binary
          case node[1]
          when '&&'
            left = lean_boolean_term(node[2], environment, result_name: result_name)
            right = lean_boolean_term(node[3], environment, result_name: result_name)
            "(#{left} && #{right})"
          when '||'
            left = lean_boolean_term(node[2], environment, result_name: result_name)
            right = lean_boolean_term(node[3], environment, result_name: result_name)
            "(#{left} || #{right})"
          when '==' then "(decide (#{lean_boolean_value_term(node[2], environment, result_name: result_name)} = #{lean_boolean_value_term(node[3], environment, result_name: result_name)}))"
          when '!=' then "(!(decide (#{lean_boolean_value_term(node[2], environment, result_name: result_name)} = #{lean_boolean_value_term(node[3], environment, result_name: result_name)})))"
          else raise ArgumentError, "unsupported Boolean contract operator #{node[1]}"
          end
        else
          raise ArgumentError, "unsupported Boolean contract expression #{node[0]}"
        end
      end

      def lean_boolean_value_term(node, environment, result_name: nil)
        case node[0]
        when :nil then 'Value.nil'
        when :var
          if node[1] == 'true'
            'Value.boolean true'
          elsif node[1] == 'false'
            'Value.boolean false'
          elsif node[1] == result_name
            'Value.boolean result'
          elsif environment[node[1]] == :boolean
            "Value.boolean (boolAt environment #{lean_string(node[1])})"
          else
            raise ArgumentError, "unsupported Boolean contract value #{node[1]}"
          end
        when :unary
          raise ArgumentError, 'only Boolean negation is supported in Boolean contract values' unless node[1] == '!'
          "Value.boolean (!#{lean_boolean_term(node[2], environment, result_name: result_name)})"
        when :binary
          term = lean_boolean_term(node, environment, result_name: result_name)
          "Value.boolean #{term}"
        else
          raise ArgumentError, "unsupported Boolean contract value #{node[0]}"
        end
      end

      def variables(node)
        case node[0]
        when :var then %w[true false].include?(node[1]) ? [] : [node[1]]
        when :binary then variables(node[2]) + variables(node[3])
        when :unary then variables(node[2])
        else []
        end.uniq
      end

      def lean_contract(text, params, result_name: nil)
        names = params + (result_name ? [result_name] : [])
        expression = IR::Expression.new(text)
        tokens = expression.lean
        names.sort_by(&:length).reverse_each do |name|
          replacement = name == result_name ? name : "intAt environment #{lean_string(name)}"
          tokens = tokens.gsub(/\b#{Regexp.escape(name)}\b/, replacement)
        end
        tokens
      end

      def method_result(method, status, proof, errors, **details)
        { target: method[:target], status: status, proof: proof,
          proof_digest: proof && Digest::SHA256.hexdigest(proof), errors: errors }.merge(details)
      end

      def translation_failure_details(translated)
        errors = Array(translated[:errors])
        codes = errors.map { |item| item[:code] || item['code'] }.compact.map(&:to_s)
        diagnostics = errors.filter_map do |item|
          code = (item[:code] || item['code']).to_s
          message = item[:message] || item['message']
          next unless code.start_with?('LEAN_') || message.to_s.match?(/Lean timed out|Lean unavailable|process timed out/i)
          sanitized_lean_diagnostic(message || code)
        end
        Array(translated[:obligations]).each do |obligation|
          evidence = obligation[:evidence] || obligation['evidence'] || {}
          output = evidence[:lean_output] || evidence['lean_output']
          next unless output
          diagnostic = sanitized_lean_diagnostic(output)
          diagnostics << diagnostic if diagnostic
          codes << diagnostic if %w[LEAN_TIMEOUT LEAN_UNAVAILABLE].include?(diagnostic)
        end
        codes << 'K_TRANSLATION_UNKNOWN' if codes.empty?
        [codes.uniq, diagnostics.uniq]
      end

      def sanitized_lean_diagnostic(output)
        text = output.to_s
        return nil if text.empty?
        return 'LEAN_TIMEOUT' if text.match?(/Lean timed out|process timed out/i)
        return 'LEAN_UNAVAILABLE' if text.match?(/Lean unavailable|cannot execute Lean/i)
        error_line = text.lines.find { |line| line.include?('error:') }
        return "LEAN_ERROR: #{error_line[error_line.index('error:')..].strip[0, 200]}" if error_line
        'LEAN_CHECK_FAILED'
      end

      def rejected(code, message)
        { status: 'REJECTED', complete: false, independent_checker: true,
          promotion_eligible: false, targets: [], methods: [],
          errors: [{ code: code, message: message }] }
      end

      def lean_string(value)
        JSON.generate(value.to_s)
      end
    end
  end
end
