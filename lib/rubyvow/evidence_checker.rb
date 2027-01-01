# frozen_string_literal: true

require "digest"
require "json"
require "rbconfig"
require "prism"
require_relative "core"
require_relative "ir/expression"
require_relative "verification/lean"

module RubyVow
  module EvidenceChecker
    module_function

    def verify_isolated(path, report, timeout_seconds: nil, require_full_k: false, lean_timeout_seconds: nil)
      lean_timeout = if lean_timeout_seconds.nil?
                       configured_lean_timeout
                     else
                       candidate_timeout = Integer(lean_timeout_seconds)
                       candidate_timeout.between?(90, 600) ? candidate_timeout : :invalid
                     end
      return isolated_failure("invalid Lean timeout configuration", timeout_source: "invalid") if lean_timeout == :invalid
      explicit_outer_timeout = !timeout_seconds.nil?
      outer_timeout = if explicit_outer_timeout
                        Integer(timeout_seconds)
                      elsif lean_timeout
                        lean_timeout + 30
                      else
                        30
                      end
      unless outer_timeout.between?(1, 630)
        return isolated_failure("isolated checker timeout is outside the allowed range", timeout_source: "invalid")
      end
      timeout_source = explicit_outer_timeout ? "explicit_outer" : (lean_timeout ? "explicit_lean_plus_grace" : "default")
      budget = { timeout_budget_seconds: outer_timeout,
        lean_timeout_seconds: lean_timeout || 90, timeout_source: timeout_source }
      lib_root = File.expand_path("..", __dir__)
      script = <<~RUBY
        require "json"
        require "rubyvow/evidence_checker"
        input = JSON.parse(STDIN.read)
        STDOUT.write(JSON.generate(RubyVow::EvidenceChecker.verify(ARGV.fetch(0), input.fetch("report"),
          require_full_k: input.fetch("require_full_k", false) == true)))
      RUBY
      child_env = { "RUBYOPT" => nil, "RUBYLIB" => nil }
      child_env["RUBYVOW_LEAN_TIMEOUT_SECONDS"] = lean_timeout.to_s if lean_timeout
      result = RubyVow::Verification::ProcessRunner.run(
        [RbConfig.ruby, "-I", lib_root, "-e", script, File.expand_path(path)],
        input: JSON.generate({ "report" => stringify(report), "require_full_k" => require_full_k == true }), timeout_seconds: outer_timeout,
        env: child_env
      )
      return isolated_failure("independent checker timed out", **budget) if result[:timeout]
      return isolated_failure("independent checker exited unsuccessfully", **budget) unless result[:status]&.success?
      parsed = JSON.parse(result[:out])
      { valid: parsed["valid"] == true, expected_targets: parsed["expected_targets"],
        expected_obligations: parsed["expected_obligations"], errors: Array(parsed["errors"]), **budget }
    rescue JSON::ParserError
      isolated_failure("independent checker returned invalid JSON", **(budget || {}))
    rescue StandardError => error
      isolated_failure("independent checker failed: #{error.class}", **(budget || {}))
    end

    def stringify(value)
      case value
      when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
      when Array then value.map { |item| stringify(item) }
      else value
      end
    end

    def configured_lean_timeout
      raw = ENV["RUBYVOW_LEAN_TIMEOUT_SECONDS"]
      return nil if raw.nil? || raw.empty?
      seconds = Integer(raw, 10)
      seconds.between?(90, 600) ? seconds : :invalid
    rescue ArgumentError, TypeError
      :invalid
    end

    def isolated_failure(message, timeout_budget_seconds: nil, lean_timeout_seconds: nil, timeout_source: nil)
      result = { valid: false, expected_targets: [], expected_obligations: [], errors: ["ISOLATED_CHECKER_FAILURE:#{message}"] }
      result[:timeout_budget_seconds] = timeout_budget_seconds if timeout_budget_seconds
      result[:lean_timeout_seconds] = lean_timeout_seconds if lean_timeout_seconds
      result[:timeout_source] = timeout_source if timeout_source
      result
    end

    # This intentionally uses Prism's tree directly. It does not consume the
    # producer's lowered methods, expected_keys, or path/obligation selection.
    def expected_from_source(path)
      source = File.binread(path).force_encoding(Encoding::UTF_8)
      raise "SOURCE_ENCODING" unless source.valid_encoding?
      result = Prism.parse(source)
      # RubyVow's `verified def` and typed return annotation are intentionally
      # parser extensions. Prism's recovered tree is used for target discovery;
      # the producer still reports parse diagnostics separately.
      found = []
      contracts = []
      bodies = {}
      visit = lambda do |node, namespace|
        return unless node.respond_to?(:type)
        if node.type == :class_node
          name = slice(source, node.constant_path.location)
          child_ns = namespace.empty? ? name : "#{namespace}::#{name}"
          visit.call(node.body, child_ns)
          return
        elsif node.type == :module_node
          name = slice(source, node.constant_path.location)
          child_ns = namespace.empty? ? name : "#{namespace}::#{name}"
          visit.call(node.body, child_ns)
          return
        end
        if node.type == :call_node && node.name == :verified || node.type == :call_node && node.name == :total
          def_node = node.arguments&.arguments&.find { |a| a.type == :def_node }
          if def_node
            receiver = def_node.receiver ? slice(source, def_node.receiver.location) : nil
            sep = receiver ? "." : "#"
            target = [namespace.empty? ? nil : namespace, sep, def_node.name].compact.join
            wrapper = def_node.body.respond_to?(:body) ? Array(def_node.body.body).find { |child| child.type == :lambda_node } : nil
            lambda_body = wrapper&.body
            statements = lambda_body.respond_to?(:body) ? lambda_body.body : []
            method_body_node = Array(statements).reverse.find do |stmt|
              !(stmt.type == :call_node && %i[pure requires ensures].include?(stmt.name))
            end
            bodies[target] = method_body_node ? slice(source, method_body_node.location) : nil
            claims = []
            preconditions = []
            walk = lambda do |child|
              return unless child.respond_to?(:type)
              if child.type == :call_node && %i[requires ensures].include?(child.name)
                clause = slice(source, child.arguments.location)
                if child.name == :ensures
                  claims << clause
                else
                  preconditions << clause
                end
              else
                child.compact_child_nodes.each { |c| walk.call(c) } if child.respond_to?(:compact_child_nodes)
              end
            end
            walk.call(def_node.body)
            claims.each_with_index do |claim, i|
              found << { "target" => target, "id" => "#{target}:ensures:#{i + 1}", "claim" => claim,
                         "scope" => "ir", "requested_scope" => "ir", "dependency_ids" => [] }
            end
            preconditions.each_with_index { |claim, i| contracts << { "target" => target, "kind" => "requires", "ordinal" => i + 1, "claim" => claim } }
            claims.each_with_index { |claim, i| contracts << { "target" => target, "kind" => "ensures", "ordinal" => i + 1, "claim" => claim } }
            return
          end
        end
        node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
      end
      result.value.compact_child_nodes.each { |node| visit.call(node, "") }
      { source: source, digest: Digest::SHA256.hexdigest(source), obligations: found, contracts: contracts, bodies: bodies,
        coverage_inventory: expected_coverage_inventory(source) }
    end

    # Re-derive the release coverage ledger with a separate Prism walk. The
    # producer's row array, paths, and key list are never used as input here.
    def expected_coverage_inventory(source)
      parsed = Prism.parse(source)
      raise 'SOURCE_COVERAGE_PARSE_FAILED' unless parsed.value
      lines = source.to_s.lines
      marker_line = 0
      marker_line += 1 if lines[marker_line]&.start_with?('#!')
      marker_line += 1 while marker_line < lines.length && lines[marker_line].match?(/\A[ \t]*#.*(?:coding|encoding|frozen_string_literal|warn_indent|shareable_constant_value)[ \t]*:/i)
      dialect_match = lines[marker_line]&.match(/\A[ \t]*# rubyvow:[ \t]*([^ \t\r\n]+)[ \t]*(?:\r?\n)?\z/)
      dialect = dialect_match && dialect_match[1]
      rows = []
      add = lambda do |target, kind, node, content, path, exit_kind, callee, node_tag = nil|
        offset = node.location.start_offset
        prefix = source.byteslice(0, offset).to_s
        identity = {
          'target' => target, 'kind' => kind, 'dialect' => dialect,
          'position' => { 'offset' => offset, 'line' => prefix.count("\n") + 1,
            'column' => prefix.bytesize - (prefix.rindex("\n") || -1) - 1 },
          'content' => content.to_s, 'path' => path,
          'exit_kind' => exit_kind, 'callee' => callee, 'node_tag' => node_tag
        }
        identity['key'] = "#{target}:#{kind}:#{offset}:#{Digest::SHA256.hexdigest(JSON.generate(identity.sort.to_h))}"
        rows << identity
      end
      skip_callees = %i[+ - * / % ** == != < <= > >= <=> === =~ !~ [] []= ! ~ +@ -@ && || & | ^ << >> **]
      walk_target = lambda do |node, namespace|
        next unless node.respond_to?(:type)
        if node.is_a?(Prism::ClassNode)
          class_name = slice(source, node.constant_path.location)
          walk_target.call(node.body, namespace.empty? ? class_name : "#{namespace}::#{class_name}")
          next
        elsif node.is_a?(Prism::ModuleNode)
          module_name = slice(source, node.constant_path.location)
          walk_target.call(node.body, namespace.empty? ? module_name : "#{namespace}::#{module_name}")
          next
        end
        unless node.is_a?(Prism::CallNode) && %i[verified total].include?(node.name)
          node.compact_child_nodes.each { |child| walk_target.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
          next
        end
        definition = node.arguments&.arguments&.find { |child| child.is_a?(Prism::DefNode) }
        next unless definition
        owner = namespace.empty? ? nil : namespace
        target = [owner, definition.receiver ? '.' : '#', definition.name].compact.join
        wrapper = Array(definition.body&.body).find { |child| child.is_a?(Prism::LambdaNode) }
        statements = Array(wrapper&.body&.body).compact
        contract_names = %i[pure requires ensures fails ensures_on no_raise decreases ensures_commit ensures_rollback]
        clauses = statements.select do |item|
          item.is_a?(Prism::CallNode) && item.receiver.nil? && contract_names.include?(item.name)
        end
        clauses.each do |clause|
          add.call(target, 'clause', clause, clause.location.slice.strip, [], nil, clause.name.to_s)
        end
        executable = statements.reject { |item| clauses.include?(item) }
        signature = definition.location.slice.lines.first.to_s.strip
        add.call(target, 'method', definition, signature, [], nil, target)
        add_callees = nil
        add_callees = lambda do |value, path|
          next unless value.respond_to?(:type)
          if value.is_a?(Prism::CallNode) && value.name != :raise && !skip_callees.include?(value.name)
            receiver = value.receiver && slice(source, value.receiver.location)
            callee = [receiver, value.name].compact.join(receiver ? '.' : '')
            add.call(target, 'callee', value, value.location.slice.strip, path, nil, callee)
          end
          value.compact_child_nodes.each { |child| add_callees.call(child, path) } if value.respond_to?(:compact_child_nodes)
        end
        walk_ast = nil
        walk_ast = lambda do |value, path|
          next unless value.respond_to?(:type)
          add.call(target, 'node', value, value.location.slice.strip, path, nil, nil, value.type.to_s)
          if value.is_a?(Prism::IfNode)
            condition = slice(source, value.predicate.location)
            walk_ast.call(value.predicate, path)
            then_path = path + [{ 'condition' => condition, 'branch' => 'true' }]
            else_path = path + [{ 'condition' => condition, 'branch' => 'false' }]
            Array(value.statements&.body).compact.each { |child| walk_ast.call(child, then_path) }
            walk_ast.call(value.subsequent, else_path) if value.subsequent
          elsif value.is_a?(Prism::ElseNode)
            Array(value.statements&.body).compact.each { |child| walk_ast.call(child, path) }
          else
            value.compact_child_nodes.each { |child| walk_ast.call(child, path) } if value.respond_to?(:compact_child_nodes)
          end
        end
        executable.each { |statement| walk_ast.call(statement, []) }
        walk_sequence = nil
        walk_sequence = lambda do |sequence, path, fallback|
          sequence = Array(sequence).compact
          if sequence.empty?
            add.call(target, 'exit', fallback, 'implicit normal exit', path, 'normal', nil) if fallback
            next
          end
          head = sequence.first
          tail = sequence.drop(1)
          if head.is_a?(Prism::ReturnNode)
            add.call(target, 'exit', head, head.location.slice.strip, path, 'return', nil)
            add_callees.call(head, path)
          elsif head.is_a?(Prism::CallNode) && head.receiver.nil? && head.name == :raise
            raised_expression = head.arguments&.arguments&.first&.location&.slice&.strip
            add.call(target, 'exit', head, head.location.slice.strip, path, 'raise', raised_expression)
          elsif head.is_a?(Prism::IfNode)
            condition = slice(source, head.predicate.location)
            add_callees.call(head.predicate, path)
            yes_path = path + [{ 'condition' => condition, 'branch' => 'true' }]
            no_path = path + [{ 'condition' => condition, 'branch' => 'false' }]
            walk_sequence.call(Array(head.statements&.body) + tail, yes_path, head)
            if head.subsequent.is_a?(Prism::ElseNode)
              walk_sequence.call(Array(head.subsequent.statements&.body) + tail, no_path, head)
            elsif head.subsequent.is_a?(Prism::IfNode)
              walk_sequence.call([head.subsequent] + tail, no_path, head)
            else
              walk_sequence.call(tail, no_path, head)
            end
          else
            add_callees.call(head, path)
            if tail.empty?
              add.call(target, 'exit', head, head.location.slice.strip, path, 'normal', nil)
            else
              walk_sequence.call(tail, path, fallback)
            end
          end
        end
        walk_sequence.call(executable, [], executable.last)
      end
      parsed.value.compact_child_nodes.each { |node| walk_target.call(node, '') }
      keys = rows.map { |row| row.fetch('key') }
      raise 'SOURCE_COVERAGE_DUPLICATE' unless keys.uniq.length == keys.length
      rows.sort_by! { |row| row.fetch('key') }
      canonical_rows = rows.map { |row| row.sort.to_h }
      { 'rows' => rows, 'digest' => Digest::SHA256.hexdigest(JSON.generate(canonical_rows)) }
    end

    def verify_source_coverage_inventory(source, actual_rows, actual_digest)
      expected = expected_coverage_inventory(source)
      errors = []
      rows = actual_rows.is_a?(Array) ? actual_rows : []
      keys = rows.filter_map { |row| row.is_a?(Hash) ? row['key'] : nil }
      expected_keys = expected.fetch('rows').map { |row| row.fetch('key') }
      errors << 'SOURCE_COVERAGE_INVENTORY_MISSING' unless actual_rows.is_a?(Array) && !actual_rows.empty?
      errors << 'SOURCE_COVERAGE_DUPLICATE' unless keys.is_a?(Array) && keys.uniq.length == keys.length
      errors << 'SOURCE_COVERAGE_KEY_INVALID' unless rows.all? do |row|
        row.is_a?(Hash) && row['key'].is_a?(String) && !row['key'].empty? && row['target'].is_a?(String) &&
          row['kind'].is_a?(String) && row['dialect'].is_a?(String) && row['position'].is_a?(Hash) &&
          row['position'].keys.sort == %w[column line offset] && row['content'].is_a?(String) &&
          row['path'].is_a?(Array) && row['path'].all? { |step| step.is_a?(Hash) && step.keys.sort == %w[branch condition] && %w[true false].include?(step['branch']) && step['condition'].is_a?(String) } &&
          (row['node_tag'].nil? || row['node_tag'].is_a?(String)) &&
          (row['exit_kind'].nil? || %w[normal return raise break next redo retry throw exit exit! abort].include?(row['exit_kind'])) &&
          (row['callee'].nil? || row['callee'].is_a?(String))
      end
      missing = expected_keys - keys
      extra = keys - expected_keys
      errors << 'SOURCE_COVERAGE_MISSING_KEYS' unless missing.empty?
      errors << 'SOURCE_COVERAGE_EXTRA_KEYS' unless extra.empty?
      errors << 'SOURCE_COVERAGE_INVENTORY_MISMATCH' unless rows == expected.fetch('rows')
      errors << 'SOURCE_COVERAGE_DIGEST_MISMATCH' unless actual_digest == expected.fetch('digest')
      verified_targets = expected.fetch('rows').select { |row| row['kind'] == 'method' }.map { |row| row['target'] }.uniq
      expected_exits = expected_exit_inventory(source, targets: verified_targets)
      node_tags = { 'return' => 'return_node', 'break' => 'break_node', 'next' => 'next_node',
        'redo' => 'redo_node', 'retry' => 'retry_node', 'raise' => 'call_node',
        'throw' => 'call_node', 'exit' => 'call_node', 'exit!' => 'call_node', 'abort' => 'call_node' }
      missing_exits = expected_exits.reject do |exit_item|
        rows.any? do |row|
          row['kind'] == 'node' && row['target'] == exit_item['target'] &&
            row.dig('position', 'offset') == exit_item['offset'] && row['node_tag'] == node_tags[exit_item['kind']]
        end
      end
      errors << 'SOURCE_EXIT_INVENTORY_MISSING' unless actual_rows.is_a?(Array) && !actual_rows.empty?
      errors << 'SOURCE_EXIT_INVENTORY_MISMATCH' unless missing_exits.empty?
      { valid: errors.empty?, errors: errors, missing_keys: missing, extra_keys: extra,
        missing_exit_keys: missing_exits.map { |item| item.fetch('key') }, expected: expected }
    rescue StandardError => error
      { valid: false, errors: ["SOURCE_COVERAGE_REPLAY_FAILED:#{error.class}"], missing_keys: [], extra_keys: [] }
    end

    # A small independent exit inventory for fault injection. It operates on
    # Prism nodes before producer lowering, so deleting an early return or
    # raise from a producer view cannot silently shrink the obligation set.
    # This inventory is intentionally not used to claim method correctness:
    # unsupported control-flow shapes remain outside the current proof gate.
    def expected_exit_inventory(source, targets: nil)
      source = source.dup.force_encoding(Encoding::UTF_8)
      raise "SOURCE_ENCODING" unless source.valid_encoding?
      parsed = Prism.parse(source)
      exits = []
      walk = lambda do |node, target|
        return unless node.respond_to?(:type)
        node_exit_kind = {
          return_node: "return", break_node: "break", next_node: "next",
          redo_node: "redo", retry_node: "retry"
        }[node.type]
        if node_exit_kind
          exits << { "key" => "#{target}:#{node_exit_kind}@#{node.location.start_offset}", "kind" => node_exit_kind,
            "target" => target, "offset" => node.location.start_offset }
        elsif node.type == :call_node && %i[raise fail throw exit exit! abort].include?(node.name)
          kind = %i[raise fail].include?(node.name) ? "raise" : node.name.to_s
          exits << { "key" => "#{target}:#{kind}@#{node.location.start_offset}", "kind" => kind,
            "target" => target, "offset" => node.location.start_offset }
        end
        node.compact_child_nodes.each { |child| walk.call(child, target) } if node.respond_to?(:compact_child_nodes)
      end
      visit = lambda do |node, namespace|
        return unless node.respond_to?(:type)
        if node.type == :class_node
          name = slice(source, node.constant_path.location)
          visit.call(node.body, namespace.empty? ? name : "#{namespace}::#{name}")
        elsif node.type == :module_node
          name = slice(source, node.constant_path.location)
          visit.call(node.body, namespace.empty? ? name : "#{namespace}::#{name}")
        elsif %i[def_node].include?(node.type)
          target = [namespace, node.receiver ? "." : "#", node.name].join
          walk.call(node.body, target) if targets.nil? || targets.include?(target)
        else
          node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
        end
      end
      parsed.value.compact_child_nodes.each { |node| visit.call(node, "") }
      exits.sort_by { |item| item.fetch("key") }
    end

    def verify_exit_inventory(source, producer_keys)
      expected = expected_exit_inventory(source).map { |item| item.fetch("key") }.sort
      actual = Array(producer_keys).map(&:to_s).sort
      missing = expected - actual
      extra = actual - expected
      { "valid" => missing.empty? && extra.empty?, "expected_keys" => expected,
        "checked_keys" => actual, "missing_keys" => missing, "extra_keys" => extra,
        "reason_codes" => missing.empty? && extra.empty? ? [] : ["EXIT_INVENTORY_MISMATCH"] }
    end

    def verify(path, report, require_full_k: false)
      lean_timeout = configured_lean_timeout
      raise ArgumentError, "invalid Lean timeout configuration" if lean_timeout == :invalid
      expected = expected_from_source(path)
      errors = []
      full_k = report['full_k_proof']
      if require_full_k && !full_k.is_a?(Hash)
        errors << 'FULL_K_PROOF_REQUIRED'
      elsif report.key?('full_k_proof') && !full_k.is_a?(Hash)
        errors << 'FULL_K_PROOF_INVALID'
      end
      if full_k.is_a?(Hash)
        coverage_check = verify_source_coverage_inventory(expected.fetch(:source),
          full_k['source_coverage_inventory'], full_k['source_coverage_digest'])
        errors.concat(coverage_check.fetch(:errors))
      end
      expected_ids = expected[:obligations].map { |o| o["id"] }
      expected_targets = expected.fetch(:coverage_inventory).fetch('rows').select { |row| row['kind'] == 'method' }.map { |row| row['target'] }.uniq
      targets = Array(report["target"]).map(&:to_s)
      errors << "TARGET_SET_MISMATCH" unless targets.sort == expected_targets.sort
      errors << "SOURCE_DIGEST_MISMATCH" unless report["policy_digest"] == expected[:digest]
      errors << "CHECKER_DIGEST_MISMATCH" if report.key?("checker_digest") && report["checker_digest"] != RubyVow::Core.checker_digest
      errors << "ENVIRONMENT_DIGEST_MISMATCH" if report.key?("environment_digest") && report["environment_digest"] != RubyVow::Core.environment_digest
      if report.key?("input_manifest")
        manifest = report["input_manifest"]
        expected_path = File.expand_path(path)
        good = manifest.is_a?(Array) && manifest.length == 1 && manifest.first.is_a?(Hash) &&
          File.expand_path(manifest.first["path"].to_s) == expected_path && manifest.first["digest"] == expected[:digest]
        errors << "INPUT_MANIFEST_MISMATCH" unless good
      end
      obligations = report["obligations"]
      unless obligations.is_a?(Array)
        errors << "OBLIGATIONS_MISSING"
        obligations = []
      end
      actual_ids = obligations.map { |o| o["id"].to_s }
      errors << "OBLIGATION_DUPLICATE" unless actual_ids.uniq.length == actual_ids.length
      errors << "OBLIGATION_COVERAGE_MISMATCH" unless actual_ids.sort == expected_ids.sort
      expected_by_id = expected[:obligations].to_h { |o| [o["id"], o] }
      strict_schema3 = report["schema"] == 3
      smt_replay = if report["verification_backend"] == "smt" && obligations.any? do |item|
                       item.is_a?(Hash) && item["status"] == "SMT_VALID" && item["backend"] == "smt" && item["assurance"] == "solver_validated"
                     end
                     verify_smt_backend_replay(path, report)
                   end
      obligations.each do |o|
        required_metadata = %w[scope requested_scope basis axioms dependency_ids]
        errors << "OBLIGATION_METADATA_MISSING" if strict_schema3 && !required_metadata.all? { |key| o.key?(key) }
        errors << "OBLIGATION_METADATA_INVALID" if strict_schema3 && !(o["scope"].is_a?(String) && o["requested_scope"].is_a?(String) &&
          (o["basis"].nil? || o["basis"].is_a?(String)) &&
          o["axioms"].is_a?(Array) && o["axioms"].all? { |name| name.is_a?(String) && !name.empty? } && o["axioms"].uniq.length == o["axioms"].length &&
          o["dependency_ids"].is_a?(Array) && o["dependency_ids"].all? { |id| id.is_a?(String) && !id.empty? } && o["dependency_ids"].uniq.length == o["dependency_ids"].length)
        want = expected_by_id[o["id"].to_s]
        errors << "UNEXPECTED_OBLIGATION" unless want
        next unless want
        declared_claim = o["claim"].to_s.split(" -> ", 2).last.to_s
        errors << "CLAIM_MISMATCH:#{want['id']}" unless declared_claim == want["claim"]
        errors << "OBLIGATION_SOURCE_MISMATCH:#{want['id']}" unless o["source_digest"] == expected[:digest]
        errors << "OBLIGATION_SCOPE_MISMATCH:#{want['id']}" if strict_schema3 && !(o["scope"] == want["scope"] && o["requested_scope"] == want["requested_scope"])
        errors << "OBLIGATION_DEPENDENCY_MISMATCH:#{want['id']}" if strict_schema3 && o["dependency_ids"] != want["dependency_ids"]
        expected_basis = %w[PROVED SMT_VALID].include?(o["status"]) ? "relative_to_tcb" : nil
        errors << "OBLIGATION_BASIS_MISMATCH:#{want['id']}" if strict_schema3 && o["basis"] != expected_basis
        evidence = o["evidence"]
        lean_source = evidence.is_a?(Hash) ? evidence["lean_source"] : nil
        if o["status"] == "SMT_VALID" && o["backend"] == "smt" && o["assurance"] == "solver_validated" && !lean_source
          errors << "SMT_BACKEND_IDENTITY_INVALID:#{want['id']}" unless report["verification_backend"] == "smt"
          errors << "SMT_ARTIFACT_METADATA_INVALID:#{want['id']}" unless o["artifact_digest"].nil? && o["axioms"] == []
          errors << "SMT_SOURCE_REPLAY_FAILED:#{want['id']}" unless smt_replay
          errors << "SMT_EVIDENCE_INVALID:#{want['id']}" unless evidence.is_a?(Hash) && evidence["z3"].to_s.match?(/\A\s*unsat\b/i)
        elsif %w[PROVED SMT_VALID].include?(o["status"]) || lean_source
          unless evidence.is_a?(Hash) && evidence["lean_source"].is_a?(String) && o["artifact_digest"] == Digest::SHA256.hexdigest(evidence["lean_source"])
            errors << "PROOF_ARTIFACT_MISSING_OR_TAMPERED:#{want['id']}"
            next
          end
          ordinal = want["id"].split(":ensures:", 2).last.to_i
          body = expected[:bodies][want["target"]]
          begin
            formula = IR::Expression.new(want["claim"].gsub(/\bresult\b/, "(#{body})")).lean
            theorem_line = evidence["lean_source"].lines.find { |line| line.include?("theorem rubyvow_post_#{ordinal} ") }
            unless theorem_line && theorem_line.include?(": #{formula} := by")
              errors << "PROOF_CLAIM_MISMATCH:#{want['id']}"
              next
            end
            proof_check = Verification::Lean.new.check(evidence["lean_source"], timeout_seconds: lean_timeout || 90)
            errors << "PROOF_KERNEL_REPLAY_FAILED:#{want['id']}" unless proof_check[:valid]
            errors << "OBLIGATION_AXIOMS_MISMATCH:#{want['id']}" if strict_schema3 && o["axioms"] != proof_check[:used_axioms]
          rescue StandardError
            errors << "PROOF_MODEL_UNSUPPORTED:#{want['id']}"
          end
        elsif strict_schema3 && o["axioms"] != []
          errors << "OBLIGATION_AXIOMS_MISMATCH:#{want['id']}"
        end
      end
      expected_keys = report["expected_keys"]
      errors << "EXPECTED_KEYS_MISMATCH" unless expected_keys.is_a?(Array) && expected_keys.map(&:to_s).sort == expected_ids.sort
      checked_keys = report["checked_keys"]
      statuses = obligations.to_h { |o| [o["id"].to_s, o["status"].to_s] }
      derived_checked = statuses.select { |_id, state| state != "UNKNOWN" }.keys.sort
      errors << "CHECKED_KEYS_MISMATCH" unless checked_keys.is_a?(Array) && checked_keys.map(&:to_s).sort == derived_checked
      { valid: errors.empty?, expected_targets: expected_targets, expected_obligations: expected[:obligations], errors: errors }
    rescue StandardError => e
      { valid: false, expected_targets: [], expected_obligations: [], contracts: [], errors: ["INDEPENDENT_CHECKER_ERROR:#{e.message}"] }
    end

    # SMT_VALID is not a proof. For the explicit SMT route, independently rerun
    # the source-derived finite obligation check in this isolated consumer and
    # compare every reported obligation identity, claim, state, and digest.
    # This keeps the report honest without invoking Lean or trusting producer
    # solver output as evidence of its own validity.
    def verify_smt_backend_replay(path, report)
      return false unless report["verification_backend"] == "smt"
      replay = Core.check(path, backend: :smt)
      return false unless replay[:verification_backend] == "smt"
      actual = Array(report["obligations"]).to_h { |item| [item["id"].to_s, item] }
      repeated = Array(replay[:obligations]).to_h { |item| [item[:id].to_s, item] }
      return false unless actual.keys.sort == repeated.keys.sort
      actual.all? do |id, item|
        check = repeated.fetch(id)
        item["claim"] == check[:claim] && item["status"] == check[:status] &&
          item["source_digest"] == check[:source_digest] && item["spec_digest"] == check[:spec_digest] &&
          item["backend"] == check[:backend] &&
          item.dig("evidence", "lean_source").nil? &&
          item.dig("evidence", "z3").to_s == check.dig(:evidence, :z3).to_s
      end
    rescue StandardError
      false
    end

    def slice(source, location)
      source.byteslice(location.start_offset...location.end_offset).to_s.strip
    end
  end
end
