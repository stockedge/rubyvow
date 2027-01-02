# frozen_string_literal: true

require "digest"
require "json"
require "rbconfig"
require "prism"
require_relative "core"
require_relative "verification/generic_service_replay"
require_relative "verification/full_k_proof"
require_relative "verification/prism_bridge"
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
        expected_obligations: parsed["expected_obligations"], decision: parsed["decision"],
        checked_keys: parsed["checked_keys"], errors: Array(parsed["errors"]), **budget }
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
    def expected_from_source(path, source_override: nil)
      source = (source_override || File.binread(path)).dup.force_encoding(Encoding::UTF_8)
      raise "SOURCE_ENCODING" unless source.valid_encoding?
      if File.extname(path) == '.rbvs'
        parsed = RubyVow::Frontend::Source.new(path, source).parse
        raise "SIDECAR_PARSE_ERROR" unless parsed.errors.empty? && parsed.implementation_source
        generated = independent_inline_source_from_sidecar(parsed.methods)
        return expected_from_source("#{path}.replay.rbv", source_override: generated)
      end
      if source.match?(/^\s*(?:verified|total)\s+def\s+(?:self\.)?[A-Za-z_]\w*\s*\[/)
        view = generic_prism_view(source)
        raise "GENERIC_PRISM_INVENTORY_UNSUPPORTED" unless view
        return expected_from_generic_prism(source, view)
      end
      ordinary_view = generic_prism_view(source, require_generic: false)
      return expected_from_generic_prism(source, ordinary_view) if ordinary_view
      result = Prism.parse(source)
      # RubyVow's `verified def` and typed return annotation are intentionally
      # parser extensions. Prism's recovered tree is used for target discovery;
      # the producer still reports parse diagnostics separately.
      found = []
      contracts = []
      bodies = {}
      proof_models = {}
      specfuns = independent_specfun_functions(source)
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
            parameters = Array(def_node.parameters&.keywords).map do |parameter|
              { "name" => parameter.name.to_s,
                "type" => parameter.value ? slice(source, parameter.value.location) : nil,
                "node" => Prism.parse(parameter.name.to_s).value.statements.body.first }
            end
            requires_nodes = Array(statements).select { |stmt| stmt.type == :call_node && stmt.name == :requires }
              .map { |stmt| independent_specfun_node(slice(source, Array(stmt.arguments&.arguments).first&.location), specfuns) }
            ensures_nodes = Array(statements).select { |stmt| stmt.type == :call_node && stmt.name == :ensures }
              .map { |stmt| independent_specfun_node(slice(source, Array(stmt.arguments&.arguments).first&.location), specfuns) }
            exception_nodes = Array(statements).select { |stmt| stmt.type == :call_node && stmt.name == :ensures_on }
              .filter_map do |stmt|
                args = Array(stmt.arguments&.arguments)
                [slice(source, args[0].location), args[1]] if args.length == 2
              end
            fails_clauses = Array(statements).select { |stmt| stmt.type == :call_node && stmt.name == :fails }
              .map { |stmt| slice(source, stmt.arguments.location) }
            no_raise_nodes = Array(statements).select { |stmt| stmt.type == :call_node && stmt.name == :no_raise }
            signature = slice(source, def_node.location).lines.first.to_s
            return_type = signature[/->\s*(Integer|Bool)\b/, 1]
            proof_models[target] = { "parameters" => parameters, "requires" => requires_nodes,
              "ensures" => ensures_nodes, "exception_ensures" => exception_nodes,
              "fails" => fails_clauses,
              "body" => method_body_node, "return_type" => return_type }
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
            generic_signature = signature.match?(/\bdef\s+(?:self\.)?[A-Za-z_]\w*\s*\[/)
            return if generic_signature
            claims.each_with_index do |claim, i|
              expanded_claim = independent_expand_specfun_text(claim, specfuns)
              found << { "target" => target, "id" => "#{target}:ensures:#{i + 1}", "claim" => expanded_claim,
                         "scope" => "ir", "requested_scope" => "ir", "dependency_ids" => [] }
            end
            preconditions.each_with_index { |claim, i| contracts << { "target" => target, "kind" => "requires", "ordinal" => i + 1, "claim" => claim } }
            claims.each_with_index { |claim, i| contracts << { "target" => target, "kind" => "ensures", "ordinal" => i + 1, "claim" => claim } }
            exception_ordinals = Hash.new(0)
            exception_nodes.each do |exception_node, expression|
              exception = exception_node
              claim = slice(source, expression.location)
              exception_ordinals[exception] += 1
              ordinal = exception_ordinals[exception]
              found << { "target" => target, "id" => "#{target}:ensures_on:#{exception}:#{ordinal}",
                "claim" => "on #{exception}: #{claim}", "scope" => "ir", "requested_scope" => "ir", "dependency_ids" => [] }
              contracts << { "target" => target, "kind" => "ensures_on", "exception" => exception,
                "ordinal" => ordinal, "claim" => claim }
            end
            no_raise_nodes.each do
              no_raise = no_raise_source_analysis(statements, parameters)
              scope = no_raise.fetch("scope")
              no_raise_body = bodies[target].to_s
              proof_models[target]["no_raise"] = no_raise.merge("body" => bodies[target],
                "spec_digest" => Digest::SHA256.hexdigest("no_raise\n#{no_raise_body}"))
              found << { "target" => target, "id" => "#{target}:no_raise",
                "claim" => "no exception escapes the method", "scope" => scope,
                "requested_scope" => scope, "dependency_ids" => [] }
              contracts << { "target" => target, "kind" => "no_raise", "ordinal" => 1, "claim" => "" }
            end
            return
          end
        end
        node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
      end
      result.value.compact_child_nodes.each { |node| visit.call(node, "") }
      call_obligations = expected_call_precondition_inventory(source)
      { source: source, digest: Digest::SHA256.hexdigest(source), obligations: found + call_obligations,
        call_preconditions: call_obligations, contracts: contracts, bodies: bodies,
        proof_models: proof_models, coverage_inventory: expected_coverage_inventory(source) }
    end

    def independent_inline_source_from_sidecar(methods)
      lines = ["# rubyvow: 2.0"]
      Array(methods).each do |method|
        class_name = method[:class_name].to_s
        raise "SIDECAR_TARGET_UNSUPPORTED" if class_name.empty?
        params = Array(method[:params]).map do |parameter|
          "#{parameter[:name]}: #{parameter[:type]}"
        end.join(', ')
        receiver = method[:singleton] ? 'self.' : ''
        lines << "class #{class_name}"
        lines << "  #{method[:mode]} def #{receiver}#{method[:name]}(#{params}) -> #{method[:return_type]}"
        Array(method[:clauses]).each do |clause|
          kind = clause[:kind].to_s
          text = clause[:text].to_s
          text = "#{clause[:exception]} #{text}" if kind == 'ensures_on'
          lines << "    #{kind}#{text.empty? ? '' : " #{text}"}"
        end
        lines << method[:body].to_s.lines.map { |line| "    #{line.chomp}" }
        lines << '  end'
        lines << 'end'
      end
      lines.flatten.join("\n") + "\n"
    end

    def generic_prism_view(source, require_generic: true)
      lines = source.lines
      metadata = {}
      proof_metadata = {}
      lines.each_with_index do |line, index|
        if line.strip.start_with?("specfun ")
          specfun = line.strip.match(/\Aspecfun\s+[a-z_]\w*[!?]?\s*\(.*\)\s*->\s*(?:Integer|Bool)\s*\z/)
          body = lines[index + 1]
          ending = lines[index + 2]
          return nil unless specfun && body && !body.strip.empty? && ending&.strip == "end"
          lines[index, 3] = [line, body, ending].map { |item| item.gsub(/[^\r\n]/, " ") }
          next
        end
        if (proof = line.match(/\A[ \t]*proof[ \t]+lean[ \t]+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+)[ \t]*(?:\r?\n)?\z/))
          proof_metadata[index + 1] = proof[1]
          lines[index] = line.gsub(/[^\r\n]/, " ")
          next
        end
        match = line.match(/\A([ \t]*)(?:verified|total)\s+def\s+(self\.)?([A-Za-z_]\w*[!?=]?)(\[[^\]]*\])?\s*(?:\((.*?)\))?\s*(?:->\s*([^ \t\r\n]+))?([ \t]*)(\r?\n)?\z/)
        next unless match
        indentation, receiver, name, type_parameters, parameter_text, return_type = match.captures
        parameters = parameter_text.to_s.split(",").map { |parameter| parameter.strip.split(":", 2).first.to_s.strip }.reject(&:empty?)
        replacement = "#{indentation}def #{receiver}#{name}(#{parameters.join(', ')})"
        original = line.sub(/\r?\n\z/, "")
        return nil if replacement.bytesize > original.bytesize
        lines[index] = replacement.ljust(original.bytesize, " ") + (match[8] || "")
        target = "#{receiver ? '.' : '#'}#{name}"
        metadata[[index + 1, target]] = { "generic" => !type_parameters.nil?, "type_parameters" => type_parameters.to_s,
          "parameters" => parameter_text.to_s,
          "return_type" => return_type }
      end
      return nil if metadata.empty?
      return nil if require_generic && !metadata.values.any? { |row| row["generic"] }
      sanitized = lines.join
      parsed = Prism.parse(sanitized)
      return nil unless parsed.success?
      { source: sanitized, parsed: parsed, metadata: metadata, proof_metadata: proof_metadata }
    end

    def independent_specfun_functions(source)
      functions = {}
      lines = source.lines
      lines.each_with_index do |line, index|
        match = line.strip.match(/\Aspecfun\s+([a-z_]\w*[!?]?)\((.*?)\)\s*->\s*(Integer|Bool)\z/)
        next unless match
        name, parameter_text, result_type = match.captures
        raise "SPECFUN_DUPLICATE" if functions.key?(name)
        parameters = parameter_text.split(",").map do |item|
          parameter = item.strip.match(/\A([a-z_]\w*)\s*:\s*(Integer|Bool)\z/)
          raise "SPECFUN_PARAMETER_INVALID" unless parameter
          { "name" => parameter[1], "type" => parameter[2] }
        end
        body = lines[index + 1].to_s.strip
        raise "SPECFUN_BODY_INVALID" if body.empty? || lines[index + 2].to_s.strip != "end"
        functions[name] = { "parameters" => parameters, "return_type" => result_type, "body" => body }
      end
      functions
    end

    def independent_specfun_node(text, functions, stack = [])
      expanded = independent_expand_specfun_text(text, functions, stack)
      parsed = Prism.parse(expanded)
      return nil unless parsed.success? && parsed.value.statements.body.length == 1
      parsed.value.statements.body.first
    end

    def independent_expand_specfun_text(text, functions, stack = [])
      output = +""
      index = 0
      while index < text.length
        match = text[index..].match(/\A([a-z_]\w*[!?]?)\s*\(/)
        function = match && functions[match[1]]
        unless function
          output << text[index]
          index += 1
          next
        end
        name = match[1]
        raise "SPECFUN_RECURSION" if stack.include?(name)
        opening = index + match[0].rindex("(")
        closing = independent_matching_paren(text, opening)
        arguments = independent_split_arguments(text[(opening + 1)...closing])
        parameters = function.fetch("parameters")
        raise "SPECFUN_ARITY" unless arguments.length == parameters.length
        body = function.fetch("body").dup
        parameters.zip(arguments).each do |parameter, argument|
          body.gsub!(/\b#{Regexp.escape(parameter.fetch('name'))}\b/, "(#{argument})")
        end
        output << "(#{independent_expand_specfun_text(body, functions, stack + [name])})"
        index = closing + 1
      end
      output
    end

    def independent_matching_paren(text, opening)
      depth = 0
      (opening...text.length).each do |index|
        depth += 1 if text[index] == "("
        depth -= 1 if text[index] == ")"
        return index if depth.zero?
      end
      raise "SPECFUN_UNCLOSED_CALL"
    end

    def independent_split_arguments(text)
      return [] if text.strip.empty?
      depth = 0
      start = 0
      arguments = []
      text.each_char.with_index do |character, index|
        depth += 1 if character == "("
        depth -= 1 if character == ")"
        if character == "," && depth.zero?
          arguments << text[start...index].strip
          start = index + 1
        end
      end
      arguments << text[start..].strip
      arguments
    end

    # Generic type syntax is erased from signatures while keeping every line's
    # byte width. Prism then independently parses the sibling ordinary methods.
    def expected_from_generic_prism(source, view)
      found = []
      contracts = []
      bodies = {}
      proof_models = {}
      targets = []
      generic_parameters = {}
      specfuns = independent_specfun_functions(source)
      visit = nil
      visit = lambda do |node, namespace|
        return unless node.respond_to?(:type)
        if node.type == :class_node || node.type == :module_node
          name = slice(view.fetch(:source), node.constant_path.location)
          child_ns = namespace.empty? ? name : "#{namespace}::#{name}"
          visit.call(node.body, child_ns)
          return
        elsif node.type == :def_node
          receiver = node.receiver ? slice(view.fetch(:source), node.receiver.location) : nil
          target = [namespace.empty? ? nil : namespace, receiver ? "." : "#", node.name].compact.join
          header_line = source.byteslice(0, node.location.start_offset).to_s.count("\n") + 1
          meta = view.fetch(:metadata).find do |(line, signature_target), _value|
            line == header_line && target.end_with?(signature_target)
          end&.last
          if meta
            targets << target
            if meta["generic"]
              generic_parameters[target] = meta.fetch("type_parameters").delete_prefix("[").delete_suffix("]").split(",").map do |parameter|
                name, constraint = parameter.strip.split(":", 2)
                { "name" => name.to_s.strip, "constraint" => constraint&.strip }
              end
            end
            statements = Array(node.body&.body).compact
            requires = []
            ensures = []
            exception_ensures = []
            fails = []
            no_raise_clauses = []
            statements.each do |statement|
              next unless statement.type == :call_node && %i[requires ensures ensures_on fails no_raise].include?(statement.name)
              expression = Array(statement.arguments&.arguments).first
              if statement.name == :requires && expression
                claim = slice(source, expression.location)
                requires << independent_specfun_node(claim, specfuns)
                contracts << { "target" => target, "kind" => "requires", "ordinal" => requires.length, "claim" => claim }
              elsif statement.name == :ensures && expression
                claim = slice(source, expression.location)
                expanded_claim = independent_expand_specfun_text(claim, specfuns)
                ensures << independent_specfun_node(claim, specfuns)
                unless meta["generic"]
                  found << { "target" => target, "id" => "#{target}:ensures:#{ensures.length}", "claim" => expanded_claim,
                    "scope" => "ir", "requested_scope" => "ir", "dependency_ids" => [] }
                end
                contracts << { "target" => target, "kind" => "ensures", "ordinal" => ensures.length, "claim" => claim }
              elsif statement.name == :ensures_on
                args = Array(statement.arguments&.arguments)
                if args.length == 2
                  exception = slice(source, args.first.location)
                  exception_ensures << [exception, independent_specfun_node(slice(source, args.last.location), specfuns)]
                  ordinal = exception_ensures.count { |name, _node| name == exception }
                  claim = slice(source, args.last.location)
                  found << { "target" => target, "id" => "#{target}:ensures_on:#{exception}:#{ordinal}",
                    "claim" => "on #{exception}: #{claim}", "scope" => "ir", "requested_scope" => "ir", "dependency_ids" => [] }
                  contracts << { "target" => target, "kind" => "ensures_on", "exception" => exception,
                    "ordinal" => ordinal, "claim" => claim }
                end
              elsif statement.name == :fails
                fails << slice(source, statement.arguments.location)
                contracts << { "target" => target, "kind" => "fails", "ordinal" => fails.length, "claim" => fails.last }
              elsif statement.name == :no_raise
                no_raise_clauses << statement
              end
            end
            raw_parameters = meta.fetch("parameters").to_s.split(",")
            parameter_nodes = Array(node.parameters&.requireds) + Array(node.parameters&.optionals) + Array(node.parameters&.keywords)
            parameters = parameter_nodes.map.with_index do |parameter, index|
              { "name" => parameter.name.to_s, "type" => raw_parameters[index].to_s.split(":", 2)[1].to_s.strip,
                "node" => Prism.parse(parameter.name.to_s).value.statements.body.first }
            end
            clauses = statements.select { |statement| statement.type == :call_node && %i[pure requires ensures fails ensures_on no_raise decreases ensures_commit ensures_rollback].include?(statement.name) }
            body = statements.reverse.find { |statement| !clauses.include?(statement) }
            bodies[target] = body ? slice(source, body.location) : nil
            executable_statements = statements.reject do |statement|
              statement.type == :call_node && %i[pure requires ensures fails ensures_on].include?(statement.name)
            end
            lowered_control_body = independent_control_body(executable_statements)
            proof_models[target] = { "target" => target, "parameters" => parameters, "requires" => requires, "ensures" => ensures,
              "ensure_claims" => statements.filter_map do |statement|
                next unless statement.type == :call_node && statement.name == :ensures
                expression = Array(statement.arguments&.arguments).first
                slice(source, expression.location) if expression
              end,
              "exception_ensures" => exception_ensures, "fails" => fails,
              "body" => lowered_control_body || body, "body_statement_count" => executable_statements.length,
              "pure" => clauses.any? { |clause| clause.name == :pure }, "return_type" => meta["return_type"] }
            declared_proofs = view.fetch(:proof_metadata, {}).select do |line, _name|
              line > header_line && line <= node.location.end_line
            end.values
            proof_models[target]["explicit_proof"] = declared_proofs.first if declared_proofs.length == 1
            no_raise_clauses.each do
              no_raise = no_raise_source_analysis(statements, parameters)
              no_raise_body = bodies[target].to_s
              proof_models[target]["no_raise"] = no_raise.merge("body" => bodies[target],
                "spec_digest" => Digest::SHA256.hexdigest("no_raise\n#{no_raise_body}"))
              found << { "target" => target, "id" => "#{target}:no_raise",
                "claim" => "no exception escapes the method", "scope" => no_raise.fetch("scope"),
                "requested_scope" => no_raise.fetch("scope"), "dependency_ids" => [] }
              contracts << { "target" => target, "kind" => "no_raise", "ordinal" => 1, "claim" => "" }
            end
            if meta["generic"] && generic_parameters.fetch(target).all? { |parameter| parameter["constraint"].nil? }
              type_parameters = generic_parameters.fetch(target)
              projected_name = if body.is_a?(Prism::LocalVariableReadNode)
                                 body.name.to_s
                               elsif body&.type == :call_node && body.receiver.nil? && body.arguments.nil? && body.opening_loc.nil? && body.block.nil?
                                 body.name.to_s
                               end
              pure = clauses.any? { |clause| clause.name == :pure }
              supported_projection = type_parameters.length == 1 && type_parameters.first["constraint"].nil? &&
                executable_statements.length == 1 &&
                parameters.any? && parameters.all? { |parameter| parameter["type"] == type_parameters.first["name"] } &&
                meta["return_type"] == type_parameters.first["name"] && pure && projected_name &&
                requires.all? { |expression| expression.type == :true_node } && !ensures.empty? &&
                ensures.all? { |expression| prism_projection_postcondition?(expression, projected_name) }
              if supported_projection
                ensures.each_with_index do |_expression, index|
                  found << { "target" => target, "id" => "#{target}:ensures:#{index + 1}[parametric]",
                    "claim" => "for all #{type_parameters.first['name']}, result == #{projected_name}",
                    "scope" => "generic parametric", "requested_scope" => "generic parametric", "dependency_ids" => [] }
                end
              else
                type_label = type_parameters.first&.fetch("name", nil)
                suffix = type_label ? "[#{type_label}]" : ""
                found << { "target" => target, "id" => "#{target}#{suffix}:generic_parametric",
                  "claim" => "generic projection is valid for every type and input", "scope" => "generic parametric",
                  "requested_scope" => "generic parametric", "dependency_ids" => [] }
              end
            end
            return
          end
        end
        node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
      end
      view.fetch(:parsed).value.compact_child_nodes.each { |node| visit.call(node, "") }
      call_obligations = expected_call_precondition_inventory(source)
      { source: source, digest: Digest::SHA256.hexdigest(source), obligations: found + call_obligations,
        call_preconditions: call_obligations, contracts: contracts,
        bodies: bodies, proof_models: proof_models, generic_targets: targets.uniq, generic_parameters: generic_parameters,
        coverage_inventory: expected_coverage_inventory(source) }
    end

    def prism_projection_postcondition?(node, projected_name)
      return false unless node.is_a?(Prism::CallNode) && node.name == :== && node.receiver && node.arguments&.arguments&.length == 1 && node.block.nil?
      left = node.receiver
      right = node.arguments.arguments.first
      result_left = left.is_a?(Prism::CallNode) && left.receiver.nil? && left.arguments.nil? && left.name == :result
      result_right = right.is_a?(Prism::CallNode) && right.receiver.nil? && right.arguments.nil? && right.name == :result
      projection_left = left.is_a?(Prism::CallNode) && left.receiver.nil? && left.arguments.nil? && left.name.to_s == projected_name
      projection_right = right.is_a?(Prism::CallNode) && right.receiver.nil? && right.arguments.nil? && right.name.to_s == projected_name
      (result_left && projection_right) || (result_right && projection_left)
    end

    # Re-derive the release coverage ledger with a separate Prism walk. The
    # producer's row array, paths, and key list are never used as input here.
    def expected_coverage_inventory(source)
      coverage_view = generic_prism_view(source, require_generic: false)
      parsed = coverage_view ? coverage_view.fetch(:parsed) : Prism.parse(source)
      raise 'SOURCE_COVERAGE_PARSE_FAILED' unless parsed.value
      reject_unresolved_dynamic_definitions!(source, parsed)
      lines = source.to_s.lines
      marker_line = 0
      marker_line += 1 if lines[marker_line]&.start_with?('#!')
      marker_line += 1 while marker_line < lines.length && lines[marker_line].match?(/\A[ \t]*#.*(?:coding|encoding|frozen_string_literal|warn_indent|shareable_constant_value)[ \t]*:/i)
      dialect_match = lines[marker_line]&.match(/\A[ \t]*# rubyvow:[ \t]*([^ \t\r\n]+)[ \t]*(?:\r?\n)?\z/)
      dialect = dialect_match && dialect_match[1]
      rows = []
      add = lambda do |target, kind, node, content, path, exit_kind, callee, node_tag = nil|
        offset = node.location.start_offset
        if kind == 'method'
          header_line = source.byteslice(0, offset).to_s.count("\n")
          original_line = lines[header_line].to_s
          modifier_index = original_line.index(/(?:verified|total)\s+def\s/)
          if modifier_index
            line_offset = lines.take(header_line).join.bytesize
            offset = line_offset + original_line.index('def', modifier_index).to_i
          end
          content = original_line.strip.sub(/\A(?:verified|total)\s+/, '')
        end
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
        definition = if node.is_a?(Prism::DefNode)
                       node
                     elsif node.is_a?(Prism::CallNode) && %i[verified total].include?(node.name)
                       node.arguments&.arguments&.find { |child| child.is_a?(Prism::DefNode) }
                     end
        unless definition
          node.compact_child_nodes.each { |child| walk_target.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
          next
        end
        owner = namespace.empty? ? nil : namespace
        target = [owner, definition.receiver ? '.' : '#', definition.name].compact.join
        wrapper = Array(definition.body&.body).find { |child| child.is_a?(Prism::LambdaNode) }
        statements = if node.is_a?(Prism::DefNode)
                       Array(definition.body&.body).compact
                     else
                       Array(wrapper&.body&.body).compact
                     end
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

    def reject_unresolved_dynamic_definitions!(source, parsed)
      dynamic_names = %w[define_method define_singleton_method class_eval module_eval class_exec module_exec
        instance_eval instance_exec eval alias_method remove_method undef_method attr_reader attr_writer
        attr_accessor attr module_function private_class_method public_class_method method public_method
        instance_method public_instance_method]
      dispatch_names = %w[send public_send __send__]
      dynamic_definition = nil
      visit = lambda do |node|
        next unless node.respond_to?(:type)
        if node.is_a?(Prism::CallNode)
          name = node.name.to_s
          dynamic = dynamic_names.include?(name)
          if dispatch_names.include?(name)
            first = node.arguments&.arguments&.first
            dispatched_name = static_method_name(first)
            dynamic = dispatched_name.nil? || dynamic_names.include?(dispatched_name) || dispatch_names.include?(dispatched_name)
          elsif node.name == :call && node.receiver.is_a?(Prism::CallNode) &&
                %i[method public_method].include?(node.receiver.name)
            first = node.receiver.arguments&.arguments&.first
            dispatched_name = static_method_name(first)
            dynamic = dispatched_name.nil? || dynamic_names.include?(dispatched_name)
          end
          if dynamic
            dynamic_definition = node
            next
          end
        elsif node.is_a?(Prism::AliasMethodNode) || node.is_a?(Prism::UndefNode)
          dynamic_definition = node
          next
        end
        node.compact_child_nodes.each { |child| visit.call(child) } if node.respond_to?(:compact_child_nodes)
      end
      visit.call(parsed.value)
      if dynamic_definition
        raise "SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED@#{dynamic_definition.location.start_offset}"
      end
      true
    end

    def static_method_name(node)
      return node.unescaped.to_s if node.is_a?(Prism::SymbolNode) || node.is_a?(Prism::StringNode)
      nil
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
      reason = if error.message.start_with?('SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED@')
                 error.message
               else
                 "SOURCE_COVERAGE_REPLAY_FAILED:#{error.class}"
               end
      { valid: false, errors: [reason], missing_keys: [], extra_keys: [] }
    end

    # A small independent exit inventory for fault injection. It operates on
    # Prism nodes before producer lowering, so deleting an early return or
    # raise from a producer view cannot silently shrink the obligation set.
    # This inventory is intentionally not used to claim method correctness:
    # unsupported control-flow shapes remain outside the current proof gate.
    def expected_exit_inventory(source, targets: nil)
      source = source.dup.force_encoding(Encoding::UTF_8)
      raise "SOURCE_ENCODING" unless source.valid_encoding?
      independent_view = generic_prism_view(source, require_generic: false)
      parsed = independent_view ? independent_view.fetch(:parsed) : Prism.parse(source)
      reject_unresolved_dynamic_definitions!(source, parsed)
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

    # Independent call-site inventory. This walk is not shared with Core's
    # producer and includes only executable source calls, not calls inside the
    # declared contract expressions.
    def expected_call_precondition_inventory(source)
      primitive = %w[abs size length to_i to_s nil? positive? negative? even? odd? min max first last empty? include? fetch keys values each map select reject find raise fail throw]
      operators = %w[+ - * / % ** == != < <= > >= <=> === =~ !~ [] []= ! ~ +@ -@ && || & | ^ << >>]
      independent_view = generic_prism_view(source, require_generic: false)
      parsed = independent_view ? independent_view.fetch(:parsed) : Prism.parse(source)
      methods = independent_call_methods(source, parsed.value, independent_view ? independent_view.fetch(:metadata, {}) : {})
      by_target = methods.to_h { |item| [item.fetch("target"), item] }
      contract_spans = expected_coverage_inventory(source).fetch("rows").select { |row| row.fetch("kind") == "clause" }
      nodes = {}
      block_ranges = []
      find_nodes = lambda do |node|
        return unless node.respond_to?(:type)
        nodes[node.location.start_offset] = node if node.is_a?(Prism::CallNode)
        block_ranges << [node.location.start_offset, node.location.end_offset] if node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode)
        node.compact_child_nodes.each { |child| find_nodes.call(child) } if node.respond_to?(:compact_child_nodes)
      end
      find_nodes.call(parsed.value)
      rows = []
      methods.each do |caller|
        expected_coverage_inventory(source).fetch("rows").each do |site|
          next unless site.fetch("kind") == "callee" && site.fetch("target") == caller.fetch("target")
          offset = site.dig("position", "offset")
          directive_line = source.byteslice(0, offset).to_s.count("\n")
          next if source.lines[directive_line].to_s.match?(/\A[ \t]*proof[ \t]+lean[ \t]+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']+)+[ \t]*\r?\n?\z/)
          next if contract_spans.any? do |span|
            span.fetch("target") == caller.fetch("target") && offset >= span.dig("position", "offset") &&
              offset < span.dig("position", "offset") + span.fetch("content").bytesize
          end
          node = nodes[offset]
          next unless node && !operators.include?(node.name.to_s) && !independent_parameter_reference?(node, caller)
          next if !by_target[independent_call_target(caller.fetch('target'), node)] &&
            independently_inlined_helper_site?(source, caller, node, offset)
          context = independent_call_context(caller, node, block_ranges)
          row = independent_call_row(source, caller, node, offset, by_target, context)
          rows << row if row
        end
      end
      rows.sort_by { |item| item.fetch("id") }
    rescue StandardError => error
      raise error.message if error.message.start_with?('SOURCE_COVERAGE_DYNAMIC_DEFINITION_UNSUPPORTED@')
      raise "CALL_PRECONDITION_SOURCE_REPLAY_FAILED:#{error.class}"
    end

    def independently_inlined_helper_site?(source, caller, node, offset)
      body = Array(caller.fetch('body'))
      return false unless body.length == 1 && body.first.is_a?(Prism::CallNode) &&
        body.first.location.start_offset == offset && body.first.location.length == node.location.length
      expanded_source, expanded_node = independent_static_helper_body(source, caller.fetch('target'), node)
      expanded_source && expanded_node && expanded_source != node.location.slice.to_s
    rescue StandardError
      false
    end

    def independent_call_methods(source, root, metadata = {})
      result = []
      visit = nil
      visit = lambda do |node, namespace|
        return unless node.respond_to?(:type)
        if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
          name = slice(source, node.constant_path.location)
          visit.call(node.body, namespace.empty? ? name : "#{namespace}::#{name}")
          return
        end
        if node.is_a?(Prism::DefNode)
          target = [namespace.empty? ? nil : namespace, node.receiver ? "." : "#", node.name].compact.join
          header_line = source.byteslice(0, node.location.start_offset).to_s.count("\n") + 1
          meta = metadata.find { |(line, short), _value| line == header_line && target.end_with?(short) }&.last
          if meta
            parameters = (Array(node.parameters&.requireds) + Array(node.parameters&.optionals) + Array(node.parameters&.keywords)).map.with_index do |parameter, index|
              { "name" => parameter.name.to_s,
                "type" => meta.fetch("parameters").to_s.split(",")[index].to_s.split(":", 2)[1].to_s.strip }
            end
            statements = Array(node.body&.body).compact
            requires = statements.select { |item| item.is_a?(Prism::CallNode) && item.name == :requires }
              .map { |item| slice(source, Array(item.arguments&.arguments).first&.location).to_s.force_encoding(Encoding::UTF_8) }
            body = Array(node.body&.body).compact.reject do |item|
              item.is_a?(Prism::CallNode) && %i[pure requires ensures fails ensures_on no_raise decreases ensures_commit ensures_rollback].include?(item.name)
            end
            result << { "target" => target, "parameters" => parameters, "requires" => requires, "body" => body }
            return
          end
        end
        node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
      end
      root.compact_child_nodes.each { |node| visit.call(node, "") }
      result
    end

    def independent_call_row(source, caller, node, offset, by_target, context)
      callee_target = independent_call_target(caller.fetch("target"), node)
      callee = callee_target && by_target[callee_target]
      return nil if !callee && %w[abs size length to_i to_s nil? positive? negative? even? odd? min max first last empty? include? fetch keys values each map select reject find raise fail throw].include?(node.name.to_s)
      display = callee_target || independent_unresolved_call_target(caller.fetch("target"), node)
      arguments = Array(node.arguments&.arguments)
      argument_sources = arguments.map { |argument| argument.location.slice.to_s.force_encoding(Encoding::UTF_8).strip }
      callee_requires = callee ? callee.fetch("requires") : []
      material = { caller: caller.fetch("target"), site: offset, callee: display,
        arguments: argument_sources, caller_requires: caller.fetch("requires"), callee_requires: callee_requires }
      base = { "target" => caller.fetch("target"),
        "id" => "#{caller.fetch('target')}:call_precondition@#{offset}:#{display}",
        "claim" => "call #{display} satisfies its declared preconditions", "scope" => "ir",
        "requested_scope" => "ir", "dependency_ids" => [], "source_digest" => Digest::SHA256.hexdigest(source),
        "spec_digest" => Digest::SHA256.hexdigest(JSON.generate(material)), "artifact_digest" => nil,
        "axioms" => [], "assumptions" => [], "basis" => nil, "counterexample" => nil }
      return base.merge("status" => "UNKNOWN", "backend" => "none", "assurance" => "unknown",
        "evidence" => nil, "reason_codes" => ["CALL_TARGET_UNRESOLVED"]) unless callee
      result = independent_call_precondition_result(caller, callee, arguments, context)
      material[:entry_domain_z3] = result[:entry_domain] if result.key?(:entry_domain)
      if result.fetch(:status) == :unsat
        base.merge("status" => "SMT_VALID", "backend" => "z3", "assurance" => "solver_validated",
          "basis" => "relative_to_tcb", "evidence" => material.merge(z3: result.fetch(:detail)), "reason_codes" => [])
      else
        base.merge("status" => "UNKNOWN", "backend" => "none", "assurance" => "unknown",
          "evidence" => material.merge(z3: result.fetch(:detail)),
          "reason_codes" => result[:reason_code] ? [result.fetch(:reason_code)] :
            [result.fetch(:status) == :sat ? "CALL_PRECONDITION_NOT_ESTABLISHED" : "CALL_PRECONDITION_SOLVER_UNKNOWN"])
      end
    end

    def independent_call_context(caller, call_node, block_ranges)
      parameters = caller.fetch("parameters").map { |item| item.fetch("name") }
      writes = []
      loops = []
      visit = lambda do |node|
        return unless node.respond_to?(:type)
        type = node.type.to_s
        if node.is_a?(Prism::WhileNode) || node.is_a?(Prism::UntilNode) || node.is_a?(Prism::ForNode)
          loops << [node.location.start_offset, node.location.end_offset]
        end
        local_write = (type.start_with?("local_variable_") && type.include?("write")) ||
          node.is_a?(Prism::LocalVariableTargetNode)
        if local_write && node.respond_to?(:name) && parameters.include?(node.name.to_s)
          writes << [node.name.to_s, node.location.start_offset, node.location.end_offset]
        end
        node.compact_child_nodes.each { |child| visit.call(child) } if node.respond_to?(:compact_child_nodes)
      end
      caller.fetch("body").each { |node| visit.call(node) }
      call_offset = call_node.location.start_offset
      prior_write = writes.any? { |_name, start_offset, _end_offset| start_offset < call_offset }
      loop_range = loops.find { |start_offset, end_offset| call_offset >= start_offset && call_offset <= end_offset }
      loop_write = loop_range && writes.any? do |_name, start_offset, end_offset|
        start_offset >= loop_range[0] && end_offset <= loop_range[1]
      end
      { block_nested: !call_node.block.nil? || block_ranges.any? { |start_offset, end_offset| call_node.location.start_offset > start_offset && call_node.location.start_offset < end_offset },
        prior_parameter_write: prior_write, prior_loop_write: !!loop_write }
    end

    def independent_local_call?(node)
      node.receiver.nil? && node.arguments.nil? && node.opening_loc.nil?
    end

    def independent_parameter_reference?(node, caller)
      independent_local_call?(node) && caller.fetch("parameters").any? { |parameter| parameter.fetch("name") == node.name.to_s }
    end

    def independent_call_target(caller_target, node)
      match = caller_target.to_s.match(/\A(.*)([.#])[^.#]+\z/)
      owner, separator = match ? [match[1], match[2]] : ["", "."]
      if node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)
        [owner, separator, node.name.to_s].join
      elsif node.receiver.is_a?(Prism::ConstantReadNode) || node.receiver.is_a?(Prism::ConstantPathNode)
        [node.receiver.location.slice.to_s, ".", node.name.to_s].join
      end
    rescue StandardError
      nil
    end

    def independent_unresolved_call_target(caller_target, node)
      receiver = node.receiver && node.receiver.location.slice.to_s
      [caller_target, receiver, node.name.to_s].compact.join(".")
    end

    def independent_call_precondition_result(caller, callee, arguments, context)
      caller_parameters = caller.fetch("parameters")
      callee_parameters = callee.fetch("parameters")
      return { status: :unknown, detail: "call arity or parameter types are unsupported" } unless
        arguments.length == callee_parameters.length && caller_parameters.all? { |item| item["type"] == "Integer" } &&
        callee_parameters.all? { |item| item["type"] == "Integer" }
      substitutions = {}
      callee_parameters.zip(arguments).each do |parameter, argument|
        name = if argument.is_a?(Prism::LocalVariableReadNode) && argument.depth <= 1
                 argument.name.to_s
               elsif argument.is_a?(Prism::CallNode) && argument.receiver.nil? && argument.arguments.nil? && argument.opening_loc.nil?
                 argument.name.to_s
               end
        return { status: :unknown, detail: "call argument is outside the supported scalar subset" } unless
          name && caller_parameters.any? { |item| item["name"] == name }
        substitutions[parameter.fetch("name")] = name
      end
      return { status: :unknown, detail: "call is nested in a block or lambda" } if context.fetch(:block_nested)
      return { status: :unknown, detail: "CALLER_BINDING_REASSIGNED", reason_code: "CALLER_BINDING_REASSIGNED" } if context.fetch(:prior_parameter_write)
      return { status: :unknown, detail: "CALLER_BINDING_LOOP_CARRIED", reason_code: "CALLER_BINDING_LOOP_CARRIED" } if context.fetch(:prior_loop_write)
      requirements = callee.fetch("requires").map do |text|
        text.gsub(/\b[a-z_]\w*\b/) { |name| substitutions.fetch(name, name) }
      end
      caller_requires = caller.fetch("requires")
      pre = IR::Expression.new(caller_requires.empty? ? "true" : caller_requires.map { |text| "(#{text})" }.join(" && "))
      declarations = caller_parameters.map { |item| "(declare-const #{item.fetch('name')} Int)" }.join("\n")
      solver = Verification::Z3.new
      entry_domain = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})")
      return { status: :unknown, detail: "caller entry domain is not independently satisfiable: #{entry_domain[:status]}",
        entry_domain: entry_domain[:detail] } unless entry_domain[:status] == :sat
      post = IR::Expression.new(requirements.empty? ? "true" : requirements.map { |text| "(#{text})" }.join(" && "))
      implication = solver.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{pre.smt})\n(assert (not #{post.smt}))")
      implication.merge(entry_domain: entry_domain[:detail])
    rescue IR::ParseError, ArgumentError => error
      { status: :unknown, detail: "unsupported call contract: #{error.class}" }
    end

    def independent_proof_check_source(proof_source, model, ordinal, source, witness: nil, precondition_association: :left, proof_path: nil)
      return nil unless proof_source.is_a?(String) && model.is_a?(Hash) && ordinal.positive?
      return independent_explicit_proof_check_source(proof_source, model, ordinal, source, proof_path) if model["explicit_proof"]
      parameters = model.fetch("parameters")
      names = parameters.map { |item| item.fetch("name") }
      bool_names = parameters.select { |item| item.fetch("type") == "Bool" }.map { |item| item.fetch("name") }
      types = parameters.to_h do |item|
        lean_type = { "Integer" => "_root_.Int", "Bool" => "_root_.Bool" }.fetch(item.fetch("type"))
        [item.fetch("name"), lean_type]
      end
      body_node = model.fetch("body")
      body_source, body_node = independent_static_helper_body(source, model.fetch("target"), body_node)
      return nil unless body_source && body_node
      body = independent_lean_term(body_node, body_source, names, bool_names: bool_names)
      return nil unless body
      preconditions = model.fetch("requires").map { |node| independent_lean_term(node, source, names, bool_names: bool_names) }
      postconditions = model.fetch("ensures").map do |node|
        independent_lean_term(node, source, names, result_term: body, bool_names: bool_names)
      end
      return nil if preconditions.any?(&:nil?) || postconditions.any?(&:nil?) || ordinal > postconditions.length
      precondition = if preconditions.empty?
                       "_root_.True"
                     elsif precondition_association == :right
                       preconditions.reverse.reduce { |right, left| "(_root_.And #{left} #{right})" }
                     else
                       preconditions.reduce { |left, right| "(_root_.And #{left} #{right})" }
                     end
      binders = parameters.map { |item| "(#{item.fetch('name')} : #{types.fetch(item.fetch('name'))})" }
      binders << "(hpre : #{precondition})"
      expected_type = "(#{binders.join(' → ')} → #{postconditions.fetch(ordinal - 1)})"
      theorem_name = "rubyvow_post_#{ordinal}"
      # Add an ordinary named declaration so the strict Lean inventory audits
      # its axioms too. The root qualification prevents a candidate namespace
      # or local name from redirecting the theorem being checked.
      check_name = "rubyvow_expected_type_check_#{ordinal}"
      checked_source = proof_source + "\ntheorem #{check_name} : #{expected_type} := @_root_.#{theorem_name}\n"
      { "source" => checked_source, "expected_type" => expected_type, "theorem" => theorem_name,
        "witness_valid" => independent_witness_valid?(model, source, witness) }
    rescue KeyError, ArgumentError, TypeError
      nil
    end

    # Independently reconstruct the narrow static-helper slice used by a
    # source body before checking its ordinary Lean proof obligation. This
    # parser walk is separate from RubyFlow and only substitutes literal or
    # local-parameter arguments into one-expression required-positional
    # helpers in a closed, plain target class.
    def independent_static_helper_body(source, target, body_node)
      return [source, body_node] unless body_node.is_a?(Prism::CallNode) &&
        body_node.receiver.is_a?(Prism::ConstantReadNode)
      view = generic_prism_view(source, require_generic: false)
      return [nil, nil] unless view
      root = view.fetch(:parsed).value
      class_name = target.to_s.split(/[.#]/, 2).first
      top_level = root.statements&.body || []
      return [nil, nil] unless top_level.length == 1 && top_level.first.is_a?(Prism::ClassNode)
      klass = top_level.first
      return [nil, nil] unless klass.constant_path.is_a?(Prism::ConstantReadNode) &&
        klass.constant_path.name.to_s == class_name && klass.superclass.nil?
      methods = klass.body&.body || []
      return [nil, nil] unless methods.all? { |item| item.is_a?(Prism::DefNode) && item.receiver.is_a?(Prism::SelfNode) }
      method_lists = methods.group_by { |item| item.name.to_s }
      expanded = independent_expand_static_helper_call(body_node, view.fetch(:source), class_name, method_lists, [])
      return [nil, nil] unless expanded
      parsed = Prism.parse(expanded)
      return [nil, nil] unless parsed.success? && parsed.value.statements&.body&.length == 1
      [expanded, parsed.value.statements.body.first]
    rescue StandardError
      [nil, nil]
    end

    def independent_expand_static_helper_call(node, source, class_name, methods, stack)
      return node.location.slice.to_s unless node.is_a?(Prism::CallNode) &&
        node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name.to_s == class_name
      return nil unless node.call_operator_loc&.slice == '.' && !node.block
      name = node.name.to_s
      return nil if stack.include?(name)
      candidates = methods.fetch(name, [])
      return nil unless candidates.length == 1
      helper = candidates.first
      parameters = helper.parameters
      return nil unless parameters && parameters.requireds.length == parameters.requireds.size &&
        parameters.keywords.empty? && parameters.optionals.empty? && parameters.posts.empty? &&
        parameters.rest.nil? && parameters.keyword_rest.nil? && parameters.block.nil?
      arguments = node.arguments&.arguments || []
      return nil unless arguments.length == parameters.requireds.length && arguments.all? do |argument|
        %i[local_variable_read_node integer_node true_node false_node nil_node].include?(argument.type)
      end
      statements = helper.body.is_a?(Prism::StatementsNode) ? helper.body.body : []
      return nil unless statements.length == 1
      helper_body = statements.first
      return nil unless %i[call_node local_variable_read_node integer_node true_node false_node nil_node parentheses_node].include?(helper_body.type)
      replacements = parameters.requireds.map(&:name).map(&:to_s).zip(arguments.map { |argument| argument.location.slice.to_s }).to_h
      reads = []
      visit = lambda do |value|
        reads << value if value.is_a?(Prism::LocalVariableReadNode) && replacements.key?(value.name.to_s)
        value.child_nodes.compact.each { |child| visit.call(child) } if value.respond_to?(:child_nodes)
      end
      visit.call(helper_body)
      expanded = helper_body.location.slice.to_s.b.dup
      body_start = helper_body.location.start_offset
      reads.sort_by { |read| -read.location.start_offset }.each do |read|
        start = read.location.start_offset - body_start
        finish = start + read.location.length
        expanded[start...finish] = "(#{replacements.fetch(read.name.to_s).b})"
      end
      parsed = Prism.parse(expanded)
      return nil unless parsed.success? && parsed.value.statements&.body&.length == 1
      independent_expand_static_helper_call(parsed.value.statements.body.first, expanded, class_name, methods, stack + [name])
    end

    def independent_explicit_proof_check_source(proof_source, model, ordinal, source, proof_path)
      return nil unless proof_path
      theorem = model.fetch("explicit_proof")
      return nil unless theorem.match?(/\A[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+\z/)
      sidecar_path = proof_path.to_s.sub(/\.(?:rbv|rbvs|rb)\z/, ".lean")
      return nil unless File.file?(sidecar_path)
      sidecar = File.binread(sidecar_path).force_encoding(Encoding::UTF_8)
      return nil unless sidecar.valid_encoding?
      prefix = sidecar.end_with?("\n") ? sidecar : "#{sidecar}\n"
      return nil unless proof_source.start_with?(prefix)
      suffix = proof_source.delete_prefix(prefix).sub(/\A(?:\r?\n)+/, "")
      return nil unless suffix.lines.length == 1 && suffix.match?(/\Atheorem rubyvow_explicit_binding\b.*:=\s*@_root_\.#{Regexp.escape(theorem)}\b.*\r?\n?\z/)

      parameters = model.fetch("parameters")
      names = parameters.map { |item| item.fetch("name") }
      bool_names = parameters.select { |item| item.fetch("type") == "Bool" }.map { |item| item.fetch("name") }
      body = independent_lean_term(model.fetch("body"), source, names, bool_names: bool_names)
      preconditions = model.fetch("requires").map { |node| independent_lean_term(node, source, names, bool_names: bool_names) }
      posts = model.fetch("ensures").map do |node|
        independent_lean_term(node, source, names, result_term: body, bool_names: bool_names)
      end
      return nil unless body && preconditions.none?(&:nil?) && posts.none?(&:nil?) && ordinal <= posts.length
      pre = preconditions.empty? ? "_root_.True" : preconditions.map { |term| "(#{term})" }.join(" ∧ ")
      binders = parameters.map do |item|
        lean_type = { "Integer" => "_root_.Int", "Bool" => "_root_.Bool" }.fetch(item.fetch("type"))
        "(#{item.fetch('name')} : #{lean_type})"
      end
      binders << "(hpre : #{pre})"
      expected_type = "(#{binders.join(' → ')} → #{posts.fetch(ordinal - 1)})"
      check_name = "rubyvow_explicit_expected_type_check_#{ordinal}"
      checked_source = proof_source + "theorem #{check_name} : #{expected_type} := @_root_.rubyvow_explicit_binding\n"
      { "source" => checked_source, "expected_type" => expected_type, "theorem" => theorem,
        "witness_valid" => true }
    rescue KeyError, ArgumentError, TypeError, SystemCallError
      nil
    end

    def independent_lean_term(node, source, parameter_names, result_term: nil, bool_names: [], bool_context: false)
      if node.is_a?(Array)
        return case node[0]
        when :rvnil
          return nil
        when :rvexpr
          return independent_lean_term(node[1], source, parameter_names, result_term: result_term,
            bool_names: bool_names, bool_context: bool_context)
        when :rvnot
          predicate = independent_lean_term(node[1], source, parameter_names, result_term: result_term,
            bool_names: bool_names, bool_context: true)
          return predicate && "(not #{predicate})"
        when :rvbranch
          condition = independent_lean_term(node[1], source, parameter_names, result_term: result_term,
            bool_names: bool_names, bool_context: true)
          yes = independent_lean_term(node[2], source, parameter_names, result_term: result_term,
            bool_names: bool_names, bool_context: bool_context)
          no = independent_lean_term(node[3], source, parameter_names, result_term: result_term,
            bool_names: bool_names, bool_context: bool_context)
          return nil unless condition && yes && no
          return "(if #{condition} then #{yes} else #{no})"
        when :rvlet
          value = independent_lean_term(node[2], source, parameter_names, result_term: result_term,
            bool_names: bool_names)
          body = independent_lean_term(node[3], source, parameter_names + [node[1]],
            result_term: result_term, bool_names: bool_names, bool_context: bool_context)
          return nil unless value && body
          return "(let #{node[1]} := #{value}; #{body})"
        else
          return nil
        end
      end
      return nil unless node.respond_to?(:type)
      case node.type
      when :integer_node
        "(#{node.value} : _root_.Int)"
      when :true_node then bool_context ? "_root_.Bool.true" : "_root_.True"
      when :false_node then bool_context ? "_root_.Bool.false" : "_root_.False"
      when :local_variable_read_node
        parameter_names.include?(node.name.to_s) ? node.name.to_s : nil
      when :parentheses_node
        statements = Array(node.body&.body)
        return nil unless statements.length == 1
        independent_lean_term(statements.first, source, parameter_names,
          result_term: result_term, bool_names: bool_names, bool_context: bool_context)
      when :and_node, :or_node
        left = independent_lean_term(node.left, source, parameter_names, result_term: result_term, bool_names: bool_names)
        right = independent_lean_term(node.right, source, parameter_names, result_term: result_term, bool_names: bool_names)
        return nil unless left && right
        "(_root_.#{node.type == :and_node ? 'And' : 'Or'} #{left} #{right})"
      when :not_node
        value = independent_lean_term(node.receiver || node.statement, source, parameter_names,
          result_term: result_term, bool_names: bool_names)
        value && "(_root_.Not #{value})"
      else
        return nil unless node.type == :call_node
        if node.receiver.nil? && node.name == :old
          args = Array(node.arguments&.arguments)
          return nil unless args.length == 1
          return independent_lean_term(args.first, source, parameter_names, result_term: result_term,
            bool_names: bool_names, bool_context: bool_context)
        end
        if node.receiver.nil? && node.arguments.nil?
          return result_term if node.name == :result && result_term
          return node.name.to_s if parameter_names.include?(node.name.to_s)
          return nil
        end
        args = Array(node.arguments&.arguments)
        bool_comparison = %i[== !=].include?(node.name) && args.length == 1 &&
          [node.receiver, args.first].any? do |part|
            part&.type == :true_node || part&.type == :false_node ||
              (part&.type == :local_variable_read_node && bool_names.include?(part.name.to_s)) ||
              (part&.type == :call_node && part.receiver.nil? && part.name == :result && result_term&.include?("Bool"))
          end
        left = independent_lean_term(node.receiver, source, parameter_names, result_term: result_term,
          bool_names: bool_names, bool_context: bool_comparison)
        right = args.length == 1 ? independent_lean_term(args.first, source, parameter_names,
          result_term: result_term, bool_names: bool_names, bool_context: bool_comparison) : nil
        return nil unless left
        case node.name
        when :+ then right && "(_root_.Int.add #{left} #{right})"
        when :-
          if right
            "(_root_.Int.sub #{left} #{right})"
          elsif node.receiver
            "(_root_.Int.neg #{left})"
          end
        when :* then right && "(_root_.Int.mul #{left} #{right})"
        when :== then right && "(_root_.Eq #{left} #{right})"
        when :!= then right && "(_root_.Not (_root_.Eq #{left} #{right}))"
        when :< then right && "(_root_.Int.lt #{left} #{right})"
        when :<= then right && "(_root_.Int.le #{left} #{right})"
        when :> then right && "(_root_.Int.lt #{right} #{left})"
        when :>= then right && "(_root_.Int.le #{right} #{left})"
        else nil
        end
      end
    rescue StandardError
      nil
    end

    def independent_witness_valid?(model, source, witness)
      return false unless witness.is_a?(Hash)
      parameters = model.fetch("parameters")
      names = parameters.map { |item| item.fetch("name") }
      return false unless witness.keys.map(&:to_s).sort == names.sort
      values = witness.to_h { |key, value| [key.to_s, value] }
      valid_types = parameters.all? do |item|
        value = values.fetch(item.fetch("name"))
        case item.fetch("type")
        when "Integer" then value.is_a?(Integer)
        when "Bool" then value == true || value == false
        else false
        end
      end
      return false unless valid_types
      model.fetch("requires").all? { |node| independent_eval(node, source, values) == true }
    rescue StandardError
      false
    end

    # Independently lower structured Ruby exits from Prism nodes. This path is
    # separate from the producer's RubyFlow tree and solver strings.
    def independent_control_body(statements)
      nodes = Array(statements).compact
      return nil if nodes.empty?
      return nil unless nodes.any? do |node|
        node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode) ||
          node.is_a?(Prism::ReturnNode) || node.is_a?(Prism::BeginNode)
      end
      independent_control_sequence(nodes, nil, allow_sequence: true)
    rescue StandardError
      nil
    end

    def independent_control_sequence(nodes, continuation, allow_sequence:)
      list = Array(nodes).compact
      return nil if list.empty? || (!allow_sequence && list.length > 1)
      result = continuation
      list.reverse_each do |node|
        result = case node
                 when Prism::ReturnNode
                   args = Array(node.arguments&.arguments)
                   return nil unless args.length == 1
                   [:rvexpr, args.first]
                 when Prism::IfNode
                   return nil if Array(node.statements&.body).length > 1
                   yes = independent_control_sequence(Array(node.statements&.body), result, allow_sequence: false)
                   return nil unless yes
                   no = independent_control_alternative(node.subsequent, result)
                   return nil unless no
                   [:rvbranch, node.predicate, yes, no]
                 when Prism::UnlessNode
                   return nil if Array(node.statements&.body).length > 1
                   yes = independent_control_sequence(Array(node.statements&.body), result, allow_sequence: false)
                   return nil unless yes
                   no = independent_control_alternative(node.else_clause, result)
                   return nil unless no
                   [:rvbranch, [:rvnot, node.predicate], yes, no]
                 when Prism::BeginNode
                   independent_control_begin(node, result)
                 when Prism::LocalVariableWriteNode
                   return nil unless result
                   [:rvlet, node.name.to_s, node.value, result]
                 else
                   if result
                     return nil unless independent_discardable_control_expression?(node)
                     result
                   else
                     [:rvexpr, node]
                   end
                 end
        return nil unless result
      end
      result || [:rvnil]
    end

    def independent_control_alternative(clause, continuation)
      if clause.is_a?(Prism::ElseNode)
        return nil if Array(clause.statements&.body).length > 1
        independent_control_sequence(Array(clause.statements&.body), continuation, allow_sequence: false)
      elsif clause
        independent_control_sequence([clause], continuation, allow_sequence: false)
      else
        continuation || [:rvnil]
      end
    end

    def independent_control_begin(node, continuation)
      ensure_clause = node.ensure_clause
      if ensure_clause
        ensure_nodes = Array(ensure_clause.statements&.body)
        return nil if ensure_nodes.empty? || !ensure_nodes.all? do |item|
          item.is_a?(Prism::IntegerNode) || item.is_a?(Prism::TrueNode) ||
            item.is_a?(Prism::FalseNode) || item.is_a?(Prism::NilNode)
        end
      end
      rescue_clause = node.rescue_clause
      if rescue_clause
        return nil if rescue_clause.subsequent
        body = Array(node.statements&.body)
        return nil unless body.length == 1 && body.first.is_a?(Prism::CallNode) &&
          body.first.receiver.nil? && body.first.name == :raise
        args = Array(body.first.arguments&.arguments)
        return nil unless args.length == 1 && args.first.is_a?(Prism::ConstantReadNode)
        exception = args.first.location.slice
        handled = Array(rescue_clause.exceptions).map { |item| item.location.slice }
        return nil unless handled == [exception]
        handler = Array(rescue_clause.statements&.body)
        return nil if handler.length > 1
        independent_control_sequence(handler, continuation, allow_sequence: false)
      else
        body = Array(node.statements&.body)
        return nil if body.length > 1
        independent_control_sequence(body, continuation, allow_sequence: false)
      end
    end

    def independent_discardable_control_expression?(node)
      node.is_a?(Prism::IntegerNode) || node.is_a?(Prism::TrueNode) ||
        node.is_a?(Prism::FalseNode) || node.is_a?(Prism::NilNode) ||
        node.is_a?(Prism::LocalVariableReadNode)
    end

    def independent_counterexample_valid?(model, source, ordinal, counterexample)
      return :invalid unless counterexample.is_a?(Hash) && ordinal.positive?
      parameters = model.fetch("parameters")
      names = parameters.map { |item| item.fetch("name") }
      values = counterexample.to_h { |key, value| [key.to_s, value] }
      if model["replay_kind"] == "exception"
        exception_nodes = model.fetch("exception_ensures")
        return :unsupported unless direct_declared_exception_exit?(model.fetch("exception_body"), model.fetch("exception_exit"),
          model.fetch("declared_exceptions"), source)
        return :invalid unless values.keys.sort == names.sort && ordinal <= exception_nodes.length
        return :invalid unless parameters.all? do |item|
          value = values.fetch(item.fetch("name"))
          item.fetch("type") == "Integer" ? value.is_a?(Integer) : item.fetch("type") == "Bool" && [true, false].include?(value)
        end
        preconditions = model.fetch("requires").map { |node| independent_eval(node, source, values) }
        return :unsupported if preconditions.any?(&:nil?)
        return :invalid unless preconditions.all?(true)
        postcondition = independent_eval(exception_nodes.fetch(ordinal - 1).last, source, values)
        return :unsupported if postcondition.nil?
        return postcondition == false ? :valid : :invalid
      end
      return :invalid unless values.keys.sort == (names + ["result"]).sort
      return :invalid unless parameters.all? do |item|
        value = values.fetch(item.fetch("name"))
        item.fetch("type") == "Integer" ? value.is_a?(Integer) : item.fetch("type") == "Bool" && [true, false].include?(value)
      end
      preconditions = model.fetch("requires").map { |node| independent_eval(node, source, values) }
      return :unsupported if preconditions.any?(&:nil?)
      return :invalid unless preconditions.all?(true)
      body_value = independent_eval(model.fetch("body"), source, values)
      return :unsupported if body_value.nil?
      typed = case model.fetch("return_type")
              when "Integer" then body_value.is_a?(Integer) && values.fetch("result").is_a?(Integer)
              when "Bool" then [true, false].include?(body_value) && [true, false].include?(values.fetch("result"))
              else false
              end
      return :invalid unless typed && body_value.eql?(values.fetch("result"))
      postcondition = independent_eval(model.fetch("ensures").fetch(ordinal - 1), source, values)
      return :unsupported if postcondition.nil?
      postcondition == false ? :valid : :invalid
    rescue StandardError
      :unsupported
    end

    def independent_eval(node, source, values)
      if node.is_a?(Array)
        return case node[0]
        when :rvnil then nil
        when :rvexpr then independent_eval(node[1], source, values)
        when :rvnot
          value = independent_eval(node[1], source, values)
          [true, false].include?(value) ? !value : nil
        when :rvbranch
          condition = independent_eval(node[1], source, values)
          return nil unless [true, false].include?(condition)
          independent_eval(condition ? node[2] : node[3], source, values)
        when :rvlet
          value = independent_eval(node[2], source, values)
          return nil if value.nil?
          independent_eval(node[3], source, values.merge(node[1] => value))
        else nil
        end
      end
      return nil unless node.respond_to?(:type)
      case node.type
      when :integer_node then node.value
      when :true_node then true
      when :false_node then false
      when :local_variable_read_node
        values[node.name.to_s]
      when :parentheses_node
        statements = Array(node.body&.body)
        statements.length == 1 ? independent_eval(statements.first, source, values) : nil
      when :and_node
        left = independent_eval(node.left, source, values)
        left == true ? independent_eval(node.right, source, values) : left
      when :or_node
        left = independent_eval(node.left, source, values)
        left == true ? true : (left == false ? independent_eval(node.right, source, values) : nil)
      when :not_node
        value = independent_eval(node.statement, source, values)
        [true, false].include?(value) ? !value : nil
      when :call_node
        if node.receiver.nil? && node.name == :old
          args = Array(node.arguments&.arguments)
          return args.length == 1 ? independent_eval(args.first, source, values) : nil
        end
        return values[node.name.to_s] if node.receiver.nil? && node.arguments.nil? && values.key?(node.name.to_s)
        left = independent_eval(node.receiver, source, values)
        args = Array(node.arguments&.arguments)
        right = args.length == 1 ? independent_eval(args.first, source, values) : nil
        return nil if left.nil? || right.nil?
        case node.name
        when :+ then left + right
        when :- then left - right
        when :* then left * right
        when :== then left.eql?(right)
        when :!= then !left.eql?(right)
        when :< then left < right
        when :<= then left <= right
        when :> then left > right
        when :>= then left >= right
        else nil
        end
      else nil
      end
    end

    def verify(path, report, require_full_k: false)
      lean_timeout = configured_lean_timeout
      raise ArgumentError, "invalid Lean timeout configuration" if lean_timeout == :invalid
      expected = expected_from_source(path)
      errors = []
      adjacent_rbs = RubyVow::Analysis::RBSTypes.sidecar_path(path)
      expected_rbs_input_paths = nil
      if adjacent_rbs && File.file?(adjacent_rbs)
        parsed_types = RubyVow::Frontend::Source.new(path, File.binread(path)).parse
        implementation_source = parsed_types.implementation_source || (File.extname(path) == '.rb' ? File.binread(path) : nil)
        rbs_check = RubyVow::Analysis::RBSTypes.check(File.binread(adjacent_rbs), parsed_types.methods,
          implementation_source: implementation_source)
        errors.concat(Array(rbs_check[:errors]).map { |item| "RBS_REPLAY_#{item[:code]}" })
        expected_inputs = [File.expand_path(path)]
        if File.extname(path) == '.rbvs'
          implementation = path.sub(/\.rbvs\z/, '.rb')
          expected_inputs << File.expand_path(implementation) if File.file?(implementation)
        end
        generic_manifest = path.sub(/\.(?:rbv|rbvs)\z/, '.services.json')
        constrained_generic = parsed_types.methods.any? do |method|
          Array(method[:type_parameters]).any? { |parameter| parameter[:constraint] }
        end
        expected_inputs << File.expand_path(generic_manifest) if constrained_generic && File.file?(generic_manifest)
        expected_inputs << File.expand_path(adjacent_rbs)
        expected_rbs_input_paths = expected_inputs
        expected[:digest] = Digest::SHA256.hexdigest(expected_inputs.map do |input_path|
          "#{input_path}\0#{Digest::SHA256.file(input_path).hexdigest}"
        end.join("\n"))
      end
      generic_check = nil
      parametric_check = nil
      generic_specialized_expected = []
      generic_present = Array(report["obligations"]).any? do |item|
        item.is_a?(Hash) && (item["scope"] == "generic service instantiation" || item["scope"] == "generic parametric" || item["id"].to_s.include?("[generic:"))
      end || Array(report["input_manifest"]).any? do |item|
        item.is_a?(Hash) && item["path"].to_s.match?(/\.services\.json\z/i)
      end
      if generic_present
        service_present = Array(report["obligations"]).any? do |item|
          item.is_a?(Hash) && item["scope"] == "generic service instantiation"
        end || Array(report["input_manifest"]).any? do |item|
          item.is_a?(Hash) && item["path"].to_s.match?(/\.services\.json\z/i)
        end
        if service_present
          generic_check = Verification::GenericServiceReplay.verify(path: path, report: report)
        else
          generic_check = { decision: "UNKNOWN", expected_obligations: [], checked_keys: [], errors: [] }
        end
        if generic_check[:decision] == "REJECTED"
          return { valid: false, decision: "REJECTED", expected_targets: [], expected_obligations: [],
            checked_keys: [], errors: Array(generic_check[:errors]) }
        end
        service_expected = Array(generic_check[:expected_obligations]).select do |item|
          item["scope"] == "generic service instantiation"
        end
        specialized_check = verify_generic_specialized_rows(path, report, expected, lean_timeout, service_expected)
        unless specialized_check[:valid]
          return { valid: false, decision: "REJECTED", expected_targets: [], expected_obligations: [],
            checked_keys: [], errors: Array(specialized_check[:errors]) }
        end
        generic_specialized_expected = Array(specialized_check[:expected_obligations])
        service_expected_rows = Array(generic_check[:expected_obligations]).select do |item|
          item["scope"] == "generic service instantiation"
        end
        parametric_check = verify_generic_parametric_rows(report, expected, lean_timeout)
        unless parametric_check[:valid]
          return { valid: false, decision: "REJECTED", expected_targets: [], expected_obligations: [],
            checked_keys: [], errors: Array(parametric_check[:errors]) }
        end
        parametric_expected_rows = Array(parametric_check[:expected_obligations])
        generic_expected = service_expected_rows + generic_specialized_expected + parametric_expected_rows
        generic_ids = generic_expected.map { |item| item.fetch("id") }
        ordinary_expected = expected.fetch(:obligations).reject { |item| item["scope"] == "generic parametric" }
        ordinary_expected.group_by { |item| item.fetch("target") }.each do |target, source_rows|
          fallback_id = "#{target}:verification"
          fallback = Array(report["obligations"]).find { |item| item.is_a?(Hash) && item["id"] == fallback_id }
          actual_target_ids = Array(report["obligations"]).select do |item|
            item.is_a?(Hash) && item["id"].to_s.start_with?("#{target}:") &&
              item["scope"] != "generic service instantiation" && item["scope"] != "generic parametric" &&
              !item["id"].to_s.end_with?(":no_raise") && !item["id"].to_s.include?(":call_precondition@")
          end.map { |item| item["id"] }
          proof_model = expected.fetch(:proof_models)[target]
          if fallback && fallback["status"] == "UNKNOWN" && source_rows.any? &&
             Array(proof_model && proof_model["ensures"]).any? && actual_target_ids == [fallback_id]
            ordinary_expected.reject! do |item|
              item.fetch("target") == target && !item.fetch("id").end_with?(":no_raise") && !item.fetch("id").include?(":call_precondition@")
            end
            ordinary_expected << { "target" => target, "id" => fallback_id, "claim" => "all declared ensures hold",
              "scope" => "ir", "requested_scope" => "ir", "dependency_ids" => [], "aggregate_fallback" => true }
          end
        end
        ordinary_ids = ordinary_expected.map { |item| item.fetch("id") }
        full_ids = (ordinary_ids + generic_ids).sort
        errors << "GENERIC_EXPECTED_KEYS_MISMATCH" unless Array(report["expected_keys"]).sort == full_ids
        original_obligations = Array(report["obligations"])
        ordinary_actual = original_obligations.reject do |item|
          item.is_a?(Hash) && (item["scope"] == "generic service instantiation" || item["scope"] == "generic parametric" || item["id"].to_s.include?("[generic:"))
        end
        errors << "GENERIC_ORDINARY_COVERAGE_MISMATCH" unless ordinary_actual.map { |item| item["id"] }.sort == ordinary_ids.sort
        ordinary_by_id = ordinary_expected.to_h { |item| [item.fetch("id"), item] }
        ordinary_actual.each do |item|
          want = ordinary_by_id[item["id"]]
          next unless want
          expected_claim = if want["aggregate_fallback"] || want["id"].end_with?(":no_raise") || want["id"].include?(":call_precondition@")
                             want["claim"]
                           else
                             "requires -> #{want['claim']}"
                           end
          errors << "CLAIM_MISMATCH:#{want['id']}" unless item["claim"] == expected_claim
          errors << "OBLIGATION_SOURCE_MISMATCH:#{want['id']}" unless item["source_digest"] == report["policy_digest"]
          errors << "OBLIGATION_SCOPE_MISMATCH:#{want['id']}" unless
            item["scope"] == want["scope"] && item["requested_scope"] == want["requested_scope"]
          if want["aggregate_fallback"]
            errors << "OBLIGATION_UNKNOWN_FALLBACK_MISMATCH:#{want['id']}" unless
              item["status"] == "UNKNOWN" && item["backend"] == "none" && item["assurance"] == "unknown" &&
              item["basis"].nil? && item["artifact_digest"].nil? && item["evidence"].nil? &&
              Array(item["axioms"]).empty? && Array(item["assumptions"]).empty? &&
              Array(item["reason_codes"]).include?("ENTRY_DOMAIN_UNKNOWN")
          end
        end
        expected_original_refs = original_obligations.map do |item|
          item.is_a?(Hash) ? { "obligation_id" => item["id"], "artifact_digest" => item["artifact_digest"] } : nil
        end
        errors << "PROOF_REFERENCE_MISMATCH" unless report["proof_ref"] == expected_original_refs
        original_checked = original_obligations.reject { |item| item["status"] == "UNKNOWN" }.map { |item| item["id"] }.sort
        errors << "CHECKED_KEYS_MISMATCH" unless Array(report["checked_keys"]).sort == original_checked
        goal_material = {
          "targets" => ordinary_expected.map { |item| item.fetch("id").sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, "") } +
            generic_expected.map { |item| item.fetch("id").sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, "") },
          "goals" => ordinary_expected.map do |item|
            { "id" => item.fetch("id"), "claim" => expected_goal_claim(item) }
          end + generic_expected.map { |item| { "id" => item.fetch("id"), "claim" => item.fetch("claim") } }
        }
        goal_material["targets"] = goal_material["targets"].uniq.sort
        goal_material["goals"].sort_by! { |item| item.fetch("id") }
        expected_full_goal_digest = Digest::SHA256.hexdigest(JSON.generate(goal_material))
        errors << "GOAL_DIGEST_MISMATCH" unless report["goal_digest"] == expected_full_goal_digest
        return { valid: false, decision: "REJECTED", expected_targets: [], expected_obligations: [],
          checked_keys: [], errors: errors } unless errors.empty?

        ordinary_report = stringify(report)
        ordinary_report["obligations"] = Array(report["obligations"]).reject do |item|
          item.is_a?(Hash) && (item["scope"] == "generic service instantiation" || item["scope"] == "generic parametric" || item["id"].to_s.include?("[generic:"))
        end
        ordinary_report["policy_digest"] = expected.fetch(:digest)
        ordinary_report["obligations"].each { |item| item["source_digest"] = expected.fetch(:digest) }
        ordinary_report["expected_keys"] = ordinary_ids
        ordinary_report["checked_keys"] = ordinary_report["obligations"].reject { |item| item["status"] == "UNKNOWN" }.map { |item| item["id"] }
        ordinary_report["proof_ref"] = ordinary_report["obligations"].map do |item|
          { "obligation_id" => item["id"], "artifact_digest" => item["artifact_digest"] }
        end
        ordinary_goal = {
          "targets" => ordinary_expected.map do |item|
            item.fetch("id").sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, "")
          end.uniq.sort,
          "goals" => ordinary_expected.map do |item|
            { "id" => item.fetch("id"), "claim" => expected_goal_claim(item) }
          end.sort_by { |item| item.fetch("id") }
        }
        ordinary_report["goal_digest"] = Digest::SHA256.hexdigest(JSON.generate(ordinary_goal))
        report = ordinary_report
      end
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
        errors.concat(replay_full_k_source_artifacts(path, report, full_k, expected)) if require_full_k
      end
      effective_expected = if generic_present
                             ordinary_expected
                           else
                             ordinary_expected_for_report(report, expected)
                           end
      expected_ids = effective_expected.map { |o| o["id"] }
      expected_targets = expected[:generic_targets] || expected.fetch(:coverage_inventory).fetch('rows').select { |row| row['kind'] == 'method' }.map { |row| row['target'] }.uniq
      if report["schema"] == 3
        goal_material = {
          "targets" => effective_expected.map do |item|
            item.fetch("id").sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, "")
          end.uniq.sort,
          "goals" => effective_expected.map do |item|
            { "id" => item.fetch("id"), "claim" => expected_goal_claim(item) }
          end.sort_by { |item| item.fetch("id") }
        }
        expected_goal_digest = Digest::SHA256.hexdigest(JSON.generate(goal_material))
        errors << "GOAL_DIGEST_MISMATCH" unless report["goal_digest"] == expected_goal_digest
        expected_refs = Array(report["obligations"]).map do |item|
          item.is_a?(Hash) ? { "obligation_id" => item["id"], "artifact_digest" => item["artifact_digest"] } : nil
        end
        errors << "PROOF_REFERENCE_MISMATCH" unless report["proof_ref"] == expected_refs
      end
      targets = Array(report["target"]).map(&:to_s)
      errors << "TARGET_SET_MISMATCH" unless targets.sort == expected_targets.sort
      errors << "SOURCE_DIGEST_MISMATCH" unless report["policy_digest"] == expected[:digest]
      errors << "CHECKER_DIGEST_MISMATCH" if report.key?("checker_digest") && report["checker_digest"] != RubyVow::Core.checker_digest
      errors << "ENVIRONMENT_DIGEST_MISMATCH" if report.key?("environment_digest") && report["environment_digest"] != RubyVow::Core.environment_digest
      if report.key?("input_manifest")
        manifest = report["input_manifest"]
        expected_path = File.expand_path(path)
        main_digest = Digest::SHA256.file(expected_path).hexdigest
        main_inputs = Array(manifest).select do |item|
          item.is_a?(Hash) && File.expand_path(item["path"].to_s) == expected_path && item["digest"] == main_digest
        end
        good = manifest.is_a?(Array) && main_inputs.length == 1 && manifest.all? do |item|
          item.is_a?(Hash) && item["path"].is_a?(String) && item["digest"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
            File.file?(File.expand_path(item["path"])) && Digest::SHA256.file(File.expand_path(item["path"])).hexdigest == item["digest"]
        end
        errors << "INPUT_MANIFEST_MISMATCH" unless good
        rbs_inputs = Array(manifest).select { |item| item.is_a?(Hash) && item['path'].to_s.end_with?('.rbs') }
        if adjacent_rbs && File.file?(adjacent_rbs)
          expected_rbs_entries = rbs_inputs.select { |item| File.expand_path(item['path'].to_s) == File.expand_path(adjacent_rbs) }
          file_entries = Array(manifest).reject { |item| item.is_a?(Hash) && item['path'].to_s.start_with?('rubyvow:') }
          file_paths = file_entries.map { |item| item.is_a?(Hash) ? File.expand_path(item['path'].to_s) : nil }
          errors << "RBS_INPUT_MANIFEST_MISMATCH" unless expected_rbs_entries.length == 1 &&
            expected_rbs_entries.first['digest'] == Digest::SHA256.file(adjacent_rbs).hexdigest &&
            file_entries.last.equal?(expected_rbs_entries.first) && rbs_inputs.length == 1 &&
            file_paths == expected_rbs_input_paths
        elsif rbs_inputs.any?
          errors << "RBS_INPUT_MANIFEST_MISMATCH"
        end
      end
      obligations = report["obligations"]
      unless obligations.is_a?(Array)
        errors << "OBLIGATIONS_MISSING"
        obligations = []
      end
      actual_ids = obligations.map { |o| o["id"].to_s }
      errors << "OBLIGATION_DUPLICATE" unless actual_ids.uniq.length == actual_ids.length
      errors << "OBLIGATION_COVERAGE_MISMATCH" unless actual_ids.sort == expected_ids.sort
      expected_by_id = effective_expected.to_h { |o| [o["id"], o] }
      strict_schema3 = report["schema"] == 3
      replayed_refutations = []
      unsupported_refutations = []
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
        expected_basis = if o["scope"] == "generic service instantiation"
                           "conditional"
                         elsif %w[PROVED SMT_VALID].include?(o["status"])
                           "relative_to_tcb"
                         end
        errors << "OBLIGATION_BASIS_MISMATCH:#{want['id']}" if strict_schema3 && o["basis"] != expected_basis
        if want["aggregate_fallback"]
          errors << "OBLIGATION_UNKNOWN_FALLBACK_MISMATCH:#{want['id']}" unless
            o["status"] == "UNKNOWN" && o["backend"] == "none" && o["assurance"] == "unknown" &&
            o["basis"].nil? && o["artifact_digest"].nil? && o["evidence"].nil? &&
            Array(o["axioms"]).empty? && Array(o["assumptions"]).empty? &&
            Array(o["reason_codes"]).any?
          next
        end
        if want.fetch("id").end_with?(":no_raise")
          expected_no_raise = expected.fetch(:proof_models).dig(want.fetch("target"), "no_raise")
          expected_evidence = if expected_no_raise && expected_no_raise.fetch("evidence_mode") == "body_and_calls"
                                { "body" => expected_no_raise.fetch("body"), "calls" => expected_no_raise.fetch("calls") }
                              end
          errors << "NO_RAISE_REPLAY_MISMATCH:#{want['id']}" unless expected_no_raise &&
            o["status"] == expected_no_raise.fetch("status") &&
            o["scope"] == expected_no_raise.fetch("scope") &&
            o["requested_scope"] == expected_no_raise.fetch("scope") &&
            o["backend"] == expected_no_raise.fetch("backend") &&
            o["assurance"] == expected_no_raise.fetch("assurance") &&
            o["assumptions"] == expected_no_raise.fetch("assumptions") &&
            o["reason_codes"] == expected_no_raise.fetch("reason_codes") &&
            o["evidence"] == expected_evidence && o["counterexample"].nil? &&
            o["source_digest"] == expected.fetch(:digest) && o["spec_digest"] == expected_no_raise.fetch("spec_digest") &&
            o["artifact_digest"].nil? && Array(o["axioms"]).empty? && o["basis"].nil?
          next
        end
        if want.fetch("id").include?(":call_precondition@")
          exact_call = expected.fetch(:call_preconditions).find { |call| call.fetch("id") == want.fetch("id") }
          errors << "CALL_PRECONDITION_REPLAY_MISMATCH:#{want['id']}" unless exact_call &&
            %w[status backend assurance basis spec_digest artifact_digest evidence counterexample reason_codes axioms assumptions].all? do |key|
              JSON.parse(JSON.generate(o[key])) == JSON.parse(JSON.generate(exact_call[key]))
            end
          next
        end
        next if generic_present && (o["scope"] == "generic service instantiation" || o["scope"] == "generic parametric" || o["id"].to_s.include?("[generic:"))
        evidence = o["evidence"]
        if o["status"] == "REFUTED"
          proof_model = expected.fetch(:proof_models)[want["target"]]
          ordinal, proof_model = proof_model_for_obligation(proof_model, want.fetch("id"))
          replay = proof_model && independent_counterexample_valid?(proof_model, expected.fetch(:source), ordinal, o["counterexample"])
          if replay == :valid
            replayed_refutations << want["id"]
          elsif replay == :unsupported
            unsupported_refutations << want["id"]
          else
            errors << "COUNTEREXAMPLE_REPLAY_FAILED:#{want['id']}"
          end
        end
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
          begin
            ordinal, proof_model = proof_model_for_obligation(expected.fetch(:proof_models)[want["target"]], want.fetch("id"))
            independent_sources = %i[left right].map do |association|
              independent_proof_check_source(evidence["lean_source"], proof_model, ordinal,
                expected.fetch(:source), witness: evidence["witness"], precondition_association: association,
                proof_path: path)
            end.compact.uniq { |candidate| candidate.fetch("expected_type") }
            if independent_sources.empty?
              errors << "PROOF_EXPECTED_TYPE_UNSUPPORTED:#{want['id']}"
              next
            end
            independent = independent_sources.find { |candidate| candidate.fetch("witness_valid") }
            unless independent
              errors << "PROOF_ADMISSIBILITY_WITNESS_INVALID:#{want['id']}"
              next
            end
            proof_checks = []
            successful_check = nil
            independent_sources.each do |candidate|
              entry = [candidate, Verification::Lean.new.check(candidate.fetch("source"), timeout_seconds: lean_timeout || 90)]
              proof_checks << entry
              if entry.last[:valid]
                successful_check = entry
                break
              end
            end
            proof_check = successful_check ? successful_check.last : proof_checks.first.last
            errors << "PROOF_KERNEL_REPLAY_FAILED:#{want['id']}" unless successful_check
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
      valid = errors.empty?
      proven = valid && report["status"] == "PROVED" && obligations.length == expected_ids.length &&
        obligations.all? do |item|
          item.is_a?(Hash) && item["status"] == "PROVED" && item["backend"] == "lean" &&
            item["assurance"] == "kernel_checked" && item["assumptions"] == []
        end
      refuted = valid && report["status"] == "REFUTED" && !replayed_refutations.empty?
      generic_expected = generic_check ? Array(generic_check[:expected_obligations]).select { |item| item["scope"] == "generic service instantiation" } : []
      generic_expected += Array(parametric_check&.dig(:expected_obligations))
      generic_checked = generic_check ? Array(generic_check[:checked_keys]) & generic_expected.map { |item| item["id"] } : []
      generic_checked.concat(generic_specialized_expected.select { |item| item["status"] != "UNKNOWN" }.map { |item| item["id"] })
      generic_checked.concat(Array(parametric_check&.dig(:expected_obligations)).select { |item| item["status"] != "UNKNOWN" }.map { |item| item["id"] })
      decision = valid ? (service_present ? "UNKNOWN" : proven ? "PROVED" : refuted ? "REFUTED" : "UNKNOWN") : "REJECTED"
      { valid: valid, decision: decision,
        checked_keys: (derived_checked + generic_checked).uniq.sort, expected_targets: expected_targets,
        unresolved_counterexample_keys: unsupported_refutations,
        expected_obligations: expected[:obligations] + generic_expected + generic_specialized_expected,
        generic_service: generic_check, errors: errors + (generic_check ? Array(generic_check[:errors]) : []) }
    rescue StandardError => e
      { valid: false, expected_targets: [], expected_obligations: [], contracts: [], errors: ["INDEPENDENT_CHECKER_ERROR:#{e.message}"] }
    end

    def proof_model_for_obligation(model, obligation_id)
      return [0, nil] unless model.is_a?(Hash)
      if (match = obligation_id.match(/:ensures_on:(.+):(\d+)\z/))
        exception = match[1]
        ordinal = match[2].to_i
        rows = Array(model["exception_ensures"]).select { |name, _node| name.to_s == exception }
        selected = rows.fetch(ordinal - 1, nil)
        return [0, nil] unless selected
        parameter = Array(model["parameters"]).first
        placeholder = parameter && parameter["node"]
        placeholder ||= Prism.parse("0").value.statements.body.first
        declared_exceptions = Array(model["fails"]).flat_map { |text| text.split(",").map(&:strip) }
        [ordinal, model.merge("ensures" => rows.map(&:last), "body" => placeholder,
          "replay_kind" => "exception", "exception_exit" => exception,
          "exception_body" => model.fetch("body"), "declared_exceptions" => declared_exceptions)]
      elsif (match = obligation_id.match(/:ensures:(\d+)\z/))
        [match[1].to_i, model.merge("replay_kind" => "normal")]
      else
        [0, nil]
      end
    rescue IndexError, KeyError
      [0, nil]
    end

    def direct_declared_exception_exit?(body, exception, declared, source)
      return false unless body.is_a?(Prism::CallNode) && %i[raise fail].include?(body.name) && body.block.nil?
      args = Array(body.arguments&.arguments)
      return false unless args.length == 1 && args.first.is_a?(Prism::ConstantReadNode)
      args.first.location.slice.strip == exception && Array(declared) == [exception]
    rescue StandardError
      false
    end

    def expected_goal_claim(item)
      return item.fetch("claim") if item["aggregate_fallback"] || item.fetch("id").include?(":ensures_on:") ||
        item.fetch("id").end_with?(":no_raise") || item.fetch("id").include?(":call_precondition@")
      "requires -> #{item.fetch('claim')}"
    end

    def no_raise_source_analysis(statements, parameters, body_supported: true)
      executable = Array(statements).reject do |statement|
        statement.type == :call_node && %i[pure requires ensures fails ensures_on no_raise decreases ensures_commit ensures_rollback].include?(statement.name)
      end
      parameter_names = Array(parameters).map { |item| item.fetch("name") }
      allowed = %w[+ - * == != < <= > >= && || ! -@]
      calls = []
      visit = lambda do |node|
        return unless node.respond_to?(:type)
        parameter_read = node.type == :call_node && node.receiver.nil? && node.arguments.nil? && parameter_names.include?(node.name.to_s)
        if node.type == :call_node && !parameter_read && !allowed.include?(node.name.to_s)
          calls << node.name.to_s
        end
        node.compact_child_nodes.each { |child| visit.call(child) } if node.respond_to?(:compact_child_nodes)
      end
      executable.each { |statement| visit.call(statement) }
      supported = body_supported && calls.empty?
      { "scope" => supported ? "primitive IR" : "source", "calls" => calls,
        "status" => supported ? "CONDITIONAL" : "UNKNOWN",
        "backend" => body_supported ? "lean" : "none",
        "assurance" => supported ? "finite_expression_tcb" : "unknown",
        "assumptions" => supported ? ["source lowers to the total primitive integer/Bool expression kernel"] : [],
        "reason_codes" => supported ? ["NO_RAISE_TRANSLATION_TCB"] : [body_supported ? "NO_RAISE_CALL_UNPROVEN" : "NO_RAISE_UNSUPPORTED"],
        "evidence_mode" => body_supported ? "body_and_calls" : "none" }
    end

    def ordinary_expected_for_report(report, expected)
      rows = expected.fetch(:obligations).reject { |item| item["scope"] == "generic parametric" }.map(&:dup)
      rows.group_by { |item| item.fetch("target") }.each do |target, source_rows|
        fallback_id = "#{target}:verification"
        fallback = Array(report["obligations"]).find { |item| item.is_a?(Hash) && item["id"] == fallback_id }
        actual_target_ids = Array(report["obligations"]).select do |item|
          item.is_a?(Hash) && item["id"].to_s.start_with?("#{target}:") &&
            item["scope"] != "generic service instantiation" && item["scope"] != "generic parametric" &&
            !item["id"].to_s.end_with?(":no_raise") && !item["id"].to_s.include?(":call_precondition@")
        end.map { |item| item["id"] }
        proof_model = expected.fetch(:proof_models)[target]
        if fallback && fallback["status"] == "UNKNOWN" && source_rows.any? &&
           Array(proof_model && proof_model["ensures"]).any? && actual_target_ids == [fallback_id]
          rows.reject! do |item|
            item.fetch("target") == target && !item.fetch("id").end_with?(":no_raise") && !item.fetch("id").include?(":call_precondition@")
          end
          rows << { "target" => target, "id" => fallback_id, "claim" => "all declared ensures hold",
            "scope" => "ir", "requested_scope" => "ir", "dependency_ids" => [], "aggregate_fallback" => true }
        end
      end
      rows
    end

    def verify_generic_parametric_rows(report, expected, lean_timeout)
      rows = Array(report["obligations"]).select do |item|
        item.is_a?(Hash) && item["scope"] == "generic parametric"
      end
      generic_targets = Array(expected[:generic_targets])
      derived = []
      generic_targets.each do |target|
        parameters = Array(expected.fetch(:generic_parameters)[target])
        model = expected.fetch(:proof_models)[target]
        next unless parameters.any? && model
        next unless parameters.all? { |parameter| parameter["constraint"].nil? }
        type_name = parameters.length == 1 ? parameters.first["name"].to_s : nil
        projected_name = model["body"]&.then do |body|
          if body.is_a?(Prism::LocalVariableReadNode)
            body.name.to_s
          elsif body.is_a?(Prism::CallNode) && body.receiver.nil? && body.arguments.nil? &&
              body.opening_loc.nil? && body.block.nil?
            body.name.to_s
          end
        end
        method_parameters = Array(model["parameters"])
        clauses_supported = parameters.length == 1 && parameters.first["constraint"].nil? &&
          !method_parameters.empty? && method_parameters.all? { |item| item["type"] == type_name } &&
          model["return_type"] == type_name && model["pure"] && model["body_statement_count"] == 1 && projected_name &&
          Array(model["requires"]).all? { |node| node.type == :true_node } &&
          !Array(model["ensures"]).empty? && Array(model["ensures"]).all? do |node|
            prism_projection_postcondition?(node, projected_name)
          end
        if clauses_supported
          Array(model["ensures"]).each_with_index do |_node, index|
            derived << { "id" => "#{target}:ensures:#{index + 1}[parametric]",
              "claim" => "for all #{type_name}, result == #{projected_name}", "target" => target,
              "status" => "PROVED", "type_name" => type_name, "projected_name" => projected_name,
              "parameters" => method_parameters, "model" => model }
          end
        else
          type_label = parameters.first&.fetch("name", nil)
          suffix = type_label ? "[#{type_label}]" : ""
          derived << { "id" => "#{target}#{suffix}:generic_parametric",
            "claim" => "generic projection is valid for every type and input", "target" => target,
            "status" => "UNKNOWN", "model" => model }
        end
      end
      return generic_parametric_failure("GENERIC_PARAMETRIC_COVERAGE_MISMATCH") unless rows.map { |item| item["id"] }.sort == derived.map { |item| item["id"] }.sort

      derived.each do |want|
        item = rows.find { |candidate| candidate["id"] == want["id"] }
        return generic_parametric_failure("GENERIC_PARAMETRIC_CLAIM_MISMATCH:#{want['id']}") unless
          item["claim"] == want["claim"] && item["scope"] == "generic parametric" &&
          item["requested_scope"] == "generic parametric" && item["source_digest"] == report["policy_digest"] &&
          Array(item["dependency_ids"]).empty?
        if want["status"] == "UNKNOWN"
          return generic_parametric_failure("GENERIC_PARAMETRIC_UNSUPPORTED_PROMOTED:#{want['id']}") unless
            item["status"] == "UNKNOWN" && item["backend"] == "none" && item["assurance"] == "unknown" &&
            item["basis"].nil? && item["artifact_digest"].nil? && item["evidence"].nil? &&
            Array(item["axioms"]).empty? && Array(item["assumptions"]).empty? &&
            Array(item["reason_codes"]).any? { |code| code.to_s.start_with?("GENERIC_PARAMETRIC_") }
          want["status"] = "UNKNOWN"
          next
        end
        return generic_parametric_failure("GENERIC_PARAMETRIC_STATUS_INVALID:#{want['id']}") unless
          item["status"] == "PROVED" && item["backend"] == "lean" && item["assurance"] == "kernel_checked" &&
          item["basis"] == "relative_to_tcb" && Array(item["assumptions"]).empty?
        evidence = item["evidence"]
        source = evidence.is_a?(Hash) ? evidence["lean_source"] : nil
        return generic_parametric_failure("GENERIC_PARAMETRIC_ARTIFACT_INVALID:#{want['id']}") unless
          source.is_a?(String) && item["artifact_digest"] == Digest::SHA256.hexdigest(source.b)
        names = want.fetch("parameters").map { |parameter| parameter.fetch("name") }
        return generic_parametric_failure("GENERIC_PARAMETRIC_BINDER_UNSUPPORTED:#{want['id']}") unless
          names.all? { |name| name.match?(/\A[a-z_]\w*\z/) }
        binders = names.map { |name| "(#{name} : α)" }.join(" ")
        expected_source = "universe u\n" + (1..Array(want.fetch("model").fetch("ensures")).length).map do |index|
          "theorem rubyvow_generic_post_#{index} {α : Type u} #{binders} (hpre : True) : #{want.fetch('projected_name')} = #{want.fetch('projected_name')} := by rfl"
        end.join("\n") + "\n"
        return generic_parametric_failure("GENERIC_PARAMETRIC_THEOREM_MISMATCH:#{want['id']}") unless source == expected_source
        return generic_parametric_failure("GENERIC_PARAMETRIC_EVIDENCE_MISMATCH:#{want['id']}") unless
          evidence["projection"] == want.fetch("projected_name") && evidence["type_variable"] == want.fetch("type_name") &&
          evidence["postcondition"] == Array(want.fetch("model").fetch("ensure_claims"))[want.fetch("id").split(":ensures:", 2).last.to_i - 1]
        checked = Verification::Lean.new.check(expected_source, timeout_seconds: lean_timeout || 90)
        return generic_parametric_failure("GENERIC_PARAMETRIC_KERNEL_REPLAY_FAILED:#{want['id']}") unless checked[:valid]
        return generic_parametric_failure("GENERIC_PARAMETRIC_AXIOMS_MISMATCH:#{want['id']}") unless
          Array(item["axioms"]) == Array(checked[:used_axioms])
        want["status"] = "PROVED"
      end
      { valid: true, expected_obligations: derived }
    rescue StandardError => error
      generic_parametric_failure("GENERIC_PARAMETRIC_REPLAY_FAILED:#{error.class}")
    end

    def prism_projection_postcondition?(node, projected_name)
      return false unless node.is_a?(Prism::CallNode) && node.name == :== && node.receiver && node.arguments&.arguments&.length == 1 && node.block.nil?
      left = node.receiver
      right = node.arguments.arguments.first
      left_name = left.is_a?(Prism::LocalVariableReadNode) ? left.name.to_s :
        (left.is_a?(Prism::CallNode) && left.receiver.nil? && left.arguments.nil? && left.opening_loc.nil? ? left.name.to_s : nil)
      right_name = right.is_a?(Prism::LocalVariableReadNode) ? right.name.to_s :
        (right.is_a?(Prism::CallNode) && right.receiver.nil? && right.arguments.nil? && right.opening_loc.nil? ? right.name.to_s : nil)
      (left_name == "result" && right_name == projected_name) || (right_name == "result" && left_name == projected_name)
    end

    def generic_parametric_failure(code)
      { valid: false, expected_obligations: [], errors: [code] }
    end

    def verify_generic_specialized_rows(path, report, expected, lean_timeout, service_expected = [])
      source = expected.fetch(:source)
      manifest_path = File.expand_path(path).sub(/\.(?:rbv|rbvs)\z/, ".services.json")
      bindings = if File.file?(manifest_path)
                   parsed = JSON.parse(File.binread(manifest_path), allow_duplicate_key: false)
                   parsed.is_a?(Hash) && parsed["bindings"].is_a?(Array) ? parsed["bindings"] : []
                 else
                   []
                 end
      model_by_target = expected.fetch(:proof_models)
      parameters_by_target = expected.fetch(:generic_parameters) || {}
      derived = []
      bindings.each do |binding|
        next unless binding.is_a?(Hash)
        target = binding["method_target"]
        variable = binding["type_parameter"]
        concrete = binding["type"]
        model = model_by_target[target]
        generic_parameter = Array(parameters_by_target[target]).find { |item| item["name"] == variable }
        next unless model && generic_parameter && concrete.is_a?(String)
        service_prefix = "#{target}[#{concrete}]:"
        conditional_binding = service_expected.any? do |item|
          item["id"].to_s.start_with?(service_prefix) && item["status"] == "CONDITIONAL"
        end
        next unless conditional_binding
        model.fetch("ensures").each_with_index do |_expression, index|
          claim = model.fetch("ensure_claims").fetch(index)
          derived << { "id" => "#{target}[#{concrete}]:ensures:#{index + 1}[generic:#{concrete}]",
            "claim" => "#{variable}=#{concrete}: requires -> #{claim}", "model" => model,
            "target" => target, "variable" => variable, "concrete" => concrete, "ordinal" => index + 1 }
        end
      end
      actual = Array(report["obligations"]).select { |item| item.is_a?(Hash) && item["id"].to_s.include?("[generic:") }
      derived_targets = derived.map { |item| [item.fetch("target"), item.fetch("variable"), item.fetch("concrete")] }.uniq
      derived_targets.each do |target, variable, concrete|
        fallback_id = "#{target}[#{concrete}]:verification[generic:#{concrete}]"
        fallback = actual.find { |item| item["id"] == fallback_id }
        target_rows = actual.select { |item| item["id"].to_s.start_with?("#{target}[#{concrete}]") }
        expected_ensure_ids = derived.select { |item| item["id"].start_with?("#{target}[#{concrete}]:ensures:") }.map { |item| item["id"] }
        if fallback && target_rows.map { |item| item["id"] } == [fallback_id] && expected_ensure_ids.any?
          derived.reject! { |item| expected_ensure_ids.include?(item["id"]) }
          derived << { "id" => fallback_id, "claim" => "#{variable}=#{concrete}: all declared ensures hold",
            "status" => "UNKNOWN", "fallback" => true, "target" => target }
        end
      end
      expected_ids = derived.map { |item| item.fetch("id") }.sort
      return generic_specialized_failure("GENERIC_METHOD_OBLIGATION_COVERAGE") unless actual.map { |item| item["id"] }.sort == expected_ids

      derived.each do |want|
        item = actual.find { |row| row["id"] == want["id"] }
        return generic_specialized_failure("GENERIC_METHOD_CLAIM_MISMATCH:#{want['id']}") unless
          item["claim"] == want["claim"] && item["scope"] == "ir" && item["requested_scope"] == "ir" &&
          item["source_digest"] == report["policy_digest"] && Array(item["dependency_ids"]).empty?
        if want["fallback"]
          return generic_specialized_failure("GENERIC_METHOD_FALLBACK_PROMOTED:#{want['id']}") unless
            item["status"] == "UNKNOWN" && item["backend"] == "none" && item["assurance"] == "unknown" &&
            item["basis"].nil? && item["artifact_digest"].nil? && item["evidence"].nil? &&
            Array(item["axioms"]).empty? && Array(item["assumptions"]).empty? &&
            Array(item["reason_codes"]).any?
          want["status"] = "UNKNOWN"
          next
        end
        return generic_specialized_failure("GENERIC_METHOD_STATUS_INVALID:#{want['id']}") unless
          %w[UNKNOWN PROVED SMT_VALID REFUTED].include?(item["status"])
        expected_backend = report["verification_backend"] == "lean" ? "lean" : "smt"
        expected_assurance = if item["status"] == "PROVED"
                               "kernel_checked"
                             elsif item["status"] == "SMT_VALID"
                               report["verification_backend"] == "smt" ? "solver_validated" : "solver_validated_with_lean_model_proof"
                             else
                               "unknown"
                             end
        if item["status"] == "REFUTED"
          return generic_specialized_failure("GENERIC_METHOD_STATUS_BINDING_MISMATCH:#{want['id']}") unless
            item["assurance"] == "independently_replayed_counterexample" && item["basis"].nil? && %w[z3 cruby].include?(item["backend"])
          refutation_model = Marshal.load(Marshal.dump(want.fetch("model")))
          refutation_model["parameters"].each do |parameter|
            parameter["type"] = parameter.fetch("type").gsub(/\b#{Regexp.escape(want.fetch('variable'))}\b/, want.fetch("concrete"))
          end
          refutation = independent_counterexample_valid?(refutation_model, source, want.fetch("ordinal"), item["counterexample"])
          return generic_specialized_failure("GENERIC_METHOD_COUNTEREXAMPLE_REPLAY_FAILED:#{want['id']}") unless refutation == :valid
          want["status"] = "REFUTED"
          next
        elsif item["status"] == "PROVED"
          return generic_specialized_failure("GENERIC_METHOD_STATUS_BINDING_MISMATCH:#{want['id']}") unless
            report["verification_backend"] == "lean" && item["backend"] == expected_backend &&
            item["assurance"] == expected_assurance && item["basis"] == "relative_to_tcb"
        elsif item["status"] == "SMT_VALID"
          return generic_specialized_failure("GENERIC_METHOD_STATUS_BINDING_MISMATCH:#{want['id']}") unless
            item["backend"] == "smt" && item["assurance"] == expected_assurance && item["basis"] == "relative_to_tcb"
        else
          return generic_specialized_failure("GENERIC_METHOD_STATUS_BINDING_MISMATCH:#{want['id']}") unless
            item["assurance"] == "unknown" && item["basis"].nil? && %w[none smt lean z3].include?(item["backend"])
        end
        unless %w[PROVED SMT_VALID].include?(item["status"])
          return generic_specialized_failure("GENERIC_METHOD_UNKNOWN_HAS_ARTIFACT:#{want['id']}") if
            item["artifact_digest"] || item.dig("evidence", "lean_source")
          want["status"] = item["status"]
          next
        end
        unless want["concrete"] == "Integer"
          return generic_specialized_failure("GENERIC_METHOD_PROOF_UNSUPPORTED_TYPE:#{want['id']}")
        end
        evidence = item["evidence"]
        proof_source = evidence.is_a?(Hash) ? evidence["lean_source"] : nil
        return generic_specialized_failure("GENERIC_METHOD_PROOF_MISSING:#{want['id']}") unless
          proof_source.is_a?(String) && item["artifact_digest"] == Digest::SHA256.hexdigest(proof_source.b)
        specialized_model = Marshal.load(Marshal.dump(want.fetch("model")))
        specialized_model["parameters"].each do |parameter|
          parameter["type"] = parameter.fetch("type").gsub(/\b#{Regexp.escape(want.fetch('variable'))}\b/, want.fetch("concrete"))
        end
        specialized_model["return_type"] = specialized_model.fetch("return_type").to_s.gsub(
          /\b#{Regexp.escape(want.fetch('variable'))}\b/, want.fetch("concrete"))
        candidates = %i[left right].map do |association|
          independent_proof_check_source(proof_source, specialized_model, want.fetch("ordinal"), source,
            witness: evidence["witness"], precondition_association: association, proof_path: path)
        end.compact.uniq { |candidate| candidate.fetch("expected_type") }
        return generic_specialized_failure("GENERIC_METHOD_EXPECTED_TYPE_UNSUPPORTED:#{want['id']}") if candidates.empty?
        selected = candidates.find { |candidate| candidate.fetch("witness_valid") }
        return generic_specialized_failure("GENERIC_METHOD_WITNESS_INVALID:#{want['id']}") unless selected
        checks = candidates.map do |candidate|
          [candidate, Verification::Lean.new.check(candidate.fetch("source"), timeout_seconds: lean_timeout || 90)]
        end
        successful = checks.find { |_candidate, checked| checked[:valid] }
        return generic_specialized_failure("GENERIC_METHOD_KERNEL_REPLAY_FAILED:#{want['id']}") unless successful
        return generic_specialized_failure("GENERIC_METHOD_AXIOMS_MISMATCH:#{want['id']}") unless
          item["axioms"] == successful.last[:used_axioms]
        return generic_specialized_failure("GENERIC_METHOD_ASSUMPTIONS_PRESENT:#{want['id']}") unless Array(item["assumptions"]).empty?
        want["status"] = item["status"]
      end
      { valid: true, expected_obligations: derived }
    rescue JSON::ParserError, KeyError, TypeError, ArgumentError, StandardError => error
      generic_specialized_failure("GENERIC_METHOD_REPLAY_FAILED:#{error.class}")
    end

    def generic_specialized_failure(code)
      { valid: false, expected_obligations: [], errors: [code] }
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

    # A Full-K report is only a claim until the isolated checker reconstructs
    # its proof and translation from the current source bytes. FullKProof
    # reparses source and generated Ruby with Prism and validates the exact
    # source/output node certificate through PrismBridge. Compare that replay
    # to both the proof object and the emitted-byte rows carried by the report.
    def replay_full_k_source_artifacts(path, report, supplied_proof, expected_source)
      bytes = File.binread(path)
      checks = report['translation_checks']
      supplied_methods = supplied_proof.is_a?(Hash) ? Array(supplied_proof['methods'] || supplied_proof[:methods]) : []
      return ['FULL_K_TRANSLATION_COVERAGE_MISMATCH'] unless checks.is_a?(Array) &&
        checks.length == supplied_methods.length && checks.all? { |item| item.is_a?(Hash) } &&
        supplied_methods.all? { |item| item.is_a?(Hash) }
      targets = checks.map { |item| item['target'] }
      return ['FULL_K_TRANSLATION_COVERAGE_MISMATCH'] unless targets.all? { |item| item.is_a?(String) && !item.empty? } &&
        targets.uniq.length == targets.length && targets.sort == supplied_methods.map { |item| item['target'] || item[:target] }.sort

      proof_by_target = supplied_methods.to_h { |item| [(item['target'] || item[:target]), stringify(item)] }
      checks.each do |check|
        target = check.fetch('target')
        proof = proof_by_target[target]
        obligations = check['obligations']
        return ['FULL_K_TRANSLATION_PROOF_BINDING_MISMATCH'] unless proof &&
          proof['status'] == 'PROVED' && proof['bridge_status'] == 'KERNEL_CHECKED' &&
          check['status'] == 'PROVED' && check['full_k_proof_digest'] == proof['proof_digest'] &&
          check['bridge_status'] == 'KERNEL_CHECKED' && obligations.is_a?(Array) && obligations.length == 1

        obligation = obligations.first
        return ['FULL_K_TRANSLATION_PROOF_BINDING_MISMATCH'] unless
          obligation.is_a?(Hash) && obligation['id'] == "#{target}:k_correspondence"
        evidence = obligation.is_a?(Hash) ? obligation['evidence'] : nil
        return ['FULL_K_TRANSLATION_EVIDENCE_MISSING'] unless evidence.is_a?(Hash)
        source_rubyv = evidence['source_rubyv']
        source_ruby = evidence['translation_source_ruby']
        emitted_ruby = evidence['emitted_ruby']
        source_tree = evidence['source_k_tree']
        ir_tree = evidence['reparsed_ir_tree']
        target_metadata = evidence['emitted_target']
        rows = evidence['translation_node_certificate']
        coverage = evidence['translation_coverage_certificate']
        return ['FULL_K_TRANSLATION_BYTES_MISMATCH'] unless source_rubyv.is_a?(String) &&
          source_rubyv.b == bytes && evidence['source_rubyv_digest'] == expected_source.fetch(:digest) &&
          source_ruby.is_a?(String) && evidence['translation_source_ruby_digest'] == Digest::SHA256.hexdigest(source_ruby.b) &&
          emitted_ruby.is_a?(String) && evidence['emitted_ruby_digest'] == Digest::SHA256.hexdigest(emitted_ruby.b) &&
          evidence['reparsed_artifact_digest'] == evidence['emitted_ruby_digest'] && evidence['emitted_ruby_reparsed'] == true &&
          evidence['source_k_ast_digest'] == Digest::SHA256.hexdigest(JSON.generate(source_tree)) &&
          evidence['reparsed_ir_digest'] == Digest::SHA256.hexdigest(JSON.generate(ir_tree)) &&
          proof['emitted_ruby_digest'] == evidence['emitted_ruby_digest'] &&
          proof['source_k_digest'] == evidence['source_k_ast_digest'] && proof['ir_digest'] == evidence['reparsed_ir_digest']
        return ['FULL_K_TRANSLATION_EVIDENCE_MISSING'] unless target_metadata.is_a?(Hash) && rows.is_a?(Array) &&
          coverage.is_a?(Hash) && evidence['translation_coverage_certificate_digest'] ==
            Digest::SHA256.hexdigest(JSON.generate(coverage)) &&
          evidence['translation_node_certificate_digest'] == Digest::SHA256.hexdigest(JSON.generate(rows))

        target_name = [target_metadata['class_name'] || target_metadata[:class_name],
          target_metadata['method_name'] || target_metadata[:method_name]].join('.')
        return ['FULL_K_TRANSLATION_PROOF_BINDING_MISMATCH'] unless target_name == target

        record_declarations = evidence['record_declarations'] || {}
        declared_exceptions = evidence['declared_exceptions'] || []
        parameter_types = evidence['parameter_types'] || {}
        begin
          Verification::PrismBridge.validate_record_runtime!(source_ruby, emitted_ruby, record_declarations)
          Verification::PrismBridge.validate_exception_runtime!(source_ruby, emitted_ruby, declared_exceptions)
          source_body, source_parameters, source_context_node, _source_receiver, source_kind =
            Verification::PrismBridge.selected_body(source_ruby, target_metadata)
          output_body, output_parameters, output_context_node, _output_receiver, output_kind =
            Verification::PrismBridge.selected_body(emitted_ruby, target_metadata)
          expected_parameter_kind = target_metadata['parameter_kind'] || target_metadata[:parameter_kind]
          return ['FULL_K_TRANSLATION_TARGET_MISMATCH'] unless source_parameters == output_parameters &&
            source_kind == output_kind && (expected_parameter_kind.nil? || source_kind == expected_parameter_kind) &&
            source_parameters == Array(target_metadata['parameters'] || target_metadata[:parameters]).map(&:to_s)
          source_context = Verification::PrismBridge.normalization_context(source_context_node, source_ruby,
            record_declarations: record_declarations, declared_exceptions: declared_exceptions,
            parameter_types: parameter_types)
          output_context = Verification::PrismBridge.normalization_context(output_context_node, emitted_ruby,
            record_declarations: record_declarations, declared_exceptions: declared_exceptions,
            parameter_types: parameter_types, reserved_local_names: source_context[:used_local_names])
          source_view = Verification::PrismBridge.normalize_prism_body(source_body,
            context: source_context, terminal: true)
          output_view = Verification::PrismBridge.normalize_prism_body(output_body,
            context: output_context, terminal: true)
          normalized_rows = Verification::PrismBridge.normalize_rows(rows)
          source_rows = Verification::PrismBridge.rows_for_view(source_view)
          output_rows = Verification::PrismBridge.rows_for_view(output_view)
          expected_coverage = Verification::PrismBridge.coverage_certificate_for(
            source_ruby: source_ruby, emitted_ruby: emitted_ruby, target: target_metadata,
            rows: source_rows, source_rubyv: source_rubyv, record_declarations: record_declarations,
            declared_exceptions: declared_exceptions, parameter_types: parameter_types)
        rescue StandardError
          return ['FULL_K_TRANSLATION_AST_REPLAY_FAILED']
        end
        return ['FULL_K_TRANSLATION_BRIDGE_REJECTED'] unless normalized_rows == source_rows &&
          normalized_rows == output_rows && canonical_replay_value(stringify(coverage)) ==
            canonical_replay_value(stringify(expected_coverage))
      end

      replay = Verification::FullKProof.prove(path)
      unless replay[:status] == 'PROVED' && replay[:complete] == true && replay[:promotion_eligible] == false
        replay_codes = Array(replay[:errors]).filter_map do |item|
          code = item[:code] || item['code'] if item.is_a?(Hash)
          code if code.is_a?(String) && code.match?(/\A[A-Z0-9_]+\z/)
        end
        return ['FULL_K_PROOF_REPLAY_FAILED', "FULL_K_REPLAY_STATUS_#{replay[:status]}", *replay_codes]
      end
      return ['FULL_K_PROOF_REPLAY_MISMATCH'] unless
        canonical_replay_value(full_k_replay_value(supplied_proof)) == canonical_replay_value(full_k_replay_value(replay))

      []
    rescue StandardError => error
      ['FULL_K_PROOF_REPLAY_FAILED', "FULL_K_REPLAY_ERROR_#{error.class.name.to_s.gsub(/[^A-Za-z0-9]/, '_')}"]
    end

    def canonical_replay_value(value)
      case value
      when Hash
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_replay_value(value.fetch(key))] }
      when Array
        value.map { |item| canonical_replay_value(item) }
      else
        value
      end
    end

    def full_k_replay_value(value)
      clone = stringify(value)
      return clone unless clone.is_a?(Hash)
      strip_local_budget = lambda do |environment|
        next unless environment.is_a?(Hash)
        environment.delete('seconds')
        environment.delete('source')
      end
      strip_local_budget.call(clone['proof_environment'])
      Array(clone['methods']).each do |method|
        strip_local_budget.call(method['proof_environment']) if method.is_a?(Hash)
      end
      clone
    end

    def slice(source, location)
      source.byteslice(location.start_offset...location.end_offset).to_s.strip
    end
  end
end
