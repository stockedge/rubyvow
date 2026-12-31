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

    def verify_isolated(path, report, timeout_seconds: nil)
      lean_timeout = configured_lean_timeout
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
        STDOUT.write(JSON.generate(RubyVow::EvidenceChecker.verify(ARGV.fetch(0), input)))
      RUBY
      child_env = { "RUBYOPT" => nil, "RUBYLIB" => nil }
      child_env["RUBYVOW_LEAN_TIMEOUT_SECONDS"] = lean_timeout.to_s if lean_timeout
      result = RubyVow::Verification::ProcessRunner.run(
        [RbConfig.ruby, "-I", lib_root, "-e", script, File.expand_path(path)],
        input: JSON.generate(stringify(report)), timeout_seconds: outer_timeout,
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
      { source: source, digest: Digest::SHA256.hexdigest(source), obligations: found, contracts: contracts, bodies: bodies }
    end

    # A small independent exit inventory for fault injection. It operates on
    # Prism nodes before producer lowering, so deleting an early return or
    # raise from a producer view cannot silently shrink the obligation set.
    # This inventory is intentionally not used to claim method correctness:
    # unsupported control-flow shapes remain outside the current proof gate.
    def expected_exit_inventory(source)
      source = source.dup.force_encoding(Encoding::UTF_8)
      raise "SOURCE_ENCODING" unless source.valid_encoding?
      parsed = Prism.parse(source)
      exits = []
      walk = lambda do |node, target|
        return unless node.respond_to?(:type)
        if %i[return_node].include?(node.type)
          exits << { "key" => "#{target}:return@#{node.location.start_offset}", "kind" => "return" }
        elsif node.type == :call_node && node.name == :raise
          exits << { "key" => "#{target}:raise@#{node.location.start_offset}", "kind" => "raise" }
        end
        node.compact_child_nodes.each { |child| walk.call(child, target) } if node.respond_to?(:compact_child_nodes)
      end
      visit = lambda do |node, namespace|
        return unless node.respond_to?(:type)
        if node.type == :class_node
          name = slice(source, node.constant_path.location)
          visit.call(node.body, namespace.empty? ? name : "#{namespace}::#{name}")
        elsif %i[def_node].include?(node.type)
          target = [namespace, "#", node.name].join
          walk.call(node.body, target)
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

    def verify(path, report)
      lean_timeout = configured_lean_timeout
      raise ArgumentError, "invalid Lean timeout configuration" if lean_timeout == :invalid
      expected = expected_from_source(path)
      errors = []
      expected_ids = expected[:obligations].map { |o| o["id"] }
      expected_targets = expected[:obligations].map { |o| o["target"] }.uniq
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
        if %w[PROVED SMT_VALID].include?(o["status"]) || lean_source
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

    def slice(source, location)
      source.byteslice(location.start_offset...location.end_offset).to_s.strip
    end
  end
end
