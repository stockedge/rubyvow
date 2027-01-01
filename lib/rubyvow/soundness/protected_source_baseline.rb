# frozen_string_literal: true

require "digest"
require "json"
require "pathname"
require "prism"
require_relative "protected_receipt"

module RubyVow
  module Soundness
    # Scope is derived from the trusted pre-change checkout. Candidate data
    # never supplies this policy or the baseline target inventory.
    module ProtectedSourceBaseline
      module_function

      SCHEMA = 1
      APPROVED_EXCLUSIONS = [].freeze
      COMMIT = /\A[0-9a-f]{40}\z/.freeze
      DIGEST = /\A[0-9a-f]{64}\z/.freeze

      def compare(trusted_root:, candidate_root:, trusted_commit:, candidate_commit:,
                  trusted_inventory:, trusted_inventory_digest:, candidate_inventory:, candidate_inventory_digest:)
        trusted_root = File.realpath(trusted_root)
        candidate_root = File.realpath(candidate_root)
        raise ArgumentError, "trusted and candidate checkout must differ" if trusted_root == candidate_root
        raise ArgumentError, "trusted commit pin is invalid" unless trusted_commit.to_s.match?(COMMIT)
        raise ArgumentError, "candidate commit pin is invalid" unless candidate_commit.to_s.match?(COMMIT)
        raise ArgumentError, "trusted inventory pin is invalid" unless trusted_inventory_digest.to_s.match?(DIGEST)
        raise ArgumentError, "candidate inventory pin is invalid" unless candidate_inventory_digest.to_s.match?(DIGEST)

        trusted_files = normalize_inventory(trusted_inventory, trusted_root)
        candidate_files = normalize_inventory(candidate_inventory, candidate_root)
        trusted_digest = inventory_digest(trusted_files)
        candidate_digest = inventory_digest(candidate_files)
        raise ArgumentError, "trusted inventory pin mismatch" unless trusted_digest == trusted_inventory_digest
        raise ArgumentError, "candidate inventory pin mismatch" unless candidate_digest == candidate_inventory_digest

        trusted_scope = scope_for(trusted_root, trusted_files)
        candidate_scope = scope_for(candidate_root, candidate_files)
        exclusions = normalize_exclusions(APPROVED_EXCLUSIONS)
        policy_digest = Digest::SHA256.hexdigest(ProtectedReceipt.canonical_json(exclusions))
        missing_targets = []
        added_targets = []
        changed_signatures = []
        changed_policies = []
        dropped_clauses = []
        added_clauses = []
        dropped_exits = []
        added_exits = []
        dropped_calls = []
        added_calls = []
        used_exclusions = []

        trusted_scope.each do |baseline|
          candidate = candidate_scope.find do |item|
            item.fetch("path") == baseline.fetch("path") && item.fetch("target") == baseline.fetch("target")
          end
          unless candidate
            exclusion = exclusions.find do |item|
              item.fetch("path") == baseline.fetch("path") && item.fetch("target") == baseline.fetch("target")
            end
            if exclusion
              used_exclusions << exclusion
            else
              missing_targets << baseline.slice("path", "target")
            end
            next
          end

          unless candidate.fetch("signature") == baseline.fetch("signature")
            changed_signatures << baseline.slice("path", "target")
          end
          dropped_clauses.concat(missing_records(baseline.fetch("clauses"), candidate.fetch("clauses"), baseline))
          missing_exits, extra_exits = path_record_diff(baseline.fetch("exits"), candidate.fetch("exits"), baseline)
          dropped_exits.concat(missing_exits)
          added_exits.concat(extra_exits)
          missing_calls, extra_call_edges = path_record_diff(baseline.fetch("calls"), candidate.fetch("calls"), baseline)
          dropped_calls.concat(missing_calls)
          added_calls.concat(extra_call_edges)
          added_clauses.concat(extra_records(baseline.fetch("clauses"), candidate.fetch("clauses"), baseline))
          changed_policies << baseline.slice("path", "target").merge(
            "trusted" => baseline.fetch("policy"), "candidate" => candidate.fetch("policy")) unless
            candidate.fetch("policy") == baseline.fetch("policy")
        end
        baseline_ids = trusted_scope.to_h { |item| [[item.fetch("path"), item.fetch("target")], true] }
        candidate_scope.each do |candidate|
          next if baseline_ids.key?([candidate.fetch("path"), candidate.fetch("target")])

          added_targets << candidate.slice("path", "target")
        end
        unused_exclusions = exclusions - used_exclusions
        errors = []
        errors << "BASELINE_TARGET_DROPPED" unless missing_targets.empty?
        errors << "BASELINE_TARGET_ADDED" unless added_targets.empty?
        errors << "BASELINE_SIGNATURE_CHANGED" unless changed_signatures.empty?
        errors << "BASELINE_POLICY_CHANGED" unless changed_policies.empty?
        errors << "BASELINE_CLAUSE_DROPPED" unless dropped_clauses.empty?
        errors << "BASELINE_CLAUSE_ADDED" unless added_clauses.empty?
        errors << "BASELINE_EXIT_DROPPED" unless dropped_exits.empty?
        errors << "BASELINE_EXIT_ADDED" unless added_exits.empty?
        errors << "BASELINE_CALL_EDGE_DROPPED" unless dropped_calls.empty?
        errors << "BASELINE_CALL_EDGE_ADDED" unless added_calls.empty?
        errors << "BASELINE_EXCLUSION_UNUSED" unless unused_exclusions.empty?

        baseline_material = {
          "schema" => SCHEMA, "trusted_commit" => trusted_commit,
          "trusted_inventory_sha256" => trusted_digest,
          "approved_exclusions" => exclusions, "scope_policy_sha256" => policy_digest,
          "targets" => trusted_scope
        }
        baseline_digest = Digest::SHA256.hexdigest(ProtectedReceipt.canonical_json(baseline_material))
        {
          "schema" => SCHEMA, "valid" => errors.empty?, "errors" => errors,
          "trusted_commit" => trusted_commit, "candidate_commit" => candidate_commit,
          "trusted_inventory_sha256" => trusted_digest, "candidate_inventory_sha256" => candidate_digest,
          "scope_policy_sha256" => policy_digest, "approved_exclusions" => exclusions,
          "baseline_digest" => baseline_digest,
          "baseline_targets" => trusted_scope.map { |item| item.fetch("target") }.uniq.sort,
          "candidate_targets" => candidate_scope.map { |item| item.fetch("target") }.uniq.sort,
          "candidate_target_sources" => candidate_scope.group_by { |item| item.fetch("path") }
            .sort.map { |path, items| { "path" => path, "targets" => items.map { |item| item.fetch("target") }.sort } },
          "missing_targets" => missing_targets, "added_targets" => added_targets,
          "changed_signatures" => changed_signatures, "changed_policies" => changed_policies,
          "dropped_clauses" => dropped_clauses, "added_clauses" => added_clauses,
          "dropped_exits" => dropped_exits, "added_exits" => added_exits,
          "dropped_call_edges" => dropped_calls, "added_call_edges" => added_calls,
          "unused_exclusions" => unused_exclusions
        }
      rescue StandardError => error
        { "schema" => SCHEMA, "valid" => false,
          "errors" => ["PROTECTED_BASELINE_INVALID:#{error.class}:#{error.message}"] }
      end

      def normalize_inventory(inventory, root)
        raise ArgumentError, "inventory must be an array" unless inventory.is_a?(Array)
        seen = {}
        inventory.map do |entry|
          raise ArgumentError, "inventory entry must be an object" unless entry.is_a?(Hash)
          path = entry.fetch("path").to_s.tr("\\", "/")
          relative = Pathname(path)
          raise ArgumentError, "inventory path is not safe" if path.empty? || relative.absolute? ||
            relative.each_filename.any? { |part| part == ".." } || path.start_with?("./")
          raise ArgumentError, "inventory path duplicate" if seen[path]
          seen[path] = true
          bytes = Integer(entry.fetch("bytes"))
          sha256 = entry.fetch("sha256").to_s
          raise ArgumentError, "inventory digest invalid" unless sha256.match?(DIGEST)
          absolute = safe_file(root, path)
          raise ArgumentError, "inventory size mismatch: #{path}" unless File.size(absolute) == bytes
          raise ArgumentError, "inventory bytes mismatch: #{path}" unless Digest::SHA256.file(absolute).hexdigest == sha256
          { "path" => path, "bytes" => bytes, "sha256" => sha256 }
        end.sort_by { |entry| entry.fetch("path") }
      end

      def inventory_digest(files)
        Digest::SHA256.hexdigest(ProtectedReceipt.canonical_json(files))
      end

      def safe_file(root, relative)
        absolute = File.expand_path(relative, root)
        raise ArgumentError, "inventory path escapes checkout" unless absolute.start_with?(root + File::SEPARATOR)
        cursor = root
        Pathname(relative).each_filename do |part|
          cursor = File.join(cursor, part)
          raise ArgumentError, "inventory path contains a symlink" if File.lstat(cursor).symlink?
        end
        real = File.realpath(absolute)
        raise ArgumentError, "inventory path escapes checkout" unless real.start_with?(root + File::SEPARATOR)
        raise ArgumentError, "inventory path is not regular" unless File.file?(real)
        real
      end

      def scope_for(root, files)
        files.select { |entry| File.extname(entry.fetch("path")) == ".rbv" }.flat_map do |entry|
          source = File.binread(safe_file(root, entry.fetch("path"))).force_encoding(Encoding::UTF_8)
          raise ArgumentError, "source encoding invalid: #{entry.fetch('path')}" unless source.valid_encoding?
          # Prism recovers the .rbv dialect's typed signatures and wrappers.
          # This protected walk owns all baseline material independently of
          # the local proof producer and its evidence inventory parser.
          trusted_wrappers = wrapper_details(source)
          trusted_wrappers.map do |target, wrapper|
            target_exits = direct_exit_inventory(wrapper.fetch(:body))
            target_calls = direct_call_inventory(wrapper.fetch(:body))
            {
              "path" => entry.fetch("path"), "target" => target,
              "signature" => prism_signature_text(source, wrapper.fetch(:definition)),
              "policy" => wrapper.fetch(:mode), "clauses" => wrapper.fetch(:clauses),
              "exits" => target_exits,
              "calls" => target_calls
            }
          end
        end.sort_by { |item| [item.fetch("path"), item.fetch("target")] }
      end

      # Read wrapper policy directly from Prism syntax. This is separate from
      # the proof producer's method model and binds `verified` versus `total`
      # into the protected receipt.
      def wrapper_details(source)
        parsed = Prism.parse(source)
        raise ArgumentError, "source parse failed while reading policy" unless parsed.value
        wrappers = {}
        visit = lambda do |node, namespace|
          next unless node.respond_to?(:type)
          if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
            name = node.constant_path.location.slice
            visit.call(node.body, namespace.empty? ? name : "#{namespace}::#{name}")
            next
          end
          if node.is_a?(Prism::CallNode) && %i[verified total].include?(node.name)
            definition = node.arguments&.arguments&.find { |child| child.is_a?(Prism::DefNode) }
            if definition
              owner = namespace.empty? ? nil : namespace
              target = [owner, definition.receiver ? "." : "#", definition.name].compact.join
              raise ArgumentError, "duplicate target policy: #{target}" if wrappers.key?(target)
              lambda_node = Array(definition.body&.body).find { |child| child.is_a?(Prism::LambdaNode) }
              raise ArgumentError, "target lambda missing: #{target}" unless lambda_node
              clause_names = %i[pure requires ensures fails ensures_on no_raise decreases ensures_commit ensures_rollback]
              clauses = Array(lambda_node.body&.body).compact.filter_map do |statement|
                next unless statement.is_a?(Prism::CallNode) && statement.receiver.nil? && clause_names.include?(statement.name)
                { "content" => statement.location.slice.strip, "callee" => statement.name.to_s }
              end
              executable = Array(lambda_node.body&.body).compact.reject do |statement|
                statement.is_a?(Prism::CallNode) && statement.receiver.nil? && clause_names.include?(statement.name)
              end
              wrappers[target] = { mode: node.name.to_s, definition: definition, clauses: clauses, body: executable }
            end
          end
          node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
        end
        parsed.value.compact_child_nodes.each { |node| visit.call(node, "") }
        wrappers
      end

      # The trusted baseline extracts a complete .rbv header from Prism's
      # definition and parameter source spans. Parameter lists may span lines;
      # the header ends at the first newline after the closing parenthesis.
      def prism_signature_text(source, definition)
        bytes = source.to_s.b
        start_offset = definition.location.start_offset
        parameter_location = definition.parameters&.location
        close_offset = bytes.index(")", parameter_location ? parameter_location.end_offset : start_offset)
        raise ArgumentError, "signature parameter close missing" unless close_offset
        newline_offset = bytes.index("\n", close_offset)
        finish_offset = newline_offset || bytes.bytesize
        bytes.byteslice(start_offset...finish_offset).to_s.force_encoding(Encoding::UTF_8).strip
      end

      def direct_call_inventory(statements)
        operators = %i[+ - * / % ** == != < <= > >= <=> === =~ !~ [] []= ! ~ +@ -@ && || & | ^ << >> **]
        calls = []
        visit_expression = lambda do |node, path|
          next unless node.respond_to?(:type)
          if node.is_a?(Prism::CallNode) && node.name != :raise && !operators.include?(node.name)
            receiver = node.receiver&.location&.slice
            callee = receiver ? "#{receiver}.#{node.name}" : node.name.to_s
            calls << { "callee" => callee, "content" => node.location.slice.strip, "path" => path }
          end
          node.compact_child_nodes.each { |child| visit_expression.call(child, path) } if node.respond_to?(:compact_child_nodes)
        end
        walk_sequence = nil
        walk_sequence = lambda do |sequence, paths|
          active_paths = paths
          Array(sequence).compact.each do |node|
            next_paths = []
            active_paths.each do |path|
              if node.is_a?(Prism::IfNode)
                condition = node.predicate.location.slice.strip
                visit_expression.call(node.predicate, path)
                yes_path = path + [{ "condition" => condition, "branch" => "true" }]
                no_path = path + [{ "condition" => condition, "branch" => "false" }]
                next_paths.concat(walk_sequence.call(Array(node.statements&.body), [yes_path]))
                if node.subsequent.is_a?(Prism::ElseNode)
                  next_paths.concat(walk_sequence.call(Array(node.subsequent.statements&.body), [no_path]))
                elsif node.subsequent.is_a?(Prism::IfNode)
                  next_paths.concat(walk_sequence.call([node.subsequent], [no_path]))
                else
                  next_paths << no_path
                end
              else
                visit_expression.call(node, path)
                next_paths << path unless node.is_a?(Prism::ReturnNode) ||
                  (node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :raise)
              end
            end
            active_paths = next_paths
            break if active_paths.empty?
          end
          active_paths
        end
        walk_sequence.call(statements, [[]])
        calls.map { |item| { "callee" => item.fetch("callee"), "path" => item.fetch("path") } }
      end

      def direct_exit_inventory(statements)
        exits = []
        walk_sequence = nil
        walk_sequence = lambda do |sequence, path, fallback|
          sequence = Array(sequence).compact
          if sequence.empty?
            exits << { "kind" => "normal_result", "path" => path } if fallback
            next
          end
          head = sequence.first
          tail = sequence.drop(1)
          if head.is_a?(Prism::ReturnNode)
            exits << { "kind" => "normal_result", "path" => path }
          elsif head.is_a?(Prism::CallNode) && head.receiver.nil? && head.name == :raise
            exception = head.arguments&.arguments&.first&.location&.slice&.strip
            exits << { "kind" => "raise", "exception" => exception, "path" => path }
          elsif head.is_a?(Prism::IfNode)
            condition = head.predicate.location.slice.strip
            yes_path = path + [{ "condition" => condition, "branch" => "true" }]
            no_path = path + [{ "condition" => condition, "branch" => "false" }]
            walk_sequence.call(Array(head.statements&.body) + tail, yes_path, head)
            if head.subsequent.is_a?(Prism::ElseNode)
              walk_sequence.call(Array(head.subsequent.statements&.body) + tail, no_path, head)
            elsif head.subsequent.is_a?(Prism::IfNode)
              walk_sequence.call([head.subsequent] + tail, no_path, head)
            else
              walk_sequence.call(tail, no_path, head)
            end
          elsif tail.empty?
            exits << { "kind" => "normal_result", "path" => path }
          else
            walk_sequence.call(tail, path, fallback)
          end
        end
        walk_sequence.call(statements, [], Array(statements).compact.last)
        exits
      end

      def missing_records(required, actual, baseline)
        remaining = actual.dup
        required.filter_map do |record|
          index = remaining.index(record)
          if index
            remaining.delete_at(index)
            nil
          else
            baseline.slice("path", "target").merge("record" => record)
          end
        end
      end

      def extra_records(required, actual, baseline)
        remaining = required.dup
        actual.filter_map do |record|
          index = remaining.index(record)
          if index
            remaining.delete_at(index)
            nil
          else
            baseline.slice("path", "target").merge("record" => record)
          end
        end
      end

      # Candidate branches may split one trusted path into multiple paths, but
      # they must cover both sides of every new branch. This preserves
      # implementation refactors while preventing a call or exit that moved
      # onto only one branch from satisfying an unconditional trusted key.
      def path_record_diff(required, actual, baseline)
        remaining = actual.dup
        missing = []
        required.each do |record|
          peers = remaining.select { |item| item.reject { |key, _| key == "path" } == record.reject { |key, _| key == "path" } }
          paths = peers.map { |item| item.fetch("path", []) }
          covering_paths = path_covering_subset(record.fetch("path", []), paths)
          unless covering_paths
            missing << baseline.slice("path", "target").merge("record" => record)
            next
          end

          covering_paths.each do |path|
            matching = remaining.index do |item|
              item.reject { |key, _| key == "path" } == record.reject { |key, _| key == "path" } &&
                item.fetch("path", []) == path
            end
            remaining.delete_at(matching) if matching
          end
        end
        [missing, remaining.map { |record| baseline.slice("path", "target").merge("record" => record) }]
      end

      def path_covering_subset(required_path, candidates)
        candidates = candidates.select { |path| path.length >= required_path.length && path.first(required_path.length) == required_path }
        return nil if candidates.empty?
        exact = candidates.find { |path| path.length == required_path.length }
        return [exact] if exact

        next_steps = candidates.filter_map { |path| path[required_path.length] }
        conditions = next_steps.map { |step| step.fetch("condition") }.uniq
        conditions.each do |condition|
          branch_paths = ["true", "false"].map do |branch|
            child_path = required_path + [{ "condition" => condition, "branch" => branch }]
            path_covering_subset(child_path, candidates)
          end
          return branch_paths.flatten(1) if branch_paths.all?
        end
        nil
      end

      def normalize_exclusions(exclusions)
        raise ArgumentError, "trusted exclusions must be an array" unless exclusions.is_a?(Array)
        raise ArgumentError, "no exclusions are approved in this trusted version" unless exclusions == APPROVED_EXCLUSIONS
        []
      end
    end
  end
end
