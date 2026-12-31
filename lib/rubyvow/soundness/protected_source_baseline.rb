# frozen_string_literal: true

require "digest"
require "json"
require "pathname"
require "prism"
require_relative "protected_receipt"
require_relative "../evidence_checker"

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
        changed_signatures = []
        dropped_clauses = []
        dropped_exits = []
        dropped_calls = []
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
          dropped_exits.concat(missing_records(baseline.fetch("exits"), candidate.fetch("exits"), baseline))
          dropped_calls.concat(missing_records(baseline.fetch("calls"), candidate.fetch("calls"), baseline))
        end
        unused_exclusions = exclusions - used_exclusions
        errors = []
        errors << "BASELINE_TARGET_DROPPED" unless missing_targets.empty?
        errors << "BASELINE_SIGNATURE_CHANGED" unless changed_signatures.empty?
        errors << "BASELINE_CLAUSE_DROPPED" unless dropped_clauses.empty?
        errors << "BASELINE_EXIT_DROPPED" unless dropped_exits.empty?
        errors << "BASELINE_CALL_EDGE_DROPPED" unless dropped_calls.empty?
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
          "missing_targets" => missing_targets, "changed_signatures" => changed_signatures,
          "dropped_clauses" => dropped_clauses, "dropped_exits" => dropped_exits,
          "dropped_call_edges" => dropped_calls, "unused_exclusions" => unused_exclusions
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
          # The .rbv dialect intentionally adds typed signatures and the
          # `verified def` wrapper. Prism recovers a tree for those extensions;
          # ordinary Ruby success? would reject valid RubyVow source.
          coverage = EvidenceChecker.expected_coverage_inventory(source)
          rows = coverage.fetch("rows")
          methods = rows.select { |row| row.fetch("kind") == "method" }
          targets = methods.map { |row| row.fetch("target") }
          raise ArgumentError, "duplicate verified target: #{entry.fetch('path')}" unless targets.uniq.length == targets.length
          exits = EvidenceChecker.expected_exit_inventory(source, targets: targets).map do |exit_item|
            node = rows.find do |row|
              row.fetch("kind") == "node" && row.fetch("target") == exit_item.fetch("target") &&
                row.dig("position", "offset") == exit_item.fetch("offset")
            end
            raise ArgumentError, "exit node missing from coverage: #{exit_item.fetch('key')}" unless node
            { "kind" => exit_item.fetch("kind"), "content" => node.fetch("content"), "path" => node.fetch("path") }
          end
          methods.map do |method|
            target = method.fetch("target")
            target_exits = EvidenceChecker.expected_exit_inventory(source, targets: [target]).map do |exit_item|
              node = rows.find do |row|
                row.fetch("kind") == "node" && row.fetch("target") == target &&
                  row.dig("position", "offset") == exit_item.fetch("offset")
              end
              raise ArgumentError, "exit node missing from coverage: #{exit_item.fetch('key')}" unless node
              { "kind" => exit_item.fetch("kind"), "content" => node.fetch("content"), "path" => node.fetch("path") }
            end
            {
              "path" => entry.fetch("path"), "target" => target, "signature" => method.fetch("content"),
              "clauses" => rows.select { |row| row.fetch("kind") == "clause" && row.fetch("target") == target }
                .map { |row| { "content" => row.fetch("content"), "callee" => row["callee"] } },
              "exits" => target_exits,
              "calls" => rows.select { |row| row.fetch("kind") == "callee" && row.fetch("target") == target }
                .map { |row| { "callee" => row.fetch("callee"), "content" => row.fetch("content"), "path" => row.fetch("path") } }
            }
          end
        end.sort_by { |item| [item.fetch("path"), item.fetch("target")] }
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

      def normalize_exclusions(exclusions)
        raise ArgumentError, "trusted exclusions must be an array" unless exclusions.is_a?(Array)
        raise ArgumentError, "no exclusions are approved in this trusted version" unless exclusions == APPROVED_EXCLUSIONS
        []
      end
    end
  end
end
