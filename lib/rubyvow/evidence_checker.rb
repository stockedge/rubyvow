# frozen_string_literal: true

require "digest"
require "prism"

module RubyVow
  module EvidenceChecker
    module_function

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
            claims = []
            walk = lambda do |child|
              return unless child.respond_to?(:type)
              if child.type == :call_node && child.name == :ensures
                claims << slice(source, child.arguments.location)
              else
                child.compact_child_nodes.each { |c| walk.call(c) } if child.respond_to?(:compact_child_nodes)
              end
            end
            walk.call(def_node.body)
            claims.each_with_index do |claim, i|
              found << { "target" => target, "id" => "#{target}:ensures:#{i + 1}", "claim" => claim }
            end
            return
          end
        end
        node.compact_child_nodes.each { |child| visit.call(child, namespace) } if node.respond_to?(:compact_child_nodes)
      end
      result.value.compact_child_nodes.each { |node| visit.call(node, "") }
      { source: source, digest: Digest::SHA256.hexdigest(source), obligations: found }
    end

    def verify(path, report)
      expected = expected_from_source(path)
      errors = []
      expected_ids = expected[:obligations].map { |o| o["id"] }
      expected_targets = expected[:obligations].map { |o| o["target"] }.uniq
      targets = Array(report["target"]).map(&:to_s)
      errors << "TARGET_SET_MISMATCH" unless targets.sort == expected_targets.sort
      errors << "SOURCE_DIGEST_MISMATCH" unless report["policy_digest"] == expected[:digest]
      obligations = report["obligations"]
      unless obligations.is_a?(Array)
        errors << "OBLIGATIONS_MISSING"
        obligations = []
      end
      actual_ids = obligations.map { |o| o["id"].to_s }
      errors << "OBLIGATION_DUPLICATE" unless actual_ids.uniq.length == actual_ids.length
      errors << "OBLIGATION_COVERAGE_MISMATCH" unless actual_ids.sort == expected_ids.sort
      expected_by_id = expected[:obligations].to_h { |o| [o["id"], o] }
      obligations.each do |o|
        want = expected_by_id[o["id"].to_s]
        errors << "UNEXPECTED_OBLIGATION" unless want
        next unless want
        declared_claim = o["claim"].to_s.split(" -> ", 2).last.to_s
        errors << "CLAIM_MISMATCH:#{want['id']}" unless declared_claim == want["claim"]
        errors << "OBLIGATION_SOURCE_MISMATCH:#{want['id']}" unless o["source_digest"] == expected[:digest]
      end
      expected_keys = report["expected_keys"]
      errors << "EXPECTED_KEYS_MISMATCH" unless expected_keys.is_a?(Array) && expected_keys.map(&:to_s).sort == expected_ids.sort
      checked_keys = report["checked_keys"]
      statuses = obligations.to_h { |o| [o["id"].to_s, o["status"].to_s] }
      derived_checked = statuses.select { |_id, state| state != "UNKNOWN" }.keys.sort
      errors << "CHECKED_KEYS_MISMATCH" unless checked_keys.is_a?(Array) && checked_keys.map(&:to_s).sort == derived_checked
      { valid: errors.empty?, expected_targets: expected_targets, expected_obligations: expected[:obligations], errors: errors }
    rescue StandardError => e
      { valid: false, expected_targets: [], expected_obligations: [], errors: ["INDEPENDENT_CHECKER_ERROR:#{e.message}"] }
    end

    def slice(source, location)
      source.byteslice(location.start_offset...location.end_offset).to_s.strip
    end
  end
end
