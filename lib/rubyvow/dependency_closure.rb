# frozen_string_literal: true

require 'digest'
require_relative 'verification/lean'

module RubyVow
  # Release evidence gate. This class only validates a previously generated
  # report and a separately supplied build manifest; it never creates or
  # publishes artifacts. Current Core reports fail closed because they are not
  # independently PROVED.
  module DependencyClosure
    DIGEST = /\A[0-9a-f]{64}\z/.freeze
    module_function

    def check(report:, manifest:, repository_root: File.expand_path('../..', __dir__),
              trusted_checker_digest: ENV['RUBYVOW_TRUSTED_CHECKER_DIGEST'])
      doc = stringify(report)
      lock = stringify(manifest)
      return rejected('DEPENDENCY_INPUT_INVALID', 'report and manifest must be objects') unless doc.is_a?(Hash) && lock.is_a?(Hash)
      return rejected('BUILD_MANIFEST_SCHEMA', 'build manifest schema must be 1') unless lock['schema'] == 1
      return rejected('SYNTHETIC_INPUT_FORBIDDEN', 'synthetic or fixture input cannot authorize a release build') if lock['artifact_kind'] != 'release_source' || lock['synthetic_fixture'] == true

      report_state = report_state(doc)
      return report_state if report_state
      return unknown('TRUSTED_CHECKER_APPROVAL_MISSING', 'verified build requires a checker digest supplied by protected build configuration') unless trusted_checker_digest.to_s.match?(DIGEST)
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'report checker digest differs from protected build approval') unless doc['checker_digest'] == trusted_checker_digest
      manifest_error = validate_manifest(doc, lock, repository_root)
      return manifest_error if manifest_error
      source_paths = normalize_sources(lock['source_manifest'], File.realpath(repository_root))
      return unknown('INDEPENDENT_REPLAY_SCOPE_UNSUPPORTED', 'positive release replay currently requires one source file per report') unless source_paths.length == 1
      require_relative 'evidence_checker'
      source_replay = EvidenceChecker.verify_isolated(source_paths.first.fetch('path'), doc)
      return unknown('INDEPENDENT_SOURCE_REPLAY_FAILED', Array(source_replay[:errors]).join(', ')) unless source_replay[:valid]

      obligations = doc['obligations']
      ids = obligations.map { |item| item['id'] }
      return rejected('DUPLICATE_OBLIGATION', 'obligation ids must be unique') unless ids.uniq.length == ids.length
      expected = doc['expected_keys']
      return rejected('OBLIGATION_COVERAGE_MISMATCH', 'expected_keys must exactly cover the obligation ids') unless expected.is_a?(Array) && expected.sort == ids.sort
      return rejected('OBLIGATION_COVERAGE_MISMATCH', 'checked_keys must exactly cover the obligation ids') unless doc['checked_keys'].is_a?(Array) && doc['checked_keys'].sort == ids.sort
      return rejected('MANIFEST_GOAL_MISMATCH', 'build manifest expected keys differ from checker goals') unless lock['expected_keys'].sort == ids.sort
      return rejected('GOAL_DIGEST_MISMATCH', 'goal_digest does not match the reported obligations') unless doc['goal_digest'] == goal_digest(obligations)
      return rejected('TCB_MISSING', 'checker report must enumerate its trusted computing base') unless doc['tcb'].is_a?(Array) && !doc['tcb'].empty?
      refs = doc['proof_ref']
      return rejected('PROOF_REFERENCE_INVALID', 'proof_ref must cover every obligation exactly once') unless refs.is_a?(Array)
      expected_refs = obligations.map { |item| { 'obligation_id' => item['id'], 'artifact_digest' => item['artifact_digest'] } }.sort_by { |item| item['obligation_id'].to_s }
      normalized_refs = refs.map { |item| item.is_a?(Hash) ? { 'obligation_id' => item['obligation_id'], 'artifact_digest' => item['artifact_digest'] } : item }.sort_by { |item| item.is_a?(Hash) ? item['obligation_id'].to_s : '' }
      return rejected('PROOF_REFERENCE_INVALID', 'proof_ref differs from obligation artifacts') unless normalized_refs == expected_refs

      graph = dependency_graph(obligations)
      return graph if graph[:status] == 'REJECTED'
      axiom_error = validate_axiom_policy(obligations, lock)
      return axiom_error if axiom_error
      evidence_error = replay_evidence(obligations, lock)
      return evidence_error if evidence_error

      { status: 'VALID', valid: true, dependency_closure: graph[:closure],
        errors: [], digest: Digest::SHA256.hexdigest(JSON.generate({
          run_id: doc['run_id'], target: doc['target'], goals: ids.sort,
          checker_digest: doc['checker_digest'], environment_digest: doc['environment_digest'],
          source_manifest: doc['input_manifest'], closure: graph[:closure]
        })) }
    rescue StandardError => error
      rejected('DEPENDENCY_CHECKER_INTERNAL', "#{error.class}: #{error.message}")
    end

    def dependency_graph(obligations)
      by_id = obligations.to_h { |item| [item['id'], item] }
      return rejected('DEPENDENCY_ID_INVALID', 'each obligation needs a unique nonempty id') if by_id.key?(nil) || by_id.keys.any?(&:empty?) || by_id.length != obligations.length
      obligations.each do |item|
        refs = item.fetch('dependency_ids', [])
        return rejected('DEPENDENCY_ID_INVALID', "#{item['id']} dependency_ids must be an array") unless refs.is_a?(Array)
        missing = refs.reject { |ref| by_id.key?(ref) }
        return rejected('DEPENDENCY_MISSING', "#{item['id']} references missing dependencies: #{missing.join(', ')}") unless missing.empty?
      end
      visiting = {}
      visited = {}
      ordered = []
      visit = lambda do |id|
        return false if visiting[id]
        return true if visited[id]
        visiting[id] = true
        by_id.fetch(id).fetch('dependency_ids', []).each do |dependency|
          return false unless visit.call(dependency)
        end
        visiting.delete(id)
        visited[id] = true
        ordered << id
        true
      end
      by_id.keys.sort.each do |id|
        return rejected('DEPENDENCY_CYCLE', "dependency cycle reaches #{id}") unless visit.call(id)
      end
      { status: 'VALID', closure: ordered.uniq }
    end

    def report_state(doc)
      return rejected('REPORT_SCHEMA_UNSUPPORTED', 'checker report must use schema 3') unless doc['schema'] == 3
      return unknown('REPORT_NOT_PROVED', "checker report status is #{doc['status'].inspect}") unless doc['status'] == 'PROVED'
      return unknown('REPORT_INCOMPLETE', 'checker report is not complete') unless doc['complete'] == true
      return unknown('CHECKER_NOT_INDEPENDENT', 'checker report lacks independent checker provenance') unless doc['independent_checker'] == true
      return unknown('REPORT_REPLAY_MISSING', 'checker report lacks PROVED replay result') unless doc['replay_result'] == 'PROVED'
      required = %w[run_id target input_manifest expected_keys checked_keys goal_digest checker_digest environment_digest proof_ref tcb obligations]
      missing = required.reject { |key| doc.key?(key) }
      return rejected('REPORT_FIELDS_MISSING', "checker report fields missing: #{missing.join(', ')}") unless missing.empty?
      return rejected('REPORT_DIGEST_INVALID', 'checker or environment digest is malformed') unless [doc['checker_digest'], doc['environment_digest'], doc['goal_digest']].all? { |digest| digest.to_s.match?(DIGEST) }
      nil
    end

    def validate_manifest(doc, manifest, repository_root)
      required = %w[targets source_manifest expected_keys allowed_axiom_types]
      missing = required.reject { |key| manifest.key?(key) }
      return rejected('BUILD_MANIFEST_FIELDS', "manifest fields missing: #{missing.join(', ')}") unless missing.empty?
      return rejected('BUILD_TARGET_MISMATCH', 'manifest targets must exactly match the checker target set') unless manifest['targets'].is_a?(Array) && manifest['targets'].sort == Array(doc['target']).sort
      return rejected('BUILD_MANIFEST_FIELDS', 'manifest expected_keys must be an array') unless manifest['expected_keys'].is_a?(Array)
      root = File.realpath(repository_root)
      manifest_sources = normalize_sources(manifest['source_manifest'], root)
      report_sources = normalize_sources(doc['input_manifest'], root)
      return rejected('SOURCE_MANIFEST_MISMATCH', 'build and checker source manifests differ') unless manifest_sources == report_sources
      nil
    rescue Errno::ENOENT, ArgumentError => error
      rejected('SOURCE_MANIFEST_INVALID', error.message)
    end

    def normalize_sources(sources, root)
      raise ArgumentError, 'source manifest must be a nonempty array' unless sources.is_a?(Array) && !sources.empty?
      normalized = sources.map do |entry|
        raise ArgumentError, 'source manifest entry is malformed' unless entry.is_a?(Hash) && entry['path'] && entry['digest']
        path = File.realpath(entry['path'])
        raise ArgumentError, 'source path escapes the repository root' unless path.start_with?(root + File::SEPARATOR)
        raise ArgumentError, "source digest mismatch: #{path}" unless Digest::SHA256.file(path).hexdigest == entry['digest']
        { 'path' => path, 'digest' => entry['digest'] }
      end.sort_by { |entry| entry['path'] }
      raise ArgumentError, 'duplicate source manifest path' unless normalized.map { |entry| entry['path'] }.uniq.length == normalized.length
      normalized
    end

    def validate_axiom_policy(obligations, manifest)
      allowed = manifest['allowed_axiom_types']
      return rejected('AXIOM_POLICY_INVALID', 'allowed_axiom_types must be an object') unless allowed.is_a?(Hash)
      obligations.each do |item|
        return unknown('OBLIGATION_NOT_PROVED', "#{item['id']} is #{item['status'].inspect}") unless item['status'] == 'PROVED'
        return unknown('OBLIGATION_NOT_KERNEL_CHECKED', "#{item['id']} is not kernel checked Lean evidence") unless item['backend'] == 'lean' && item['assurance'] == 'kernel_checked'
        return unknown('EXTERNAL_ASSUMPTIONS_PRESENT', "#{item['id']} depends on assumptions") unless item['assumptions'] == []
        used = item.dig('evidence', 'used_axioms')
        types = item.dig('evidence', 'approved_axiom_types')
        return rejected('AXIOM_AUDIT_MISSING', "#{item['id']} has no complete axiom audit") unless used.is_a?(Array) && types.is_a?(Hash)
        used.each do |name|
          return rejected('AXIOM_UNAPPROVED', "unapproved axiom #{name} in #{item['id']}") unless allowed[name] && types[name] == allowed[name]
        end
        return rejected('AXIOM_TYPE_MISMATCH', "axiom types differ for #{item['id']}") unless used.all? { |name| types[name] == allowed[name] }
      end
      nil
    end

    def replay_evidence(obligations, manifest)
      cache = {}
      obligations.each do |item|
        source = item.dig('evidence', 'lean_source')
        digest = item['artifact_digest']
        return rejected('PROOF_ARTIFACT_MISSING', "#{item['id']} has no Lean artifact") unless source.is_a?(String) && !source.empty? && digest.to_s.match?(DIGEST)
        return rejected('PROOF_ARTIFACT_TAMPERED', "#{item['id']} artifact digest mismatch") unless Digest::SHA256.hexdigest(source) == digest
        replay = cache[digest] ||= Verification::Lean.new.check(source)
        return unknown('PROOF_REPLAY_FAILED', "#{item['id']}: #{replay[:output]}") unless replay[:valid]
        return rejected('PROOF_AXIOM_AUDIT_MISMATCH', "#{item['id']} saved axiom report differs from replay") unless
          item.dig('evidence', 'used_axioms') == replay[:used_axioms] &&
          item.dig('evidence', 'approved_axiom_types') == replay[:approved_axiom_types]
      end
      nil
    end

    def goal_digest(obligations)
      goal_material = {
        'targets' => obligations.map { |item| item['id'].to_s.sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, '') }.uniq.sort,
        'goals' => obligations.map { |item| { 'id' => item['id'], 'claim' => item['claim'] } }.sort_by { |item| item['id'].to_s }
      }
      Digest::SHA256.hexdigest(JSON.generate(goal_material))
    end

    def stringify(value)
      case value
      when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
      when Array then value.map { |item| stringify(item) }
      else value
      end
    end

    def rejected(code, message)
      { status: 'REJECTED', valid: false, dependency_closure: [], errors: [{ code: code, message: message }] }
    end

    def unknown(code, message)
      { status: 'UNKNOWN', valid: false, dependency_closure: [], errors: [{ code: code, message: message }] }
    end
  end
end
