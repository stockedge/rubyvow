# frozen_string_literal: true

require 'digest'
require 'json'
require 'openssl'
require 'pathname'
require_relative 'verification/lean'
require_relative 'verification/prism_bridge'
require_relative 'verification/full_k_proof'
require_relative 'soundness/protected_source_baseline'
require_relative 'soundness/protected_receipt'
require 'open3'

module RubyVow
  # Release evidence gate. This class only validates a previously generated
  # report and a separately supplied build manifest; it never creates or
  # publishes artifacts. Current Core reports fail closed because they are not
  # independently PROVED.
  module DependencyClosure
    DIGEST = /\A[0-9a-f]{64}\z/.freeze
    module_function

    def check(report:, manifest:, repository_root: File.expand_path('../..', __dir__),
              trusted_checker_digest: ENV['RUBYVOW_TRUSTED_CHECKER_DIGEST'],
              trusted_checker_approval_file: ENV['RUBYVOW_TRUSTED_CHECKER_APPROVAL_FILE'],
              trusted_checker_approval_sha256: ENV['RUBYVOW_TRUSTED_CHECKER_APPROVAL_SHA256'],
              trusted_checker_approval_public_key_file: ENV['RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_FILE'],
              trusted_checker_approval_public_key_sha256: ENV['RUBYVOW_TRUSTED_CHECKER_APPROVAL_PUBLIC_KEY_SHA256'])
      doc = stringify(report)
      lock = stringify(manifest)
      return rejected('DEPENDENCY_INPUT_INVALID', 'report and manifest must be objects') unless doc.is_a?(Hash) && lock.is_a?(Hash)
      return rejected('BUILD_MANIFEST_SCHEMA', 'build manifest schema must be 1') unless lock['schema'] == 1
      return rejected('SYNTHETIC_INPUT_FORBIDDEN', 'synthetic or fixture input cannot authorize a release build') if lock['artifact_kind'] != 'release_source' || lock['synthetic_fixture'] == true

      report_state = report_state(doc)
      return report_state if report_state
      manifest_error = validate_manifest(doc, lock, repository_root)
      return manifest_error if manifest_error
      protected_baseline = check_protected_source_baseline(doc, repository_root)
      return protected_baseline unless protected_baseline[:status] == 'VALID'
      dependency_policy = validate_transitive_axiom_permissions(doc['obligations'], lock)
      return dependency_policy if dependency_policy
      permissions_digest = dependency_axiom_permissions_digest(doc['obligations'], lock)
      return unknown('TRUSTED_CHECKER_APPROVAL_MISSING', 'verified build requires a checker digest supplied by protected build configuration') unless trusted_checker_digest.to_s.match?(DIGEST)
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'report checker digest differs from protected build approval') unless doc['checker_digest'] == trusted_checker_digest

      approval = external_checker_approval(report: doc, repository_root: repository_root,
        checker_digest: trusted_checker_digest, approval_file: trusted_checker_approval_file,
        approval_sha256: trusted_checker_approval_sha256,
        public_key_file: trusted_checker_approval_public_key_file,
        public_key_sha256: trusted_checker_approval_public_key_sha256,
        dependency_axiom_permissions_digest: permissions_digest,
        protected_source_baseline_digest: protected_baseline.dig(:baseline, 'baseline_digest'))
      return approval if approval.is_a?(Hash) && approval[:status] != 'VALID'

      translation = validate_translation(doc, lock)
      return translation if translation

      candidate = replay_candidate(report: doc, manifest: lock, repository_root: repository_root)
      unless candidate[:status] == 'CANDIDATE_REPLAYED' && candidate[:valid] == true
        failure = unknown('INDEPENDENT_REPLAY_FAILED', Array(candidate[:errors]).map { |item| item[:message] || item['message'] }.join(', '))
        failure[:candidate_replay] = candidate
        failure[:promotion_eligible] = false
        return failure
      end
      final_baseline = check_protected_source_baseline(doc, repository_root)
      return final_baseline unless final_baseline[:status] == 'VALID'
      unless final_baseline.dig(:baseline, 'baseline_digest') == protected_baseline.dig(:baseline, 'baseline_digest')
        return rejected('PROTECTED_BASELINE_CHANGED_DURING_REPLAY', 'protected source baseline changed during full-K replay')
      end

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
      dependency_axiom_error = validate_transitive_axiom_permissions(obligations, lock)
      return dependency_axiom_error if dependency_axiom_error
      { status: 'VALID', valid: true, dependency_closure: graph[:closure],
        errors: [], promotion_eligible: true,
        generated_artifacts: normalized_generated_artifacts(doc),
        protected_source_baseline: protected_baseline.fetch(:baseline),
        checker_approval: approval.fetch(:approval),
        independent_replay: candidate.fetch(:replay_digest),
        digest: Digest::SHA256.hexdigest(JSON.generate({
          run_id: doc['run_id'], target: doc['target'], goals: ids.sort,
          checker_digest: doc['checker_digest'], environment_digest: doc['environment_digest'],
          source_manifest: doc['input_manifest'], closure: graph[:closure],
          allowed_axiom_types: lock['allowed_axiom_types'],
          dependency_axiom_permissions: lock['dependency_axiom_permissions'],
          protected_source_baseline_digest: protected_baseline.dig(:baseline, 'baseline_digest'),
          checker_approval_digest: approval.dig(:approval, :approval_file_sha256),
          checker_manifest_digest: approval.dig(:approval, :checker_manifest_digest)
        })) }
    rescue StandardError => error
      rejected('DEPENDENCY_CHECKER_INTERNAL', "#{error.class}: #{error.message}")
    end

    # Candidate replay proves only that the supplied source and proof artifacts
    # agree under the local replay checker. It never grants release authority.
    def replay_candidate(report:, manifest:, repository_root: File.expand_path('../..', __dir__), candidate_source_root: nil,
                         lean_timeout_seconds: nil)
      lean_budget = trusted_lean_timeout(lean_timeout_seconds)
      return unknown('LEAN_TIMEOUT_INVALID', 'trusted local Lean timeout must be 90..600 seconds') if lean_budget == :invalid
      doc = stringify(report)
      lock = stringify(manifest)
      return rejected('DEPENDENCY_INPUT_INVALID', 'report and manifest must be objects') unless doc.is_a?(Hash) && lock.is_a?(Hash)
      return rejected('BUILD_MANIFEST_SCHEMA', 'build manifest schema must be 1') unless lock['schema'] == 1
      return rejected('SYNTHETIC_INPUT_FORBIDDEN', 'synthetic or fixture input cannot authorize a release build') if lock['artifact_kind'] != 'release_source' || lock['synthetic_fixture'] == true
      shape_error = candidate_report_shape(doc)
      return shape_error if shape_error
      manifest_error = validate_manifest(doc, lock, repository_root, candidate_source_root: candidate_source_root)
      return manifest_error if manifest_error
      root = File.realpath(repository_root)
      source_paths = normalize_sources(lock['source_manifest'], root, candidate_source_root: candidate_source_root)
      return unknown('INDEPENDENT_REPLAY_SCOPE_UNSUPPORTED', 'candidate source replay currently requires one source file per report') unless source_paths.length == 1

      full_k = nil
      if doc.key?('full_k_proof') || doc['status'] == 'PROVED'
        full_k = RubyVow::Verification::FullKProof.prove(source_paths.first.fetch('path'), lean_timeout_seconds: lean_budget)
        unless full_k[:status] == 'PROVED' && full_k[:complete] == true && full_k[:promotion_eligible] == false &&
            canonical_json(full_k_replay_value(full_k)) == canonical_json(full_k_replay_value(doc['full_k_proof']))
          return candidate_rejected('FULL_K_PROOF_REPLAY_MISMATCH', 'trusted full-K source and contract proof does not exactly match the report')
        end
      end

      require_relative 'evidence_checker'
      # Candidate replay also accepts ordinary, non-promoting Core reports.
      # Require Full K only when the report actually carries the independently
      # replayed Full K object; PROVED release claims are gated above and must
      # reproduce that object before reaching this point.
      source_replay = EvidenceChecker.verify_isolated(source_paths.first.fetch('path'), doc,
        require_full_k: !full_k.nil?, lean_timeout_seconds: lean_budget)
      return candidate_rejected('INDEPENDENT_SOURCE_REPLAY_FAILED', Array(source_replay[:errors]).join(', ')) unless source_replay[:valid]
      translation_replay = replay_translation(source_paths.first.fetch('path'), doc, verify_bridge: true,
        full_k_result: full_k, lean_timeout_seconds: lean_budget)
      return translation_replay if translation_replay && translation_replay[:status] != 'VALID'
      translation_artifacts = validate_translation(doc, lock, require_proved: false)
      return translation_artifacts if translation_artifacts

      graph = dependency_graph(doc.fetch('obligations'))
      return graph if graph[:status] == 'REJECTED'
      dependency_axiom_error = validate_transitive_axiom_permissions(doc.fetch('obligations'), lock)
      return dependency_axiom_error if dependency_axiom_error
      axiom_error = validate_candidate_axiom_audit(doc.fetch('obligations'), lock)
      return axiom_error if axiom_error
      evidence_error = replay_evidence(doc.fetch('obligations'), lock)
      return evidence_error if evidence_error
      source_paths.each do |entry|
        return candidate_rejected('SOURCE_CHANGED_DURING_REPLAY', "source changed during replay: #{entry.fetch('path')}") unless Digest::SHA256.file(entry.fetch('path')).hexdigest == entry.fetch('digest')
      end
      replay_material = {
        'checker' => source_replay[:checker_digest],
        'source_manifest' => source_paths,
        'proof_artifacts' => doc.fetch('obligations').map { |item| [item.fetch('id'), item.fetch('artifact_digest')] }.sort,
        'dependency_closure' => graph.fetch(:closure),
        'translation_bridge_checks' => translation_replay ? translation_replay.fetch(:bridge_checks) : []
      }
      { status: 'CANDIDATE_REPLAYED', valid: true, candidate_only: true,
        promotion_eligible: false, dependency_closure: graph.fetch(:closure),
        replay_digest: Digest::SHA256.hexdigest(JSON.generate(replay_material)),
        translation_bridge_checks: translation_replay ? translation_replay.fetch(:bridge_checks) : [],
        source_replay: { valid: true, checker_digest: source_replay[:checker_digest] }, errors: [] }
    rescue Errno::ENOENT, ArgumentError => error
      candidate_rejected('SOURCE_MANIFEST_INVALID', error.message)
    rescue StandardError => error
      candidate_rejected('INDEPENDENT_REPLAY_INTERNAL', "#{error.class}: #{error.message}")
    end

    def dependency_graph(obligations)
      return rejected('DEPENDENCY_ID_INVALID', 'obligations must be an array of objects') unless
        obligations.is_a?(Array) && obligations.all? { |item| item.is_a?(Hash) }
      by_id = obligations.to_h { |item| [item['id'], item] }
      return rejected('DEPENDENCY_ID_INVALID', 'each obligation needs a unique nonempty id') unless
        by_id.keys.all? { |id| id.is_a?(String) && !id.empty? } && by_id.length == obligations.length
      obligations.each do |item|
        refs = item.fetch('dependency_ids', [])
        return rejected('DEPENDENCY_ID_INVALID', "#{item['id']} dependency_ids must be unique nonempty strings") unless string_set?(refs)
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

    # Compare the exact release source manifest with a baseline pinned outside
    # the candidate checkout. Candidate rows are rebuilt from validated report
    # inputs; trusted rows come from a separately hash-pinned external file.
    def check_protected_source_baseline(report, repository_root)
      env_names = %w[
        RUBYVOW_TRUSTED_SOURCE_BASELINE_ROOT
        RUBYVOW_TRUSTED_SOURCE_BASELINE_COMMIT
        RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE
        RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE_SHA256
        RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_SHA256
        RUBYVOW_TRUSTED_SOURCE_BASELINE_DIGEST
      ]
      missing = env_names.select { |name| ENV[name].to_s.empty? }
      return unknown('PROTECTED_SOURCE_BASELINE_MISSING', "protected baseline pins are missing: #{missing.join(', ')}") unless missing.empty?

      root = File.realpath(repository_root)
      trusted_root = File.realpath(ENV.fetch('RUBYVOW_TRUSTED_SOURCE_BASELINE_ROOT'))
      return rejected('PROTECTED_SOURCE_BASELINE_NOT_EXTERNAL', 'trusted baseline checkout must be outside the candidate checkout') if
        trusted_root == root || trusted_root.start_with?(root + File::SEPARATOR)
      inventory_path = File.realpath(ENV.fetch('RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE'))
      return rejected('PROTECTED_SOURCE_BASELINE_NOT_EXTERNAL', 'trusted inventory file must be outside the candidate checkout') if
        inventory_path == root || inventory_path.start_with?(root + File::SEPARATOR)
      expected_file_digest = ENV.fetch('RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_FILE_SHA256')
      return rejected('PROTECTED_SOURCE_BASELINE_FILE_PIN_INVALID', 'trusted inventory file pin is malformed') unless expected_file_digest.match?(DIGEST)
      return rejected('PROTECTED_SOURCE_BASELINE_FILE_STALE', 'trusted inventory file differs from its protected pin') unless
        Digest::SHA256.file(inventory_path).hexdigest == expected_file_digest

      inventory_doc = RubyVow::Soundness::ProtectedReceipt.parse_object(File.binread(inventory_path), 'trusted source inventory')
      return rejected('PROTECTED_SOURCE_BASELINE_FILE_INVALID', 'trusted inventory schema or fields are invalid') unless
        inventory_doc.keys.sort == %w[files inventory_sha256 schema source_roots trusted_commit] && inventory_doc['schema'] == 1 &&
        inventory_doc['files'].is_a?(Array) && inventory_doc['source_roots'].is_a?(Array) &&
        inventory_doc['trusted_commit'] == ENV.fetch('RUBYVOW_TRUSTED_SOURCE_BASELINE_COMMIT') &&
        inventory_doc['inventory_sha256'] == ENV.fetch('RUBYVOW_TRUSTED_SOURCE_BASELINE_INVENTORY_SHA256')
      trusted_inventory = inventory_doc.fetch('files')
      trusted_inventory_digest = RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(trusted_inventory)
      return rejected('PROTECTED_SOURCE_BASELINE_INVENTORY_STALE', 'trusted rows differ from the protected inventory digest') unless
        trusted_inventory_digest == inventory_doc.fetch('inventory_sha256')

      source_roots = normalize_protected_source_roots(inventory_doc.fetch('source_roots'))
      candidate_inventory = enumerate_protected_sources(root, source_roots)
      trusted_source_paths = trusted_inventory.select { |item| %w[.rbv .rbvs].include?(File.extname(item.fetch('path'))) }
        .map { |item| item.fetch('path') }.sort
      candidate_source_paths = candidate_inventory.map { |item| item.fetch('path') }.sort
      unless trusted_source_paths == candidate_source_paths
        added = candidate_source_paths - trusted_source_paths
        removed = trusted_source_paths - candidate_source_paths
        return rejected('PROTECTED_SOURCE_ENTRY_INVENTORY_MISMATCH',
          "protected source entry inventory changed (added: #{added.join(', ')}; removed: #{removed.join(', ')})")
      end
      trusted_sidecars = trusted_inventory.select { |item| File.extname(item.fetch('path')) == '.rbvs' }
        .to_h { |item| [item.fetch('path'), item.fetch('sha256')] }
      candidate_sidecars = candidate_inventory.select { |item| File.extname(item.fetch('path')) == '.rbvs' }
        .to_h { |item| [item.fetch('path'), item.fetch('sha256')] }
      return rejected('PROTECTED_SOURCE_SIDECAR_CHANGED', 'protected .rbvs source changed from its independently pinned bytes') unless
        trusted_sidecars == candidate_sidecars
      sidecar_scope = protected_sidecar_scope(root, candidate_inventory)
      candidate_inventory_digest = RubyVow::Soundness::ProtectedSourceBaseline.inventory_digest(candidate_inventory)
      candidate_commit, status = Open3.capture2('git', '-C', root, 'rev-parse', 'HEAD')
      candidate_commit = candidate_commit.strip
      return unknown('PROTECTED_SOURCE_CANDIDATE_COMMIT_UNAVAILABLE', 'candidate checkout commit could not be read independently') unless
        status.success? && candidate_commit.match?(RubyVow::Soundness::ProtectedSourceBaseline::COMMIT)

      baseline = RubyVow::Soundness::ProtectedSourceBaseline.compare(
        trusted_root: trusted_root, candidate_root: root,
        trusted_commit: inventory_doc.fetch('trusted_commit'), candidate_commit: candidate_commit,
        trusted_inventory: trusted_inventory, trusted_inventory_digest: trusted_inventory_digest,
        candidate_inventory: candidate_inventory, candidate_inventory_digest: candidate_inventory_digest)
      return rejected('PROTECTED_SOURCE_BASELINE_MISMATCH', baseline.fetch('errors').join(',')).merge(
        protected_source_baseline: baseline) unless baseline.fetch('valid')
      return rejected('PROTECTED_SOURCE_BASELINE_PIN_MISMATCH', 'baseline digest differs from the external pin').merge(
        protected_source_baseline: baseline) unless baseline.fetch('baseline_digest') == ENV.fetch('RUBYVOW_TRUSTED_SOURCE_BASELINE_DIGEST')
      protected_targets = (baseline.fetch('candidate_targets') + sidecar_scope.map { |item| item.fetch('target') }).uniq.sort
      return rejected('PROTECTED_SOURCE_BASELINE_TARGET_MISMATCH', 'report targets differ from protected source scope').merge(
        protected_source_baseline: baseline) unless Array(report['target']).map(&:to_s).sort == protected_targets
      reported_sources = normalize_sources(report.fetch('input_manifest'), root).map do |entry|
        entry.fetch('path').delete_prefix(root + File::SEPARATOR).tr('\\', '/')
      end.sort
      target_sources = (baseline.fetch('candidate_target_sources').map { |item| item.fetch('path') } +
        sidecar_scope.map { |item| item.fetch('path') }).uniq.sort
      return rejected('PROTECTED_SOURCE_BASELINE_SOURCE_MISMATCH', 'report input manifest omits or adds target-bearing source files').merge(
        protected_source_baseline: baseline) unless reported_sources == target_sources

      { status: 'VALID', valid: true, baseline: baseline, errors: [] }
    rescue Errno::ENOENT, JSON::ParserError, ArgumentError, KeyError => error
      rejected('PROTECTED_SOURCE_BASELINE_INVALID', error.message)
    rescue StandardError => error
      rejected('PROTECTED_SOURCE_BASELINE_INVALID', "#{error.class}: #{error.message}")
    end

    def protected_sidecar_scope(root, inventory)
      inventory.select { |item| File.extname(item.fetch('path')) == '.rbvs' }.flat_map do |entry|
        path = File.join(root, entry.fetch('path'))
        source = File.binread(path).force_encoding(Encoding::UTF_8)
        raise ArgumentError, "protected sidecar encoding invalid: #{entry.fetch('path')}" unless source.valid_encoding?
        targets = source.lines.filter_map do |line|
          match = line.match(/^\s*spec\s+([A-Z]\w*(?:::\w+)*[.#][a-zA-Z_]\w*[!?=]?)\s*$/)
          match && match[1]
        end
        raise ArgumentError, "protected sidecar has no target declaration: #{entry.fetch('path')}" if targets.empty?
        raise ArgumentError, "protected sidecar repeats a target: #{entry.fetch('path')}" unless targets.uniq.length == targets.length
        targets.map { |target| { 'path' => entry.fetch('path'), 'target' => target } }
      end
    end

    # These directories are part of the externally pinned inventory. A
    # candidate cannot narrow the search scope through its report manifest.
    def normalize_protected_source_roots(value)
      raise ArgumentError, 'trusted source_roots must be a nonempty array' unless value.is_a?(Array) && !value.empty?
      normalized = value.map do |raw|
        raise ArgumentError, 'trusted source root must be a relative path' unless raw.is_a?(String) && !raw.empty?
        path = raw.tr('\\', '/')
        parts = Pathname(path)
        raise ArgumentError, 'trusted source root path is unsafe' if parts.absolute? || parts.each_filename.any? { |part| part == '..' }
        raise ArgumentError, 'trusted source root must not be the repository root' if path == '.'
        path.sub(%r{/+\z}, '')
      end
      raise ArgumentError, 'trusted source roots must be unique' unless normalized.uniq.length == normalized.length
      normalized.sort
    end

    def enumerate_protected_sources(root, source_roots)
      paths = source_roots.flat_map do |relative_root|
        lexical_root = File.expand_path(relative_root, root)
        raise ArgumentError, 'trusted source root escapes checkout' unless lexical_root.start_with?(root + File::SEPARATOR)
        cursor = root
        Pathname(relative_root).each_filename do |part|
          cursor = File.join(cursor, part)
          raise ArgumentError, "trusted source tree contains a symlink: #{cursor}" if File.lstat(cursor).symlink?
        end
        absolute_root = File.realpath(lexical_root)
        raise ArgumentError, 'trusted source root escapes checkout' unless absolute_root.start_with?(root + File::SEPARATOR)
        raise ArgumentError, 'trusted source root is not a directory' unless File.directory?(absolute_root)
        pending = [absolute_root]
        found = []
        until pending.empty?
          directory = pending.pop
          stat = File.lstat(directory)
          raise ArgumentError, "trusted source tree contains a symlink: #{directory}" if stat.symlink?
          raise ArgumentError, "trusted source tree entry is not a directory: #{directory}" unless stat.directory?
          Dir.children(directory).sort.each do |name|
            absolute = File.join(directory, name)
            entry_stat = File.lstat(absolute)
            raise ArgumentError, "trusted source tree contains a symlink: #{absolute}" if entry_stat.symlink?
            if entry_stat.directory?
              pending << absolute
            elsif entry_stat.file? && %w[.rbv .rbvs].include?(File.extname(absolute))
              found << absolute
            end
          end
        end
        found
      end.uniq.sort
      paths.map do |absolute|
        relative = absolute.delete_prefix(root + File::SEPARATOR).tr('\\', '/')
        { 'path' => relative, 'bytes' => File.size(absolute), 'sha256' => Digest::SHA256.file(absolute).hexdigest }
      end
    end

    # Every consumer must independently permit every axiom used anywhere in
    # its transitive proof dependency closure. A dependency's own approval is
    # not inherited by its callers.
    def validate_transitive_axiom_permissions(obligations, manifest)
      permissions = manifest['dependency_axiom_permissions']
      by_id = obligations.to_h { |item| [item['id'], item] }
      needed = obligations.select { |item| !Array(item['dependency_ids']).empty? }.map { |item| item['id'] }
      return nil if needed.empty? && permissions.nil?
      return unknown('DEPENDENCY_AXIOM_POLICY_MISSING', 'manifest omits per-consumer transitive axiom permissions') if
        !needed.empty? && permissions.nil?
      return rejected('DEPENDENCY_AXIOM_POLICY_INVALID', 'dependency_axiom_permissions must map consumer ids to typed axiom allowlists') unless
        permissions.is_a?(Hash) && permissions.all? do |consumer, allowed|
          by_id.key?(consumer) && allowed.is_a?(Hash) && allowed.all? do |name, type|
            name.is_a?(String) && !name.empty? && type.is_a?(String) && !type.empty?
          end
        end
      extra = permissions.keys - needed
      return rejected('DEPENDENCY_AXIOM_POLICY_INVALID', "permissions name consumers without dependencies: #{extra.join(', ')}") unless extra.empty?

      graph = dependency_graph(obligations)
      return graph if graph[:status] == 'REJECTED'
      needed.each do |consumer_id|
        unless permissions.key?(consumer_id)
          return unknown('DEPENDENCY_AXIOM_POLICY_MISSING', "#{consumer_id} does not declare its own transitive dependency axiom permissions")
        end
        permitted = permissions.fetch(consumer_id)
        pending = Array(by_id.fetch(consumer_id)['dependency_ids']).dup
        ancestors = []
        until pending.empty?
          dependency_id = pending.shift
          next if ancestors.include?(dependency_id)
          ancestors << dependency_id
          pending.concat(Array(by_id.fetch(dependency_id)['dependency_ids']))
        end
        ancestors.each do |dependency_id|
          dependency = by_id.fetch(dependency_id)
          used = dependency['axioms']
          types = dependency.dig('evidence', 'approved_axiom_types')
          return unknown('DEPENDENCY_AXIOM_AUDIT_MISSING', "#{dependency_id} has no complete axiom name/type audit") unless
            used.is_a?(Array) && types.is_a?(Hash)
          used.each do |name|
            return rejected('DEPENDENCY_AXIOM_UNAPPROVED', "#{consumer_id} does not independently permit #{name} from #{dependency_id}") unless
              permitted.key?(name)
            return rejected('DEPENDENCY_AXIOM_TYPE_MISMATCH', "#{consumer_id} permits a different type for #{name} from #{dependency_id}") unless
              permitted[name] == types[name]
          end
        end
      end
      nil
    end

    def dependency_axiom_permissions_digest(obligations, manifest)
      return nil unless obligations.any? { |item| !Array(item['dependency_ids']).empty? }
      permissions = manifest['dependency_axiom_permissions']
      allowed = manifest['allowed_axiom_types']
      return nil unless permissions.is_a?(Hash) && allowed.is_a?(Hash)
      material = { 'allowed_axiom_types' => allowed, 'dependency_axiom_permissions' => permissions }
      Digest::SHA256.hexdigest(canonical_json(material))
    end

    # Return the affected proof ids when one or more dependencies change.
    # This is the reverse edge traversal used by failure recovery: the roots
    # and every transitive consumer become stale together.
    def reverse_dependency_closure(obligations, roots)
      graph = dependency_graph(obligations)
      raise ArgumentError, "invalid dependency graph: #{graph.dig(:errors, 0, :code)}" unless graph[:status] == 'VALID'
      by_id = obligations.to_h { |item| [item['id'], item] }
      raise ArgumentError, 'invalidation roots must name known obligations' unless
        roots.is_a?(Array) && roots.all? { |id| by_id.key?(id) }
      dependents = Hash.new { |hash, key| hash[key] = [] }
      obligations.each do |item|
        Array(item['dependency_ids']).each { |dependency| dependents[dependency] << item['id'] }
      end
      affected = roots.uniq
      cursor = 0
      while cursor < affected.length
        dependents[affected[cursor]].each do |id|
          affected << id unless affected.include?(id)
        end
        cursor += 1
      end
      affected.sort
    end

    def report_state(doc)
      return rejected('REPORT_SCHEMA_UNSUPPORTED', 'checker report must use schema 3') unless doc['schema'] == 3
      return unknown('REPORT_NOT_PROVED', "checker report status is #{doc['status'].inspect}") unless doc['status'] == 'PROVED'
      return unknown('REPORT_INCOMPLETE', 'checker report is not complete') unless doc['complete'] == true
      return unknown('CHECKER_NOT_INDEPENDENT', 'checker report lacks independent checker provenance') unless doc['independent_checker'] == true
      return unknown('REPORT_REPLAY_MISSING', 'checker report lacks PROVED replay result') unless doc['replay_result'] == 'PROVED'
      candidate_report_shape(doc)
    end

    def validate_manifest(doc, manifest, repository_root, candidate_source_root: nil)
      required = %w[targets source_manifest expected_keys allowed_axiom_types]
      missing = required.reject { |key| manifest.key?(key) }
      return rejected('BUILD_MANIFEST_FIELDS', "manifest fields missing: #{missing.join(', ')}") unless missing.empty?
      return rejected('BUILD_MANIFEST_FIELDS', 'manifest targets must be a nonempty array of unique strings') unless string_set?(manifest['targets']) && !manifest['targets'].empty?
      return rejected('BUILD_TARGET_MISMATCH', 'manifest targets must exactly match the checker target set') unless manifest['targets'].sort == Array(doc['target']).sort
      return rejected('BUILD_MANIFEST_FIELDS', 'manifest expected_keys must be a unique array of strings') unless string_set?(manifest['expected_keys'])
      return rejected('MANIFEST_GOAL_MISMATCH', 'build manifest expected keys differ from checker goals') unless manifest['expected_keys'].sort == Array(doc['expected_keys']).sort
      allowed = manifest['allowed_axiom_types']
      return rejected('AXIOM_POLICY_INVALID', 'allowed_axiom_types must map string names to string types') unless allowed.is_a?(Hash) && allowed.all? { |name, type| name.is_a?(String) && type.is_a?(String) && !type.empty? }
      root = File.realpath(repository_root)
      manifest_sources = normalize_sources(manifest['source_manifest'], root, candidate_source_root: candidate_source_root)
      report_sources = normalize_sources(doc['input_manifest'], root, candidate_source_root: candidate_source_root)
      return rejected('SOURCE_MANIFEST_MISMATCH', 'build and checker source manifests differ') unless manifest_sources == report_sources
      artifact_paths = Array(manifest['generated_artifacts']).map { |entry| entry.is_a?(Hash) ? entry['path'] : nil }
      return rejected('GENERATED_ARTIFACTS_INVALID', 'generated artifact paths must be safe and unique') unless
        artifact_paths.all? { |path| safe_artifact_path?(path) } && artifact_path_keys(artifact_paths).uniq.length == artifact_paths.length
      source_destinations = manifest_sources.filter_map do |entry|
        absolute = entry.fetch('path')
        next unless absolute.start_with?(root + File::SEPARATOR)
        absolute.delete_prefix(root + File::SEPARATOR).tr('\\', '/')
      end
      return rejected('GENERATED_ARTIFACTS_INVALID', 'generated artifact path collides with a staged source') unless
        (artifact_path_keys(artifact_paths) & artifact_path_keys(source_destinations)).empty?
      nil
    rescue Errno::ENOENT, ArgumentError => error
      rejected('SOURCE_MANIFEST_INVALID', error.message)
    end

    # A source proof is not a proof of the bytes that will be shipped. Bind
    # each verified target to one generated Ruby payload, its digest, a
    # successful independent parse, and a full-K proof receipt.
    def validate_translation(doc, manifest, require_proved: true)
      checks = doc['translation_checks']
      return unknown('TRANSLATION_INCOMPLETE', 'translation_complete must be true') if require_proved && doc['translation_complete'] != true
      return unknown('TRANSLATION_CHECKS_MISSING', 'translation_checks must exactly cover all targets') unless
        checks.is_a?(Array) && checks.length == doc['target'].length && checks.all? { |item| item.is_a?(Hash) }
      targets = checks.map { |item| item['target'] }
      return rejected('TRANSLATION_TARGET_MISMATCH', 'translation checks must map each target exactly once') unless
        string_set?(targets) && targets.sort == doc['target'].sort
      return unknown('TRANSLATION_NOT_PROVED', 'every target translation must be PROVED') if require_proved && !checks.all? { |item| item['status'] == 'PROVED' }
      if require_proved && (doc['status'] == 'PROVED' || doc.key?('full_k_proof'))
        proofs = Array(doc.dig('full_k_proof', 'methods')).to_h { |item| [item['target'], item] }
        return unknown('TRANSLATION_PROOF_BINDING_MISSING', 'translation checks must bind to each full-K proof digest') unless
          checks.all? do |item|
            proof = proofs[item['target']]
            proof && item['full_k_proof_digest'] == proof['proof_digest'] && item['bridge_status'] == 'KERNEL_CHECKED'
          end
      end

      artifacts = normalized_generated_artifacts(doc)
      return unknown('TRANSLATION_ARTIFACT_MISSING', 'every target needs one emitted Ruby artifact') unless
        artifacts.length == doc['target'].length && artifacts.map { |entry| entry['target'] }.sort == doc['target'].sort
      return rejected('TRANSLATION_TARGET_MISMATCH', 'translation obligation id does not identify its target') unless checks.all? do |item|
        Array(item['obligations']).length == 1 && item['obligations'].first['id'] == "#{item['target']}:k_correspondence"
      end
      listed = manifest['generated_artifacts']
      return rejected('GENERATED_ARTIFACTS_INVALID', 'manifest must bind each generated Ruby artifact by target, path, and digest') unless
        listed.length == artifacts.length && listed.all? { |entry| entry.is_a?(Hash) && entry['target'].is_a?(String) && entry['path'].is_a?(String) && entry['digest'].is_a?(String) && entry['digest'].match?(DIGEST) }
      normalized = listed.map { |entry| { 'target' => entry['target'], 'path' => entry['path'], 'digest' => entry['digest'] } }
      return rejected('GENERATED_ARTIFACTS_INVALID', 'generated artifact target mapping must be unique') unless string_set?(normalized.map { |entry| entry['target'] })
      normalized_paths = normalized.map { |entry| entry['path'] }
      return rejected('GENERATED_ARTIFACTS_INVALID', 'generated artifact paths must be normalized relative paths') unless normalized_paths.all? { |path| safe_artifact_path?(path) }
      return rejected('GENERATED_ARTIFACTS_INVALID', 'generated artifact paths must be unique') unless artifact_path_keys(normalized_paths).uniq.length == normalized_paths.length
      expected = artifacts.map { |entry| { 'target' => entry['target'], 'digest' => entry['digest'] } }.sort_by { |entry| entry['target'] }
      actual = normalized.map { |entry| { 'target' => entry['target'], 'digest' => entry['digest'] } }.sort_by { |entry| entry['target'] }
      return rejected('GENERATED_ARTIFACT_MISMATCH', 'manifest generated bytes differ from independently reparsed Ruby evidence') unless actual == expected
      nil
    end

    def safe_artifact_path?(path)
      return false unless path.is_a?(String) && !path.empty? && !path.include?("\\") && !path.include?("\0")
      return false if path.start_with?('/') || path.match?(/\A[A-Za-z]:/)
      parts = path.split('/', -1)
      parts.all? { |part| !part.empty? && part != '.' && part != '..' }
    end

    def artifact_path_keys(paths)
      paths.map do |path|
        normalized = path.to_s.tr('\\', '/')
        File::ALT_SEPARATOR ? normalized.downcase : normalized
      end
    end

    def normalized_generated_artifacts(doc)
      Array(doc['translation_checks']).flat_map do |check|
        Array(check.is_a?(Hash) ? check['obligations'] : []).filter_map do |obligation|
          next unless obligation.is_a?(Hash)
          evidence = obligation['evidence']
          next unless evidence.is_a?(Hash)
          bytes = evidence['emitted_ruby']
          digest = evidence['emitted_ruby_digest']
          next unless bytes.is_a?(String) && digest.is_a?(String) && digest.match?(DIGEST)
          next unless Digest::SHA256.hexdigest(bytes) == digest && evidence['reparsed_artifact_digest'] == digest && evidence['emitted_ruby_reparsed'] == true
          begin
            require 'prism'
            parsed = Prism.parse(bytes)
            next unless parsed.success?
            target_match = check['target'].to_s.match(/\A([A-Z]\w*)\.(\w+[!?=]?)\z/)
            next unless target_match
            class_name, method_name = target_match.captures
            classes = (parsed.value.statements&.body || []).select do |node|
              node.is_a?(Prism::ClassNode) && node.constant_path.is_a?(Prism::ConstantReadNode) && node.constant_path.name.to_s == class_name
            end
            next unless classes.length == 1
            methods = (classes.first.body&.body || []).select do |node|
              node.is_a?(Prism::DefNode) && node.name.to_s == method_name && node.receiver.is_a?(Prism::SelfNode)
            end
            next unless methods.length == 1
          rescue LoadError, StandardError
            next
          end
          { 'target' => check['target'], 'bytes' => bytes, 'digest' => digest }
        end
      end
    end

    # Regenerate the target mapping and emitted bytes from the current source.
    # Report-supplied booleans and hashes alone cannot establish correspondence.
    def replay_translation(source_path, doc, verify_bridge: false, full_k_result: nil, lean_timeout_seconds: nil)
      lean_budget = trusted_lean_timeout(lean_timeout_seconds)
      return unknown('LEAN_TIMEOUT_INVALID', 'trusted local Lean timeout must be 90..600 seconds') if lean_budget == :invalid
      doc = stringify(doc)
      source = File.binread(source_path)
      expected = Array(doc['target']).map do |target|
        translated = Verification::KCorrespondence.new.check_frontend(source, target: target, path: source_path,
          lean_timeout_seconds: lean_budget)
        obligations = Array(translated[:obligations]).map { |item| stringify(item) }
        if obligations.empty?
          { 'target' => target, 'status' => Array(translated[:reason_codes]).include?('K_UNSUPPORTED') ? 'OUTSIDE_K' : 'UNKNOWN',
            'reason_codes' => translated[:reason_codes] || ['K_TRANSLATION_UNKNOWN'], 'errors' => stringify(translated[:errors] || []) }
        else
          { 'target' => target, 'status' => translated[:status],
            'obligation_ids' => obligations.map { |item| item['id'] },
            'emitted_ruby_digests' => obligations.map { |item| item.dig('evidence', 'emitted_ruby_digest') }.compact,
            'obligations' => obligations }
        end
      end
      if full_k_result
        return candidate_rejected('FULL_K_PROOF_REPLAY_MISMATCH', 'full-K proof did not cover every translation target') unless
          full_k_result[:status] == 'PROVED' && full_k_result[:targets].sort == expected.map { |item| item['target'] }.sort
        proof_by_target = full_k_result[:methods].to_h { |item| [item[:target], item] }
        expected.each do |item|
          proof = proof_by_target.fetch(item['target'])
          item['status'] = 'PROVED'
          item['full_k_proof_digest'] = proof.fetch(:proof_digest)
          item['bridge_status'] = proof.fetch(:bridge_status)
        end
      end
      actual = stable_translation_value(stringify(doc['translation_checks']))
      regenerated = stable_translation_value(expected)
      fields = translation_mismatch_paths(actual, regenerated)
      unless fields.empty?
        return rejected('TRANSLATION_REPLAY_MISMATCH', "reported target translation differs from regenerated source translation at #{fields.join(', ')}")
      end
      return nil unless verify_bridge

        bridge_checks = verify_translation_bridges(expected, timeout_seconds: lean_budget)
      unavailable = bridge_checks.reject { |item| item['status'] == 'KERNEL_CHECKED' && item['valid'] == true }
      unless unavailable.empty?
        errors = unavailable.flat_map { |item| Array(item['errors']) }
        return { status: 'CONDITIONAL', valid: false, candidate_only: true, promotion_eligible: false,
                 translation_bridge_checks: bridge_checks,
                 errors: errors.empty? ? [{ code: 'K_BRIDGE_UNAVAILABLE', message: 'one or more target node certificates could not be independently checked' }] : errors }
      end
      { status: 'VALID', valid: true, candidate_only: true, promotion_eligible: false,
        bridge_checks: bridge_checks }
    rescue StandardError => error
      unknown('TRANSLATION_REPLAY_FAILED', "#{error.class}: #{error.message}")
    end

    def verify_translation_bridges(checks, timeout_seconds: nil)
      lean_budget = trusted_lean_timeout(timeout_seconds)
      return [bridge_unavailable(nil, 'LEAN_TIMEOUT_INVALID', 'trusted local Lean timeout must be 90..600 seconds')] if lean_budget == :invalid
      unless checks.is_a?(Array) && !checks.empty?
        return [bridge_unavailable(nil, 'K_BRIDGE_COVERAGE_MISSING', 'translation checks must be a nonempty target array')]
      end
      targets = checks.map { |check| check.is_a?(Hash) ? check['target'] : nil }
      unless targets.all? { |target| target.is_a?(String) && !target.empty? } && targets.uniq.length == targets.length
        return [bridge_unavailable(nil, 'K_BRIDGE_COVERAGE_INVALID', 'translation target coverage is malformed or duplicated')]
      end

      checks.map do |check|
        obligations = check['obligations']
        unless obligations.is_a?(Array) && obligations.length == 1 && obligations.first.is_a?(Hash)
          next bridge_unavailable(check['target'], 'K_BRIDGE_UNAVAILABLE', 'each target must have exactly one correspondence obligation')
        end
        evidence = obligations.first['evidence']
        unless evidence.is_a?(Hash)
          next bridge_unavailable(check['target'], 'K_BRIDGE_UNAVAILABLE', 'correspondence evidence is missing')
        end
        source_ruby = evidence['translation_source_ruby']
        emitted_ruby = evidence['emitted_ruby']
        target = evidence['emitted_target']
        rows = evidence['translation_node_certificate']
        coverage_certificate = evidence['translation_coverage_certificate']
        source_rubyv = evidence['source_rubyv']
        unless source_ruby.is_a?(String) && emitted_ruby.is_a?(String) && target.is_a?(Hash) && rows.is_a?(Array) && !rows.empty? && coverage_certificate.is_a?(Hash)
          next bridge_unavailable(check['target'], 'K_BRIDGE_UNAVAILABLE', 'source/generated bytes, target metadata, node rows, or coverage certificate are missing')
        end
        expected_coverage_digest = Digest::SHA256.hexdigest(JSON.generate(coverage_certificate))
        unless evidence['translation_coverage_certificate_digest'] == expected_coverage_digest
          next bridge_unavailable(check['target'], 'K_COVERAGE_DIGEST_MISMATCH', 'coverage certificate contents differ from their reported digest')
        end
        target_name = [target['class_name'] || target[:class_name], target['method_name'] || target[:method_name]].join('.')
        unless target_name == check['target'] && (target['singleton'] || target[:singleton]) == true
          next bridge_unavailable(check['target'], 'K_BRIDGE_TARGET_MISMATCH', 'certificate target metadata differs from the translation target')
        end

        begin
          result = Verification::PrismBridge.check_artifacts(source_ruby: source_ruby, emitted_ruby: emitted_ruby,
            emitted_target: target, translation_node_certificate: rows,
            coverage_certificate: coverage_certificate, source_rubyv: source_rubyv,
            record_declarations: evidence['record_declarations'] || {},
            declared_exceptions: evidence['declared_exceptions'] || [],
            parameter_types: evidence['parameter_types'] || {},
            timeout_seconds: lean_budget,
            source_k_tree: evidence['source_k_tree'], reparsed_ir_tree: evidence['reparsed_ir_tree'])
          raise TypeError, 'PrismBridge returned a non-object result' unless result.is_a?(Hash)
        rescue StandardError => error
          next bridge_unavailable(check['target'], 'K_BRIDGE_UNAVAILABLE', "independent bridge could not run: #{error.class}: #{error.message}")
        end
        { 'target' => check['target'], 'status' => result[:status] || result['status'],
          'valid' => result[:valid] == true || result['valid'] == true,
          'node_certificate_digest' => evidence['translation_node_certificate_digest'],
          'source_ruby_digest' => evidence['translation_source_ruby_digest'],
          'emitted_ruby_digest' => evidence['emitted_ruby_digest'],
          'errors' => stringify(result[:errors] || result['errors'] || []) }
      end
    end

    # Only a local setting or an explicit trusted caller argument controls the
    # Lean budget. Report and certificate fields are deliberately ignored.
    def trusted_lean_timeout(explicit)
      require_relative 'evidence_checker' unless defined?(RubyVow::EvidenceChecker)
      value = explicit.nil? ? EvidenceChecker.configured_lean_timeout : Integer(explicit)
      return :invalid if value == :invalid
      return 90 if value.nil?
      value.between?(90, 600) ? value : :invalid
    rescue ArgumentError, TypeError
      :invalid
    end

    def bridge_unavailable(target, code, message)
      { 'target' => target, 'status' => 'UNAVAILABLE', 'valid' => false,
        'errors' => [{ 'code' => code, 'message' => message }] }
    end

    # Lean diagnostics can contain tool-specific output. The claim, emitted
    # bytes, digests, obligation identities, and evidence fields remain exact.
    def stable_translation_value(value)
      case value
      when Hash
        value.reject { |key, _item| key.to_s == 'lean_output' }.to_h do |key, item|
          [key.to_s, stable_translation_value(item)]
        end
      when Array then value.map { |item| stable_translation_value(item) }
      when Symbol then value.to_s
      else value
      end
    end

    def translation_mismatch_paths(actual, regenerated, prefix = '', structural_path: [])
      return [] if actual.eql?(regenerated)
      if actual.is_a?(Hash) && regenerated.is_a?(Hash)
        # These values describe local replay execution, not the translation
        # artifact. Producer env/explicit timeout choices do not affect exact
        # source and emitted-byte correspondence.
        execution_metadata = %w[lean_timeout_seconds lean_timeout_source]
        evidence_hash = translation_evidence_path?(structural_path)
        keys = (actual.keys | regenerated.keys).reject do |key|
          evidence_hash && execution_metadata.include?(key.to_s)
        end.sort
        return keys.flat_map do |key|
          next [prefix.empty? ? key.to_s : "#{prefix}.#{key}"] if actual.key?(key) != regenerated.key?(key)
          left = actual[key]
          right = regenerated[key]
          translation_mismatch_paths(left, right, prefix.empty? ? key.to_s : "#{prefix}.#{key}",
            structural_path: structural_path + [key])
        end.first(24)
      end
      if actual.is_a?(Array) && regenerated.is_a?(Array)
        return ["#{prefix}.length"] if actual.length != regenerated.length
        return actual.each_index.flat_map do |index|
          translation_mismatch_paths(actual[index], regenerated[index], "#{prefix}[#{index}]",
            structural_path: structural_path + [index])
        end.first(24)
      end
      [prefix]
    end

    def translation_evidence_path?(path)
      path.length == 4 && path[0].is_a?(Integer) && path[1] == 'obligations' &&
        path[2].is_a?(Integer) && path[3] == 'evidence'
    end

    def candidate_report_shape(doc)
      required = %w[run_id target policy_digest input_manifest expected_keys checked_keys goal_digest checker_digest environment_digest proof_ref tcb obligations]
      missing = required.reject { |key| doc.key?(key) }
      return rejected('REPORT_FIELDS_MISSING', "checker report fields missing: #{missing.join(', ')}") unless missing.empty?
      return rejected('REPORT_FIELDS_INVALID', 'run_id must be a nonempty string') unless doc['run_id'].is_a?(String) && !doc['run_id'].empty?
      return rejected('REPORT_FIELDS_INVALID', 'target must be a nonempty array of unique strings') unless string_set?(doc['target']) && !doc['target'].empty?
      return rejected('REPORT_FIELDS_INVALID', 'input_manifest must be a nonempty array') unless manifest_records?(doc['input_manifest']) && !doc['input_manifest'].empty?
      return rejected('REPORT_FIELDS_INVALID', 'expected_keys and checked_keys must be unique arrays of strings') unless string_set?(doc['expected_keys']) && string_set?(doc['checked_keys'])
      return rejected('REPORT_FIELDS_INVALID', 'tcb must be a nonempty array of strings') unless string_set?(doc['tcb']) && !doc['tcb'].empty?
      return rejected('REPORT_FIELDS_INVALID', 'obligations must be a nonempty array of objects') unless doc['obligations'].is_a?(Array) && !doc['obligations'].empty? && doc['obligations'].all? { |item| item.is_a?(Hash) }
      return rejected('REPORT_DIGEST_INVALID', 'policy, checker, environment, or goal digest is malformed') unless %w[policy_digest checker_digest environment_digest goal_digest].all? { |key| doc[key].is_a?(String) && doc[key].match?(DIGEST) }

      obligations = doc['obligations']
      ids = obligations.map { |item| item['id'] }
      return rejected('OBLIGATION_ID_INVALID', 'every obligation id must be a nonempty string and unique') unless string_set?(ids) && !ids.empty?
      return rejected('OBLIGATION_COVERAGE_MISMATCH', 'expected_keys must exactly cover the obligation ids') unless doc['expected_keys'].sort == ids.sort
      return rejected('OBLIGATION_COVERAGE_MISMATCH', 'checked_keys must be a subset of the obligation ids') unless
        (doc['checked_keys'] - ids).empty?
      checked_by_status = obligations.reject { |item| item['status'] == 'UNKNOWN' }.map { |item| item['id'] }
      return rejected('OBLIGATION_COVERAGE_MISMATCH', 'checked_keys must exactly identify obligations with non-UNKNOWN results') unless
        doc['checked_keys'].sort == checked_by_status.sort
      if doc['status'] == 'PROVED' || doc.key?('full_k_proof')
        return rejected('OBLIGATION_COVERAGE_MISMATCH', 'a proved report must mark every obligation checked') unless doc['checked_keys'].sort == ids.sort
      end
      obligations.each do |item|
        required_metadata = %w[scope requested_scope basis axioms dependency_ids trusted_components backend assurance source_digest spec_digest]
        return rejected('OBLIGATION_FIELDS_INVALID', "#{item['id']} lacks schema-3 proof metadata") unless required_metadata.all? { |key| item.key?(key) }
        return rejected('OBLIGATION_FIELDS_INVALID', "#{item['id']} has malformed schema-3 proof metadata") unless
          item['scope'].is_a?(String) && !item['scope'].empty? && item['requested_scope'].is_a?(String) && !item['requested_scope'].empty? &&
          (item['basis'].nil? || item['basis'].is_a?(String)) && string_set?(item['axioms']) &&
          string_set?(item['trusted_components']) && !item['trusted_components'].empty? &&
          item['backend'].is_a?(String) && !item['backend'].empty? && item['assurance'].is_a?(String) && !item['assurance'].empty? &&
          item['source_digest'].is_a?(String) && item['source_digest'].match?(DIGEST) && item['spec_digest'].is_a?(String) && item['spec_digest'].match?(DIGEST)
        return rejected('OBLIGATION_FIELDS_INVALID', "#{item['id']} claim must be a nonempty string") unless item['claim'].is_a?(String) && !item['claim'].empty?
        return rejected('OBLIGATION_FIELDS_INVALID', "#{item['id']} dependencies and assumptions must be string arrays") unless string_set?(item['dependency_ids']) && string_set?(item['assumptions'])
        return rejected('OBLIGATION_FIELDS_INVALID', "#{item['id']} evidence must be an object") unless item['evidence'].is_a?(Hash)
        return rejected('PROOF_ARTIFACT_MISSING', "#{item['id']} has no valid proof artifact digest") unless item['artifact_digest'].is_a?(String) && item['artifact_digest'].match?(DIGEST)
        return stale('OBLIGATION_EVIDENCE_STALE', "#{item['id']} source digest differs from the report input manifest") unless
          item['source_digest'] == report_source_digest(doc['input_manifest'])
      end
      refs = doc['proof_ref']
      expected_refs = obligations.map { |item| { 'obligation_id' => item['id'], 'artifact_digest' => item['artifact_digest'] } }.sort_by { |item| item['obligation_id'] }
      normalized_refs = refs.is_a?(Array) ? refs.map do |item|
        item.is_a?(Hash) ? { 'obligation_id' => item['obligation_id'], 'artifact_digest' => item['artifact_digest'] } : item
      end.sort_by { |item| item.is_a?(Hash) ? item['obligation_id'].to_s : '' } : nil
      return rejected('PROOF_REFERENCE_INVALID', 'proof_ref must cover every obligation and artifact exactly once') unless normalized_refs == expected_refs
      if doc['status'] == 'PROVED' || doc.key?('full_k_proof')
        return unknown('OBLIGATIONS_NOT_PROVED', 'every release obligation must carry a trusted PROVED result') unless obligations.all? { |item| item['status'] == 'PROVED' }
        full_k = doc['full_k_proof']
        return unknown('FULL_K_PROOF_MISSING', 'schema-3 release report needs an independently replayable full-K proof') unless full_k.is_a?(Hash)
        return unknown('FULL_K_PROOF_INCOMPLETE', 'full-K proof must be complete, independently checked, and nonpromoting') unless
          full_k['status'] == 'PROVED' && full_k['complete'] == true && full_k['independent_checker'] == true &&
          full_k['replay_result'] == 'PROVED' && full_k['promotion_eligible'] == false
        return rejected('FULL_K_PROOF_SOURCE_MISMATCH', 'full-K proof source digest differs from report policy digest') unless full_k['source_digest'] == doc['policy_digest']
        methods = full_k['methods']
        return rejected('FULL_K_PROOF_COVERAGE', 'full-K proof must cover each report target exactly once') unless
          methods.is_a?(Array) && methods.length == doc['target'].length && methods.all? { |item| item.is_a?(Hash) && item['status'] == 'PROVED' && item['target'].is_a?(String) } &&
          methods.map { |item| item['target'] }.sort == doc['target'].sort && methods.map { |item| item['target'] }.uniq.length == methods.length
        return rejected('FULL_K_PROOF_DIGEST_INVALID', 'full-K proof digest does not match its method proof material') unless
          methods.all? do |item|
            item['proof'].is_a?(String) && item['proof_digest'].is_a?(String) && item['proof_digest'].match?(DIGEST) &&
              Digest::SHA256.hexdigest(item['proof']) == item['proof_digest'] && item['bridge_status'] == 'KERNEL_CHECKED'
          end
        return rejected('FULL_K_PROOF_DIGEST_INVALID', 'full-K aggregate digest does not match its method proofs') unless
          full_k['proof_digest'] == Digest::SHA256.hexdigest(methods.map { |item| item['proof_digest'] }.join("\n"))
        proofs_by_target = methods.to_h { |item| [item['target'], item] }
        return rejected('FULL_K_OBLIGATION_BINDING_MISMATCH', 'each source obligation must use the exact regenerated full-K proof') unless
          obligations.all? do |item|
            target = item['id'].to_s.split(':ensures:', 2).first
            proof = proofs_by_target[target]
            proof && item.dig('evidence', 'proof_producer') == 'full_k_accept_sound' &&
              item.dig('evidence', 'full_k_proof_digest') == proof['proof_digest'] &&
              item.dig('evidence', 'lean_source') == proof['proof'] &&
              item['artifact_digest'] == proof['proof_digest']
          end
      end
      nil
    end

    def external_checker_approval(report:, repository_root:, checker_digest:, approval_file:, approval_sha256:, public_key_file:, public_key_sha256:,
                                  dependency_axiom_permissions_digest: nil, protected_source_baseline_digest: nil)
      return unknown('TRUSTED_CHECKER_APPROVAL_PROVENANCE_MISSING', 'protected approval file, file digest, signing key, and key digest are required') unless
        approval_file.is_a?(String) && !approval_file.empty? && approval_sha256.to_s.match?(DIGEST) &&
        public_key_file.is_a?(String) && !public_key_file.empty? && public_key_sha256.to_s.match?(DIGEST)
      root = File.realpath(repository_root)
      real_file = File.realpath(approval_file)
      return rejected('TRUSTED_CHECKER_APPROVAL_NOT_EXTERNAL', 'checker approval must be stored outside the source checkout') if real_file == root || real_file.start_with?(root + File::SEPARATOR)
      real_key_file = File.realpath(public_key_file)
      return rejected('TRUSTED_CHECKER_KEY_NOT_EXTERNAL', 'checker approval key must be stored outside the source checkout') if real_key_file == root || real_key_file.start_with?(root + File::SEPARATOR)
      actual_file_digest = Digest::SHA256.file(real_file).hexdigest
      return rejected('TRUSTED_CHECKER_APPROVAL_DIGEST_MISMATCH', 'approval file differs from the protected approval-file digest') unless actual_file_digest == approval_sha256
      actual_key_digest = Digest::SHA256.file(real_key_file).hexdigest
      return rejected('TRUSTED_CHECKER_KEY_DIGEST_MISMATCH', 'approval signing key differs from its protected digest') unless actual_key_digest == public_key_sha256

      approval = JSON.parse(File.read(real_file), allow_duplicate_key: false)
      return rejected('TRUSTED_CHECKER_APPROVAL_INVALID', 'approval document must be an object') unless approval.is_a?(Hash)
      approval = stringify(approval)
      dependency_policy_required = Array(report['obligations']).any? do |item|
        item.is_a?(Hash) && !Array(item['dependency_ids']).empty?
      end
      if dependency_policy_required && !dependency_axiom_permissions_digest.to_s.match?(DIGEST)
        return unknown('DEPENDENCY_AXIOM_POLICY_BINDING_MISSING', 'protected release approval must bind the exact per-consumer dependency axiom policy')
      end
      required = %w[schema status approval_id issuer issued_at scope checker_digest checker_manifest_digest environment_digest targets policy_digest goal_digest expected_keys source_manifest signature]
      required << 'dependency_axiom_permissions_digest' if dependency_policy_required
      required << 'protected_source_baseline_digest' if protected_source_baseline_digest
      missing = required.reject { |key| approval.key?(key) }
      return rejected('TRUSTED_CHECKER_APPROVAL_INVALID', "approval fields missing: #{missing.join(', ')}") unless missing.empty?
      return rejected('TRUSTED_CHECKER_APPROVAL_INVALID', 'approval schema, status, and scope must authorize release_source') unless approval['schema'] == 1 && approval['status'] == 'APPROVED' && approval['scope'] == 'release_source'
      return rejected('TRUSTED_CHECKER_APPROVAL_INVALID', 'approval id, issuer, and issuance time are required') unless %w[approval_id issuer issued_at].all? { |key| approval[key].is_a?(String) && !approval[key].empty? }
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval checker digest differs from protected checker digest') unless approval['checker_digest'] == checker_digest
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval checker digest differs from the report') unless approval['checker_digest'] == report['checker_digest']
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval environment digest differs from the report or current executable identity') unless
        approval['environment_digest'] == report['environment_digest'] && report['environment_digest'] == RubyVow::Core.environment_digest
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval source, target, or contract policy differs from the report') unless
        approval['targets'].is_a?(Array) && approval['targets'].sort == report['target'].sort &&
        approval['policy_digest'] == report['policy_digest'] && approval['goal_digest'] == report['goal_digest'] &&
        string_set?(approval['expected_keys']) && approval['expected_keys'].sort == report['expected_keys'].sort
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval dependency axiom policy differs from the normalized build manifest') if
        dependency_policy_required && approval['dependency_axiom_permissions_digest'] != dependency_axiom_permissions_digest
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval protected source baseline differs from the external baseline pin') if
        protected_source_baseline_digest && approval['protected_source_baseline_digest'] != protected_source_baseline_digest

      checker_manifest_digest = checker_manifest_digest_for(root)
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval does not bind the current checker manifest') unless approval['checker_manifest_digest'] == checker_manifest_digest
      approved_sources = normalize_sources(approval['source_manifest'], root)
      report_sources = normalize_sources(report['input_manifest'], root)
      return rejected('TRUSTED_CHECKER_APPROVAL_MISMATCH', 'approval source digests differ from the report') unless approved_sources == report_sources
      signature = decode_signature(approval.fetch('signature'))
      signed_payload = approval.reject { |key, _value| key == 'signature' }
      public_key = OpenSSL::PKey.read(File.read(real_key_file))
      return rejected('TRUSTED_CHECKER_APPROVAL_SIGNATURE_INVALID', 'approval signature must be Ed25519') unless public_key.oid == 'ED25519'
      signed_bytes = canonical_json(signed_payload)
      return rejected('TRUSTED_CHECKER_APPROVAL_SIGNATURE_INVALID', 'approval signature verification failed') unless public_key.verify(nil, signature, signed_bytes)
      return rejected('TRUSTED_CHECKER_APPROVAL_CHANGED', 'approval file changed while it was being read') unless Digest::SHA256.file(real_file).hexdigest == actual_file_digest
      return rejected('TRUSTED_CHECKER_KEY_CHANGED', 'approval signing key changed while it was being read') unless Digest::SHA256.file(real_key_file).hexdigest == actual_key_digest

      { status: 'VALID', approval: {
        approval_id: approval['approval_id'], issuer: approval['issuer'], issued_at: approval['issued_at'],
        scope: approval['scope'], checker_digest: checker_digest,
        environment_digest: approval['environment_digest'],
        checker_manifest_digest: checker_manifest_digest, approval_file_sha256: actual_file_digest,
        approval_key_sha256: actual_key_digest,
        protected_source_baseline_digest: protected_source_baseline_digest,
        dependency_axiom_permissions_digest: dependency_policy_required ? dependency_axiom_permissions_digest : nil
      } }
    rescue Errno::ENOENT, JSON::ParserError, ArgumentError, OpenSSL::PKey::PKeyError => error
      rejected('TRUSTED_CHECKER_APPROVAL_INVALID', error.message)
    end

    def checker_manifest_digest_for(repository_root)
      require_relative 'core' unless defined?(RubyVow::Core::CHECKER_FILES)
      files = RubyVow::Core::CHECKER_FILES
      raise ArgumentError, 'checker manifest file list is unavailable' unless files.is_a?(Array) && !files.empty?
      records = files.uniq.sort.map do |relative|
        path = File.expand_path(relative, repository_root)
        raise ArgumentError, "checker manifest file missing: #{relative}" unless File.file?(path)
        { 'path' => relative, 'digest' => Digest::SHA256.file(path).hexdigest }
      end
      Digest::SHA256.hexdigest(JSON.generate(records))
    end

    def validate_candidate_axiom_audit(obligations, manifest)
      allowed = manifest['allowed_axiom_types']
      return rejected('AXIOM_POLICY_INVALID', 'allowed_axiom_types must be an object') unless allowed.is_a?(Hash)
      obligations.each do |item|
        return rejected('EXTERNAL_ASSUMPTIONS_PRESENT', "#{item['id']} has nonempty assumptions") unless item['assumptions'] == []
        return rejected('OBLIGATION_BASIS_INVALID', "#{item['id']} must state relative_to_tcb") unless item['basis'] == 'relative_to_tcb'
        used = item.dig('evidence', 'used_axioms')
        types = item.dig('evidence', 'approved_axiom_types')
        return rejected('AXIOM_AUDIT_MISSING', "#{item['id']} has no complete axiom audit") unless used.is_a?(Array) && types.is_a?(Hash)
        return rejected('AXIOM_AUDIT_INVALID', "#{item['id']} axiom names and types are malformed") unless string_set?(used) && types.all? { |name, type| name.is_a?(String) && type.is_a?(String) }
        return rejected('AXIOM_AUDIT_MISMATCH', "#{item['id']} top-level axiom list differs from its evidence") unless item['axioms'] == used
        used.each do |name|
          return rejected('AXIOM_UNAPPROVED', "unapproved axiom #{name} in #{item['id']}") unless allowed[name] && types[name] == allowed[name]
        end
        return rejected('AXIOM_TYPE_MISMATCH', "axiom types differ for #{item['id']}") unless used.all? { |name| types[name] == allowed[name] }
      end
      nil
    end

    def string_set?(value)
      value.is_a?(Array) && value.all? { |item| item.is_a?(String) && !item.empty? } && value.uniq.length == value.length
    end

    def manifest_records?(value)
      value.is_a?(Array) && value.all? do |entry|
        entry.is_a?(Hash) && entry['path'].is_a?(String) && !entry['path'].empty? &&
          entry['digest'].is_a?(String) && entry['digest'].match?(DIGEST)
      end
    end

    def canonical_json(value)
      normalized = case value
                   when Hash then value.keys.sort.to_h { |key| [key, canonical_value(value.fetch(key))] }
                   when Array then value.map { |item| canonical_value(item) }
                   else value
                   end
      JSON.generate(normalized)
    end

    # In the schema-defined root and method proof_environment objects, seconds
    # and source record the local replay budget/resolution only. Preserve every
    # other environment entry and every similarly named key at other paths.
    def full_k_replay_value(value)
      clone = deep_copy_for_replay(value)
      return clone unless clone.is_a?(Hash)

      strip_local_proof_budget = lambda do |environment|
        if environment.is_a?(Hash)
          environment.delete('seconds')
          environment.delete(:seconds)
          environment.delete('source')
          environment.delete(:source)
        end
      end
      strip_local_proof_budget.call(clone['proof_environment'] || clone[:proof_environment])
      methods = clone['methods'] || clone[:methods]
      Array(methods).each do |method|
        next unless method.is_a?(Hash)
        strip_local_proof_budget.call(method['proof_environment'] || method[:proof_environment])
      end
      clone
    end

    def deep_copy_for_replay(value)
      case value
      when Hash then value.to_h { |key, item| [key, deep_copy_for_replay(item)] }
      when Array then value.map { |item| deep_copy_for_replay(item) }
      else value
      end
    end

    def canonical_value(value)
      case value
      when Hash then value.keys.sort.to_h { |key| [key, canonical_value(value.fetch(key))] }
      when Array then value.map { |item| canonical_value(item) }
      else value
      end
    end

    def decode_signature(value)
      pattern = /\A(?:[A-Za-z0-9+\/]{4})*(?:[A-Za-z0-9+\/]{2}==|[A-Za-z0-9+\/]{3}=)?\z/
      raise ArgumentError, 'approval signature is not canonical Base64' unless value.is_a?(String) && value.match?(pattern)
      decoded = value.unpack1('m0')
      raise ArgumentError, 'approval signature is not canonical Base64' unless decoded && [decoded].pack('m0') == value
      raise ArgumentError, 'approval signature must contain 64 bytes' unless decoded.bytesize == 64
      decoded
    end

    def candidate_rejected(code, message)
      { status: 'CANDIDATE_REJECTED', valid: false, candidate_only: true,
        promotion_eligible: false, dependency_closure: [],
        errors: [{ code: code, message: message }] }
    end

    def normalize_sources(sources, root, candidate_source_root: nil)
      raise ArgumentError, 'source manifest must be a nonempty array' unless sources.is_a?(Array) && !sources.empty?
      allowed_roots = [File.realpath(root)]
      if candidate_source_root
        candidate_root = File.realpath(candidate_source_root)
        raise ArgumentError, 'candidate source root must be a directory' unless File.directory?(candidate_root)
        allowed_roots << candidate_root unless allowed_roots.include?(candidate_root)
      end
      normalized = sources.map do |entry|
        raise ArgumentError, 'source manifest entry is malformed' unless entry.is_a?(Hash) && entry['path'] && entry['digest']
        raw_path = entry['path'].to_s
        base_root = candidate_source_root ? File.realpath(candidate_source_root) : File.realpath(root)
        lexical = File.expand_path(raw_path, base_root)
        allowed_root = allowed_roots.select { |allowed| lexical.start_with?(allowed + File::SEPARATOR) }.max_by(&:length)
        raise ArgumentError, 'source path escapes trusted and candidate roots' unless allowed_root
        relative = lexical.delete_prefix(allowed_root + File::SEPARATOR)
        cursor = allowed_root
        relative.split(/[\\\/]/).each do |part|
          cursor = File.join(cursor, part)
          raise ArgumentError, "source path contains a symlink: #{cursor}" if File.lstat(cursor).symlink?
        end
        path = File.realpath(lexical)
        raise ArgumentError, 'source path escapes its permitted root' unless path.start_with?(allowed_root + File::SEPARATOR)
        raise ArgumentError, "source is not a regular file: #{path}" unless File.file?(path)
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
        kernel_assurances = %w[kernel_checked full_k_accept_sound_kernel_proof]
        full_k_binding = item['assurance'] == 'full_k_accept_sound_kernel_proof' &&
          item.dig('evidence', 'proof_producer') == 'full_k_accept_sound' &&
          item.dig('evidence', 'full_k_proof_digest').to_s.match?(DIGEST)
        return unknown('OBLIGATION_NOT_KERNEL_CHECKED', "#{item['id']} is not kernel checked Lean evidence") unless
          item['backend'] == 'lean' && (item['assurance'] == 'kernel_checked' || full_k_binding)
        return unknown('OBLIGATION_BASIS_INVALID', "#{item['id']} must state relative_to_tcb") unless item['basis'] == 'relative_to_tcb'
        return unknown('EXTERNAL_ASSUMPTIONS_PRESENT', "#{item['id']} depends on assumptions") unless item['assumptions'] == []
        used = item.dig('evidence', 'used_axioms')
        types = item.dig('evidence', 'approved_axiom_types')
        return rejected('AXIOM_AUDIT_MISSING', "#{item['id']} has no complete axiom audit") unless used.is_a?(Array) && types.is_a?(Hash)
        return rejected('AXIOM_AUDIT_MISMATCH', "#{item['id']} top-level axiom list differs from its evidence") unless item['axioms'] == used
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

    def report_source_digest(input_manifest)
      return nil unless manifest_records?(input_manifest)
      return input_manifest.first['digest'] if input_manifest.length == 1
      material = input_manifest.map { |item| "#{item['path']}\0#{item['digest']}" }.join("\n")
      Digest::SHA256.hexdigest(material)
    end

    def stringify(value)
      case value
      when Hash then value.to_h { |key, item| [key.to_s, stringify(item)] }
      when Array then value.map { |item| stringify(item) }
      else value
      end
    end

    def rejected(code, message)
      { status: 'REJECTED', valid: false, promotion_eligible: false,
        dependency_closure: [], errors: [{ code: code, message: message }] }
    end

    def unknown(code, message)
      { status: 'UNKNOWN', valid: false, promotion_eligible: false,
        dependency_closure: [], errors: [{ code: code, message: message }] }
    end

    def stale(code, message)
      { status: 'STALE', valid: false, promotion_eligible: false,
        dependency_closure: [], errors: [{ code: code, message: message }] }
    end
  end
end
