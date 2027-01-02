# frozen_string_literal: true

require 'digest'
require 'json'
require 'open3'
require 'rbconfig'
require 'timeout'
require 'prism'
require_relative 'version'

require_relative 'frontend/source'
require_relative 'build'
require_relative 'ir/expression'
require_relative 'verification/z3'
require_relative 'verification/process_runner'
require_relative 'verification/lean'
require_relative 'verification/transaction_contract'
require_relative 'verification/checker'
require_relative 'verification/termination'
require_relative 'verification/guarantees'
require_relative 'verification/stack_model'
require_relative 'verification/generic_parametric'
require_relative 'dependency_closure'
require_relative 'ir/ruby_flow'
require_relative 'analysis/types'
require_relative 'analysis/rbs_types'
require_relative 'analysis/override_checker'
require_relative 'analysis/enums'
require_relative 'analysis/finite_collections'
require_relative 'analysis/source_ownership'
require_relative 'analysis/call_preconditions'
require_relative 'analysis/effectful_equivalence'
require_relative 'analysis/offline_synthesis'
require_relative 'verification/k_correspondence'
require_relative 'verification/full_k_proof'
require_relative 'verification/loop_checker'
require_relative 'verification/state_checker'
require_relative 'runtime/ractor_ownership'

module RubyVow
  # The first independently replayable checker. It deliberately reports only
  # claims for which both the source and contract can be translated completely.
  module Core
    module_function

    class UniqueJSONObject < Hash
      def []=(key, value)
        raise JSON::ParserError, "duplicate JSON object key #{key}" if key?(key)
        super
      end
    end

    CHECKER_FILES = %w[
      lib/rubyvow/acceptance.rb lib/rubyvow/adapters/rubylemma.rb lib/rubyvow/build.rb lib/rubyvow/cli.rb
      lib/rubyvow/consumers.rb lib/rubyvow/core.rb lib/rubyvow/dependency_closure.rb
      lib/rubyvow/soundness/mutation_corpus.rb lib/rubyvow/soundness/protected_receipt.rb
      lib/rubyvow/soundness/protected_source_baseline.rb
      lib/rubyvow/evidence.rb lib/rubyvow/evidence_checker.rb lib/rubyvow/ledger.rb lib/rubyvow/lsp.rb
      lib/rubyvow/spec_diff.rb lib/rubyvow/spec_packages.rb lib/rubyvow/version.rb
      lib/rubyvow/rails/active_record.rb lib/rubyvow/rails/snapshot.rb
      lib/rubyvow/runtime/boundary.rb lib/rubyvow/runtime/resources.rb lib/rubyvow/runtime/result.rb
      lib/rubyvow/runtime/linear_resources.rb
      lib/rubyvow/runtime/proof_binding.rb
      lib/rubyvow/runtime/concurrency_model.rb lib/rubyvow/runtime/scheduler_replay.rb
      lib/rubyvow/runtime/ractor_ownership.rb
      lib/rubyvow/runtime/services.rb lib/rubyvow/runtime/tasks.rb
      lib/rubyvow/frontend/source.rb
      lib/rubyvow/ir/expression.rb lib/rubyvow/ir/ruby_flow.rb lib/rubyvow/ir/relational.rb
      lib/rubyvow/analysis/types.rb lib/rubyvow/analysis/rbs_types.rb lib/rubyvow/analysis/override_checker.rb
      lib/rubyvow/analysis/enums.rb lib/rubyvow/analysis/finite_collections.rb
      lib/rubyvow/analysis/source_ownership.rb
      lib/rubyvow/analysis/call_preconditions.rb
      lib/rubyvow/analysis/services.rb lib/rubyvow/analysis/linear_resources.rb lib/rubyvow/analysis/source_effects.rb lib/rubyvow/analysis/effect_inputs.rb lib/rubyvow/analysis/yield_counts.rb lib/rubyvow/analysis/ownership.rb
      lib/rubyvow/analysis/effectful_equivalence.rb lib/rubyvow/analysis/offline_synthesis.rb lib/rubyvow/analysis/property_cli.rb lib/rubyvow/analysis/trace_properties.rb
      lib/rubyvow/verification/checker.rb lib/rubyvow/verification/transaction_contract.rb
      lib/rubyvow/verification/loop_checker.rb
      lib/rubyvow/verification/state_checker.rb lib/rubyvow/verification/termination.rb
      lib/rubyvow/verification/generic_service.rb lib/rubyvow/verification/guarantees.rb lib/rubyvow/verification/stack_model.rb
      lib/rubyvow/verification/generic_service_replay.rb
      lib/rubyvow/verification/generic_parametric.rb
      lib/rubyvow/verification/full_k_proof.rb lib/rubyvow/verification/k_correspondence.rb lib/rubyvow/verification/lean.rb
      lib/rubyvow/verification/prism_bridge.rb
      lib/rubyvow/verification/z3.rb lib/rubyvow/verification/quarantine.rb lib/rubyvow/verification/recovery.rb
      lib/rubyvow/verification/process_runner.rb
      lean/RubyVow/KSemantics.lean lean/RubyVow/PrismBridge.lean lean/RubyVow/Soundness.lean
    ].freeze

    def self.identity
      Digest::SHA256.file(__FILE__).hexdigest
    end

    def checker_digest
      active = method(:check)
      source = active.source_location
      dispatch = [identity, active.owner.name || 'anonymous', File.basename(source[0]), source[1]].join(':')
      checker_digest_for(root: File.expand_path('../..', __dir__), dispatch: dispatch)
    end

    def checker_digest_for(root:, dispatch: 'RubyVow::Core')
      missing = CHECKER_FILES.reject { |rel| File.file?(File.join(root, rel)) }
      raise "CHECKER_INVENTORY_MISSING:#{missing.join(',')}" unless missing.empty?
      material = CHECKER_FILES.sort.map do |rel|
        "#{rel}:#{Digest::SHA256.file(File.join(root, rel)).hexdigest}"
      end
      Digest::SHA256.hexdigest(([dispatch] + material).join("\n"))
    end

    def apply_source_ownership_status(status, checks)
      return 'REFUTED' if checks.any? { |check| check[:status] == 'REFUTED' }
      return 'CONDITIONAL' if %w[PROVED SMT_VALID].include?(status) && checks.any? { |check| check[:status] != 'PROVED' }
      status
    end

    def apply_fetch_domain_status(status, checks)
      return status unless %w[PROVED SMT_VALID].include?(status)
      return 'REFUTED' if checks.any? { |check| check[:status] == 'REFUTED' }
      return 'UNKNOWN' if checks.any? { |check| check[:status] != 'PROVED' }
      status
    end
    def environment_digest
      lean_command = ENV['RUBYVOW_LEAN'] || File.join(ENV.fetch('USERPROFILE', ''), '.elan', 'toolchains', 'leanprover--lean4---v4.37.1', 'bin', 'lean.exe')
      lean_command = 'lean' unless ENV.key?('RUBYVOW_LEAN') || File.file?(lean_command)
      configured = {
        'RUBYVOW_Z3' => ENV.fetch('RUBYVOW_Z3', 'z3'),
        'RUBYVOW_LEAN' => lean_command,
        'RUBYLEMMA_ROOT' => ENV['RUBYLEMMA_ROOT'],
        'Z3_BIN' => ENV['Z3_BIN']
      }
      settings = configured.to_h do |key, value|
        identity = %w[RUBYVOW_Z3 RUBYVOW_LEAN Z3_BIN].include?(key) ? executable_identity(value) : nil
        [key, { value: value, executable: identity }]
      end
      Digest::SHA256.hexdigest(JSON.generate({ ruby: { version: RUBY_VERSION, executable: executable_identity(RbConfig.ruby) },
        prism: Prism::VERSION, settings: settings }))
    end

    def executable_identity(command)
      return nil unless command.is_a?(String) && !command.empty?
      direct = File.file?(command) ? command : nil
      if direct.nil?
        extensions = if File::ALT_SEPARATOR && File.extname(command).empty?
                       ENV.fetch('PATHEXT', '.COM;.EXE;.BAT;.CMD').split(';')
                     else
                       ['']
                     end
        ENV.fetch('PATH', '').split(File::PATH_SEPARATOR).each do |directory|
          candidate = extensions.lazy.map { |extension| File.join(directory, "#{command}#{extension}") }.find { |path| File.file?(path) }
          if candidate
            direct = candidate
            break
          end
        end
      end
      return { resolved: nil, sha256: nil } unless direct
      real = File.realpath(direct)
      { resolved: real, sha256: Digest::SHA256.file(real).hexdigest }
    rescue Errno::ENOENT, ArgumentError
      { resolved: nil, sha256: nil }
    end

    def check(path, source_path: nil, replay_candidate: false, candidate_root: nil,
              transaction_model: nil, transaction_input: nil, backend: nil, rbs_path: nil)
      backend = backend&.to_sym
      raise ArgumentError, "unknown verification backend: #{backend}" unless backend.nil? || %i[lean smt].include?(backend)
      candidate_root = File.realpath(candidate_root) if candidate_root
      source = File.binread(path)
      if candidate_root
        candidate_path = File.realpath(path)
        unless candidate_path.start_with?(candidate_root + File::SEPARATOR)
          raise ArgumentError, 'candidate source must remain inside the explicit candidate root'
        end
      end
      input = Frontend::Source.new(path, source, source_path: source_path).parse
      state_class_source = File.extname(path) == '.rbv' && source.match?(/^\s*verified\s+class\s+/)
      loop_source = File.extname(path) == '.rbv' &&
        source.match?(/^\s*total\s+def\s+sum\b/m) &&
        source.match?(/^\s*(?:while\b|[a-z_]\w*\.each_with_index\s+do\b)/m)
      source_parts = [[File.expand_path(path), source]]
      rbs_source = nil
      adjacent_rbs = Analysis::RBSTypes.sidecar_path(path)
      rbs_path ||= adjacent_rbs if adjacent_rbs && File.file?(adjacent_rbs)
      if rbs_path
        expected_rbs_path = adjacent_rbs
        raise ArgumentError, 'RBS input requires a .rb, .rbv, or .rbvs source' unless expected_rbs_path
        raise ArgumentError, 'RBS input must be the adjacent .rbs file for the checked source' unless File.expand_path(rbs_path) == File.expand_path(expected_rbs_path)
        if File.extname(path) == '.rbvs' && source_path && File.expand_path(source_path) != File.expand_path(path.sub(/\.rbvs\z/, '.rb'))
          raise ArgumentError, 'RBS input with .rbvs requires its adjacent .rb implementation'
        end
        rbs_source = File.binread(rbs_path)
      end
      if File.extname(path) == '.rbvs'
        implementation = source_path || path.sub(/\.rbvs\z/, '.rb')
        source_parts << [File.expand_path(implementation), input.implementation_source] if input.implementation_source
      end
      generic_manifest_path = path.sub(/\.(?:rbv|rbvs)\z/, '.services.json')
      generic_manifest_source = if input.methods.any? { |method| Array(method[:type_parameters]).any? }
                                  if input.methods.any? { |method| Array(method[:type_parameters]).any? { |parameter| parameter[:constraint] } }
                                  File.file?(generic_manifest_path) ? File.binread(generic_manifest_path) : nil
                                  end
                                end
      source_parts << [File.expand_path(generic_manifest_path), generic_manifest_source] if generic_manifest_source
      source_parts << [File.expand_path(rbs_path), rbs_source] if rbs_source
      digest = if source_parts.length == 1
                 Digest::SHA256.hexdigest(source_parts.first.last)
               else
                 Digest::SHA256.hexdigest(source_parts.map { |name, bytes| "#{name}\0#{Digest::SHA256.hexdigest(bytes)}" }.join("\n"))
               end
      transaction_manifest = []
      transaction_identity = ''
      if transaction_model || transaction_input
        model_digest = transaction_model.respond_to?(:schema_digest) ? transaction_model.schema_digest : nil
        transaction_input_digest = Digest::SHA256.hexdigest(JSON.generate(transaction_input))
        transaction_manifest << { path: 'rubyvow:transaction-model', digest: model_digest } if model_digest
        transaction_manifest << { path: 'rubyvow:transaction-input', digest: transaction_input_digest }
        transaction_identity = "#{model_digest}\0#{transaction_input_digest}"
      end
      obligations = []
      source_errors = if state_class_source
                        input.errors.reject { |e| e[:code] == 'UNSUPPORTED_BODY' }
                      elsif loop_source
                        input.errors.reject { |e| %w[UNSUPPORTED_BODY UNSUPPORTED_PARAMETERS UNKNOWN_TYPE].include?(e[:code]) }
                      else
                        input.errors
                      end
      errors = source_errors.map { |e| error(e[:code], e[:message], e[:line], e[:column]).merge(file: File.expand_path(path)) }
      if rbs_source
        implementation_source = input.implementation_source || (File.extname(path) == '.rb' ? source : nil)
        rbs_result = Analysis::RBSTypes.check(rbs_source, input.methods, implementation_source: implementation_source)
        errors.concat(rbs_result[:errors].map { |item| error(item[:code], item[:message], nil, nil).merge(file: File.expand_path(rbs_path)) })
      end
      override_source = input.implementation_source || source
      override_errors = Analysis::OverrideChecker.check(override_source, input.methods)
      override_error_file = if File.extname(path) == '.rbvs'
                              File.expand_path(source_path || path.sub(/\.rbvs\z/, '.rb'))
                            else
                              File.expand_path(path)
                            end
      errors.concat(override_errors.map do |item|
        error(item[:code], item[:message], item[:line], item[:column]).merge(file: override_error_file)
      end)
      state_result = if state_class_source && backend != :smt
                       Verification::StateChecker.new.check(source)
                     end
      if state_result
        obligations.concat(state_result[:obligations] || [])
        errors.concat((state_result[:errors] || []).map { |e| e.merge(file: File.expand_path(path)) })
      end
      loop_result = loop_source && backend != :smt ? Verification::LoopChecker.new.check(source) : nil
      if backend == :smt && (state_class_source || loop_source)
        errors << error('BACKEND_UNSUPPORTED_TARGET', 'The SMT backend does not cover state-class invariants or total-loop obligations', nil, nil)
      end
      if loop_result
        (loop_result[:obligations] || []).each do |obligation|
          obligation[:source_digest] = digest
          obligation[:artifact_digest] = Digest::SHA256.hexdigest(obligation.dig(:evidence, :lean_source).to_s)
        end
        obligations.concat(loop_result[:obligations] || [])
        errors.concat((loop_result[:errors] || []).map { |e| e.merge(file: File.expand_path(path)) })
      end
      finite_collection_checks = source_fetch_domain_checks(input.methods, source, path, digest, backend: backend)
      yield_contract_present = input.methods.any? do |method|
        (method[:mode] == 'verified' || method[:mode] == 'total') &&
          Array(method[:clauses]).any? { |clause| clause[:kind] == 'yields' }
      end
      checker_source = if !yield_contract_present
                         nil
                       elsif File.extname(path) == '.rbv'
                         begin
                           Build.erase(path, source, File.basename(path).sub(/\.rbv\z/, '.rb')).first
                         rescue StandardError
                           nil
                         end
                       else
                         input.implementation_source || source
                       end
      invalid_type_graph = input.errors.any? { |e| %w[UNKNOWN_TYPE CYCLIC_TYPE DUPLICATE_TYPE].include?(e[:code]) }
      input.methods.each do |method|
        next if invalid_type_graph
        # Verified scalar-state methods are normalized and checked by the
        # state adapter above. Running the ordinary expression checker on the
        # annotated state body duplicates the target and loses state clauses.
        next if state_class_source
        next if loop_source
        next unless method[:mode] == 'verified' || method[:mode] == 'total'
        next if Array(method[:type_parameters]).any?
        result = Verification::Checker.new(method, digest, path, transaction_model: transaction_model,
                                           transaction_input: transaction_input,
                                           source: checker_source || input.implementation_source || source, backend: backend).run
        obligations.concat(result[:obligations])
        errors.concat(result[:errors])
      end
      unless invalid_type_graph || state_class_source || loop_source
        obligations.concat(Analysis::CallPreconditions.new(methods: input.methods,
          source: input.implementation_source || source,
          source_digest: digest).run)
      end
      generic_result = generic_service_checks(input.methods, generic_manifest_source, digest, path,
                                              source: source, checker_source: checker_source,
                                              transaction_model: transaction_model,
                                              transaction_input: transaction_input, backend: backend)
      obligations.concat(generic_result[:obligations])
      errors.concat(generic_result[:errors])
      parametric_obligations = input.methods.flat_map do |method|
        type_parameters = Array(method[:type_parameters])
        next [] unless !type_parameters.empty? && type_parameters.all? { |parameter| parameter[:constraint].nil? }
        Verification::GenericParametric.new.check(method: method, source_digest: digest)
      end
      obligations.concat(parametric_obligations)
      # For RubyVow files, attach source-to-generated-Ruby correspondence
      # evidence for every target in the supported K subset. A target outside
      # K is recorded explicitly and never receives a translation proof.
      translation_checks = []
      source_ownership_checks = []
      if File.extname(path) == '.rbv' && !invalid_type_graph
        ownership_dialect = Frontend::Source.version_marker(source)&.dig(:version)
        input.methods.each do |method|
          if %w[1.2 2.0].include?(ownership_dialect) &&
             Analysis::SourceOwnership.applicable?(method: method, source: source, path: path)
            ownership_check = Analysis::SourceOwnership.analyze(method: method, source: source, path: path)
            source_ownership_checks << ownership_check.transform_keys(&:to_sym).merge(target: method[:target])
          end
          next unless method[:mode] == 'verified' || method[:mode] == 'total'
          if backend == :smt
            translation_checks << { target: method[:target], status: 'NOT_RUN', reason_codes: ['BACKEND_NOT_RUN'] }
            next
          end
          translated = Verification::KCorrespondence.new.check_frontend(source, target: method[:target], path: path)
          if translated[:obligations].empty?
            outside_k = Array(translated[:reason_codes]).include?('K_UNSUPPORTED') ||
              Array(translated.dig(:errors)).any? { |error| error[:code] == 'K_UNSUPPORTED' || error[:code].to_s.start_with?('FRONTEND_UNSUPPORTED_BODY') }
            translation_checks << {
              target: method[:target], status: outside_k ? 'OUTSIDE_K' : 'UNKNOWN',
              reason_codes: translated[:reason_codes] || ['K_TRANSLATION_UNKNOWN'],
              errors: translated[:errors] || []
            }
          else
            translation_checks << {
              target: method[:target], status: translated[:status],
              obligation_ids: translated[:obligations].map { |obligation| obligation[:id] },
              emitted_ruby_digests: translated[:obligations].map { |obligation| obligation.dig(:evidence, :emitted_ruby_digest) }.compact,
              obligations: translated[:obligations]
            }
          end
        end
      end
      translation_certificates = translation_certificates_for(translation_checks, digest)
      guarantee_classifications = input.methods.filter_map do |method|
        next unless %w[verified total].include?(method[:mode])
        target = method[:target].to_s
        clauses = Array(method[:clauses])
        exception_only = clauses.any? { |clause| clause[:kind] == 'fails' } &&
          clauses.none? { |clause| clause[:kind] == 'ensures' }
        target_obligations = obligations.select { |obligation| obligation[:id].to_s.start_with?("#{target}:") }
        requested = {
          type_safety: true,
          runtime_safety: true,
          normal_contract: !exception_only,
          exception_contract: clauses.any? { |clause| %w[fails ensures_on].include?(clause[:kind]) },
          termination: method[:mode] == 'total',
          effects: clauses.any? { |clause| %w[pure reads writes needs fails nondeterministic].include?(clause[:kind]) },
          no_raise: clauses.any? { |clause| clause[:kind] == 'no_raise' },
          translation: File.extname(path) == '.rbv'
        }
        evidence = {
          normal_contract: target_obligations.select { |obligation| obligation[:id].to_s.match?(/:ensures:\d+\z/) },
          exception_contract: target_obligations.select { |obligation| obligation[:id].to_s.include?(':ensures_on:') },
          termination: target_obligations.select { |obligation| obligation[:id].to_s.end_with?(':termination') },
          no_raise: target_obligations.select { |obligation| obligation[:id].to_s.end_with?(':no_raise') }
        }
        translation = translation_checks.find { |item| item[:target] == target }
        if translation
          certificate = translation_certificates.find { |item| item[:target] == target }
          evidence[:translation] = Array(translation[:obligations]).map do |obligation|
            row = obligation.dup
            row[:source_digest] = digest
            if certificate && certificate[:obligation_id] == row[:id]
              row[:spec_digest] = certificate[:certificate_digest]
              row[:artifact_digest] = certificate.dig(:artifact, :digest)
              row[:translation_certificate_digest] = certificate[:certificate_digest]
            end
            row
          end
        end
        # Only source-matched rows from this in-process checker run can back a
        # guarantee summary. Callers cannot supply these IDs through a report
        # field; translation additionally needs a generated per-target K cert.
        validated_evidence_ids = target_obligations.filter_map do |row|
          next unless row[:source_digest] == digest && row[:spec_digest].is_a?(String) &&
            row[:spec_digest].match?(/\A[0-9a-f]{64}\z/) && row[:evidence].is_a?(Hash) && !row[:evidence].empty?

          case row[:status]
          when 'PROVED'
            evidence_row = row[:evidence]
            row[:id] if row[:assurance] == 'kernel_checked' && row[:basis] == 'relative_to_tcb' &&
              evidence_row[:lean_valid] == true && evidence_row[:lean_source].is_a?(String) &&
              row[:artifact_digest] == Digest::SHA256.hexdigest(evidence_row[:lean_source])
          when 'SMT_VALID'
            evidence_row = row[:evidence]
            row[:id] if row[:basis] == 'relative_to_tcb' &&
              %w[solver_validated solver_validated_with_lean_model_proof].include?(row[:assurance]) &&
              (evidence_row.key?(:z3) || evidence_row[:lean_valid] == true)
          when 'CONDITIONAL'
            evidence_row = row[:evidence]
            assumptions = row[:assumptions]
            accepted_no_raise = row[:id].to_s.end_with?(':no_raise') &&
              row[:assurance] == 'finite_expression_tcb' && evidence_row[:body].is_a?(String) &&
              evidence_row[:calls].is_a?(Array)
            accepted_proof = evidence_row[:lean_valid] == true &&
              (evidence_row[:entry_exit_witness].is_a?(Hash) || evidence_row[:termination_proof].is_a?(Hash))
            row[:id] if assumptions.is_a?(Array) && !assumptions.empty? && (accepted_no_raise || accepted_proof)
          when 'REFUTED'
            row[:id] if row[:assurance] == 'independently_replayed_counterexample' && row[:counterexample].is_a?(Hash)
          end
        end
        validated_evidence_ids.concat(evidence[:translation].filter_map do |row|
          row[:id] if row[:translation_certificate_digest].is_a?(String) &&
            row[:translation_certificate_digest].match?(/\A[0-9a-f]{64}\z/)
        end) if evidence[:translation]
        classification = Verification::Guarantees.new.classify(requested: requested, evidence: evidence,
          id_prefix: "#{target}:guarantee", source_digest: digest,
          validated_evidence_ids: validated_evidence_ids)
        { target: target, obligations: classification[:obligations], not_requested: classification[:not_requested],
          unsupported_requests: classification[:unsupported_requests] }
      end
      if !state_result && !loop_result && input.methods.none? { |m| %w[verified total].include?(m[:mode]) }
        errors << error('NO_VERIFIED_TARGET', 'No verified or total method was found', nil, nil)
      end
      status = if obligations.any? { |o| o[:status] == 'REFUTED' }
                 'REFUTED'
               elsif state_result&.dig(:status) == 'ERROR' || loop_result&.dig(:status) == 'ERROR'
                 'ERROR'
                 elsif errors.any? { |e| %w[NO_VERIFIED_TARGET DUPLICATE_TARGET DUPLICATE_TYPE CYCLIC_TYPE ORPHAN_ANNOTATION UNKNOWN_CLAUSE INVALID_UTF8 RUBY_SYNTAX SOURCE_NOT_FOUND TARGET_NOT_FOUND UNKNOWN_TYPE INVALID_SIDECAR INVALID_ENUM INVALID_EFFECT_ROW CONTRADICTORY_PURE_EFFECT CONTRADICTORY_PRECONDITION NO_NORMAL_EXIT TYPE_MISMATCH NULLABLE_NOT_NARROWED MISSING_EXCEPTION_POST UNDECLARED_EXCEPTION NO_RAISE_VIOLATION CONTRADICTORY_EXIT_DECLARATION RUBYVOW_DIALECT_REQUIRED RUBYVOW_DIALECT_UNSUPPORTED RUBYVOW_VERSION_REQUIRED].include?(e[:code]) || e[:code].to_s.start_with?('STATE_', 'MODIFIES_', 'UNSUPPORTED_STATE_', 'OVERRIDE_') }
                 'ERROR'
               elsif errors.any? || obligations.empty?
                 'UNKNOWN'
               elsif obligations.all? { |o| o[:status] == 'PROVED' }
                 'PROVED'
               elsif obligations.all? { |o| o[:status] == 'SMT_VALID' }
                 'SMT_VALID'
               elsif obligations.any? { |o| o[:status] == 'CONDITIONAL' }
                 'CONDITIONAL'
               else
                 'UNKNOWN'
               end
      fetch_domain_refuted = finite_collection_checks.any? { |check| check[:status] == 'REFUTED' }
      fetch_domain_unresolved = finite_collection_checks.any? { |check| check[:status] != 'PROVED' }
      status = apply_fetch_domain_status(status, finite_collection_checks)
      if status == 'PROVED' && translation_checks.any? { |item| item[:status] != 'PROVED' }
        status = 'CONDITIONAL'
      end
      status = apply_source_ownership_status(status, source_ownership_checks)
      translation_coverage_targets = input.methods.filter_map do |method|
        method[:target] if %w[verified total].include?(method[:mode])
      end.sort
      checked_translation_targets = translation_checks.map { |item| item[:target] }
      translation_coverage_complete = !translation_coverage_targets.empty? &&
        checked_translation_targets.length == translation_coverage_targets.length &&
        checked_translation_targets.uniq.length == checked_translation_targets.length &&
        checked_translation_targets.sort == translation_coverage_targets
      translation_proved = translation_coverage_complete && translation_checks.all? { |item| item[:status] == 'PROVED' }
      goal_material = {
        'targets' => obligations.map { |o| o[:id].to_s.sub(/:(?:ensures(?:_on)?|termination|verification|exception|call_precondition)(?::.*)?\z/, '') }.uniq.sort,
        'goals' => obligations.map { |o| { 'id' => o[:id], 'claim' => o[:claim] } }.sort_by { |o| o['id'].to_s }
      }
      report = {
        schema: 3, run_id: Digest::SHA256.hexdigest("#{path}\0#{digest}\0#{identity}\0#{transaction_identity}\0#{backend}")[0, 24],
        verification_backend: backend&.to_s,
        target: (state_class_source ? [] : input.methods.map { |m| m[:target] }) + (state_result&.dig(:target) || []) + (loop_result ? ['sum'] : []), policy_digest: digest,
        enum_declarations: (input.enums || {}).transform_values { |declaration| { variants: declaration.variants, digest: declaration.digest } },
        input_manifest: source_parts.map { |name, bytes| { path: name, digest: Digest::SHA256.hexdigest(bytes) } } + transaction_manifest,
        expected_keys: obligations.map { |o| o[:id] }, checked_keys: obligations.select { |o| o[:status] != 'UNKNOWN' }.map { |o| o[:id] },
        goal_digest: Digest::SHA256.hexdigest(JSON.generate(goal_material)),
        proof_ref: obligations.map { |o| { obligation_id: o[:id], artifact_digest: o[:artifact_digest] } },
        obligations: obligations, status: status, errors: errors,
        guarantee_classifications: guarantee_classifications,
        finite_collection_checks: finite_collection_checks,
        translation_checks: translation_checks,
        source_ownership_checks: source_ownership_checks,
        translation_certificates: translation_certificates,
        translation_coverage_targets: translation_coverage_targets,
        translation_coverage_complete: translation_coverage_complete,
        translation_proved: translation_proved,
        translation_complete: translation_proved,
        independent_checker: false, complete: false,
        reason_codes: (errors.map { |e| e[:code] } +
          (fetch_domain_refuted ? ['RV14_FETCH_KEY_ABSENT'] : []) +
          (fetch_domain_unresolved && !fetch_domain_refuted ? ['RV14_FETCH_DOMAIN_UNKNOWN'] : []) +
          (translation_checks.any? { |item| item[:status] == 'OUTSIDE_K' } ? ['K_TRANSLATION_OUTSIDE_SCOPE'] : []) +
          source_ownership_checks.filter_map { |check| "RV17_OWNERSHIP_#{check[:status]}" if check[:status] != 'PROVED' }).uniq,
        environment_digest: environment_digest,
        checker_digest: checker_digest,
        tcb: ['Prism parser', 'RubyVow source lowering', 'Z3 executable'] + (backend == :smt ? [] : ['Lean kernel']) + ['CRuby parser correspondence'] +
          (input.records.nil? || input.records.empty? ? [] : ['CRuby Data.define ordered immutable record semantics']),
        replay_result: 'not_applicable'
      }
      report[:status] = 'ERROR' if generic_result[:input_invalid]
      if replay_candidate && File.extname(path) == '.rbv' && !state_result && !loop_result && errors.empty? &&
          status == 'SMT_VALID' && !obligations.empty? && obligations.all? { |item| item[:status] == 'SMT_VALID' && item.dig(:evidence, :lean_valid) == true }
        begin
          require_relative 'evidence_checker'
          independent_result = EvidenceChecker.verify_isolated(path, report)
        rescue StandardError => error
          independent_result = { valid: false, errors: ["INDEPENDENT_CHECKER_ERROR:#{error.class}:#{error.message}"] }
        end
        report[:candidate_replay] = candidate_replay_summary(independent_result)
      end
      report[:translation_certificate_replay] = replay_translation_certificates(path, report, candidate_root: candidate_root) if replay_candidate
      report
    rescue Errno::ENOENT => e
      { schema: 3, target: [], obligations: [], status: 'UNKNOWN', errors: [error('INPUT_NOT_FOUND', e.message, nil, nil)], reason_codes: ['INPUT_NOT_FOUND'] }
    rescue StandardError => e
      { schema: 3, target: [], obligations: [], status: 'UNKNOWN', errors: [error('CHECKER_ERROR', "#{e.class}: #{e.message}", nil, nil)], reason_codes: ['CHECKER_ERROR'] }
    end

    # RV14 fetch-domain evidence is deliberately kept beside, not inside, the
    # method-contract obligations. A local key-membership proof cannot prove
    # the method's return value, effects, exceptions, or surrounding control flow.
    def generic_service_checks(methods, manifest_source, source_digest, path, source:, checker_source:,
                               transaction_model:, transaction_input:, backend:)
      generic_methods = methods.select do |method|
        Array(method[:type_parameters]).any? { |parameter| parameter[:constraint] }
      end
      return { obligations: [], errors: [] } if generic_methods.empty?
      unless manifest_source
        return { obligations: generic_methods.map do |method|
          { id: "#{method[:target]}:generic_instantiation", claim: 'each constrained type variable is checked for every concrete instantiation',
            status: 'UNKNOWN', scope: 'generic service instantiation', requested_scope: 'generic service instantiation', backend: 'none', assurance: 'unknown',
            basis: nil, axioms: [], assumptions: [], trusted_components: [], dependency_ids: [],
            source_digest: source_digest, evidence: nil, counterexample: nil,
            reason_codes: ['GENERIC_SERVICE_MANIFEST_MISSING'] }
        end, errors: [] }
      end
      begin
        manifest = JSON.parse(manifest_source, object_class: UniqueJSONObject, allow_duplicate_key: false)
      rescue JSON::ParserError => error
        return generic_manifest_input_error(generic_methods, source_digest,
          'GENERIC_SERVICE_MANIFEST_INVALID', error.message)
      end
      unless manifest.is_a?(Hash) && manifest['schema'] == 1 && manifest['bindings'].is_a?(Array)
        return generic_manifest_input_error(generic_methods, source_digest,
          'GENERIC_SERVICE_MANIFEST_INVALID', 'generic service manifest must be an object with schema 1 and a bindings array')
      end

      parsed = manifest['bindings']
      malformed = parsed.each_with_index.find do |binding, _index|
        next true unless binding.is_a?(Hash)
        required_strings = %w[method_target type_parameter type]
        next true unless required_strings.all? { |key| binding[key].is_a?(String) && !binding[key].empty? }
        service = binding['service']
        next true unless service.is_a?(Hash)
        operation = service['operation']
        operations = service['operations']
        implementations = service['implementations']
        operation_shape = lambda do |row|
          row.is_a?(Hash) && row['parameters'].is_a?(Array) &&
            row['parameters'].all? { |parameter| parameter.is_a?(Hash) && parameter['name'].is_a?(String) && parameter['type'].is_a?(String) } &&
            row['return_type'].is_a?(String) && row['requires'].is_a?(Array) && row['requires'].all? { |clause| clause.is_a?(String) } &&
            row['ensures'].is_a?(Array) && row['ensures'].all? { |clause| clause.is_a?(String) } && row['effects'].is_a?(Hash) &&
            %w[reads writes fails].all? { |kind| row['effects'][kind].is_a?(Array) && row['effects'][kind].all? { |effect| effect.is_a?(String) } }
        end
        implementation_shape = implementations.is_a?(Hash) && implementations.all? do |type, rows|
          type.is_a?(String) && rows.is_a?(Hash) && rows.all? do |name, row|
            name.is_a?(String) && row.is_a?(Hash) && operation_shape.call(row) &&
              (!row.key?('source_binding') || row['source_binding'].is_a?(Hash)) &&
              (!row.key?('law_evidence') || (row['law_evidence'].is_a?(Hash) &&
                (!row['law_evidence'].key?('lean_source') || row['law_evidence']['lean_source'].is_a?(String))))
          end
        end
        !(service['name'].is_a?(String) && !service['name'].empty? &&
          operation.is_a?(String) && !operation.empty? &&
          operations.is_a?(Hash) && operations.key?(operation) && operation_shape.call(operations[operation]) &&
          implementation_shape)
      end
      if malformed
        index = malformed.last
        error = Core.error('GENERIC_SERVICE_BINDING_INVALID',
          "generic service binding row #{index + 1} must name a method target, type variable, concrete type, and complete service operation", nil, nil)
        return generic_manifest_input_error(generic_methods, source_digest, error[:code], error[:message])
      end
      duplicates = parsed.group_by { |binding| [binding['method_target'], binding['type_parameter'], binding['type']] }.any? { |_key, rows| rows.length > 1 }
      if duplicates
        return generic_manifest_input_error(generic_methods, source_digest,
          'GENERIC_SERVICE_BINDING_DUPLICATE', 'generic service manifest repeats an instantiation binding')
      end
      obligations = []
      errors = []
      seen = []
      parsed.each do |binding|
        unless binding.is_a?(Hash)
          errors << Core.error('GENERIC_SERVICE_BINDING_INVALID', 'generic service binding must be an object', nil, nil)
          next
        end
        method = generic_methods.find { |candidate| candidate[:target] == binding['method_target'] }
        parameter_name = binding['type_parameter']
        parameter = method && Array(method[:type_parameters]).find { |item| item[:name] == parameter_name }
        type_name = binding['type']
        service = deep_symbolize(binding['service'])
        if !method || !parameter || parameter[:constraint].to_s != service&.dig(:name).to_s || !type_name.is_a?(String)
          obligations << generic_unknown_obligation(binding['method_target'].to_s, type_name.to_s, source_digest,
            'GENERIC_SERVICE_BINDING_MISMATCH', 'manifest binding does not match a method type variable and its declared service')
          next
        end
        seen << [method[:target], parameter_name, type_name]
        implementation_target = service.dig(:implementations, type_name.to_sym, service[:operation].to_sym, :source_binding, :target)
        concrete_method = methods.find { |candidate| candidate[:target] == implementation_target && %w[verified total].include?(candidate[:mode]) }
        unless concrete_method
          obligations << generic_unknown_obligation(method[:target], type_name, source_digest,
            'GENERIC_SERVICE_IMPLEMENTATION_MISSING', 'service implementation target must name a parsed verified or total method')
          next
        end
        # Bind the implementation to the .rbv source bytes only. The manifest
        # is separately included in the overall run digest, avoiding a
        # self-referential digest that would make a manifest impossible to build.
        implementation_source_digest = Digest::SHA256.hexdigest(source.to_s.b)
        computed_binding = generic_method_source_binding(concrete_method, implementation_source_digest)
        operation = service.dig(:implementations, type_name.to_sym, service[:operation].to_sym)
        unless generic_service_operation_matches_source?(operation, concrete_method, parameter_name, type_name)
          errors << Core.error('GENERIC_SERVICE_IMPLEMENTATION_CONTRACT_MISMATCH',
            'service operation contract does not match the parsed concrete method contract', concrete_method[:header_line], 0)
          obligations << generic_unknown_obligation(method[:target], type_name, source_digest,
            'GENERIC_SERVICE_IMPLEMENTATION_CONTRACT_MISMATCH', 'service operation contract differs from concrete source contract')
          next
        end
        instance_result = Verification::GenericService.new.check(method: method,
          instantiation: { type: type_name }, service: service, source_binding: computed_binding)
        if Array(instance_result[:errors]).any? { |item| item[:code] == 'GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH' }
          errors << Core.error('GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH',
            'service evidence is not bound to the parsed concrete implementation', concrete_method[:header_line], 0)
          obligations << generic_unknown_obligation(method[:target], type_name, source_digest,
            'GENERIC_SERVICE_IMPLEMENTATION_BINDING_MISMATCH', 'service evidence is not bound to the parsed concrete implementation')
          next
        end
        service_obligations = Array(instance_result[:obligations]).map do |item|
          item.merge(id: "#{method[:target]}[#{type_name}]:#{item[:class] || 'service'}",
            claim: "#{parameter_name}=#{type_name} satisfies the #{service[:name]} #{item[:class] || 'service'} obligation",
            scope: 'generic service instantiation', requested_scope: 'generic service instantiation', backend: 'lean', assurance: item[:status] == 'CONDITIONAL' ? 'kernel_checked_instantiated_service' : 'unknown',
            axioms: Array(instance_result.dig(:evidence, :used_axioms)), assumptions: instance_result[:assumptions] || [],
            trusted_components: ['RubyVow generic service adapter', 'parsed concrete implementation source', 'Lean kernel'],
            dependency_ids: [], source_digest: source_digest, artifact_digest: instance_result.dig(:evidence, :artifact_digest),
            evidence: instance_result[:evidence], counterexample: nil)
        end
        if instance_result[:status] == 'CONDITIONAL'
          specialized = specialize_generic_method(method, parameter_name, type_name)
          method_result = Verification::Checker.new(specialized, source_digest, path,
            transaction_model: transaction_model, transaction_input: transaction_input,
            source: checker_source, backend: backend).run
          method_result[:obligations].each do |item|
            item[:id] = "#{item[:id]}[generic:#{type_name}]"
            item[:claim] = "#{parameter_name}=#{type_name}: #{item[:claim]}"
            item[:source_digest] = source_digest
          end
          service_obligations.concat(method_result[:obligations])
          errors.concat(method_result[:errors])
        end
        obligations.concat(service_obligations)
        errors.concat(Array(instance_result[:errors]).map { |item| Core.error(item[:code], item[:message], nil, nil) })
      end
      generic_methods.each do |method|
        Array(method[:type_parameters]).select { |parameter| parameter[:constraint] }.each do |parameter|
          next if seen.any? { |target, name, _type| target == method[:target] && name == parameter[:name] }
          obligations << generic_unknown_obligation(method[:target], parameter[:name], source_digest,
            'GENERIC_SERVICE_INSTANTIATION_MISSING', 'type variable has no concrete service instantiation in the manifest')
        end
      end
      { obligations: obligations, errors: errors }
    rescue StandardError => error
      { obligations: [], errors: [Core.error('GENERIC_SERVICE_CHECK_ERROR', "#{error.class}: #{error.message}", nil, nil)] }
    end

    def generic_manifest_input_error(generic_methods, source_digest, code, message)
      obligations = Array(generic_methods).flat_map do |method|
        Array(method[:type_parameters]).select { |parameter| parameter[:constraint] }.map do |parameter|
          generic_unknown_obligation(method[:target], parameter[:name], source_digest,
            code, 'generic service manifest is malformed')
        end
      end
      { obligations: obligations, errors: [Core.error(code, message, nil, nil)], input_invalid: true }
    end

    def generic_method_source_binding(method, source_digest)
      contract = { target: method[:target], params: method[:params], return_type: method[:return_type], clauses: method[:clauses] }
      { target: method[:target], source_digest: source_digest,
        body_digest: Digest::SHA256.hexdigest(method[:body].to_s.b),
        contract_digest: Digest::SHA256.hexdigest(JSON.generate(contract)),
        source_body: method[:body].to_s, parameter_names: method[:params].map { |parameter| parameter[:name] } }
    end

    def generic_service_operation_matches_source?(operation, method, variable, concrete_type)
      return false unless operation.is_a?(Hash)
      expected_parameters = method[:params].map { |parameter| { name: parameter[:name], type: parameter[:type] } }
      declared_parameters = Array(operation[:parameters]).map do |parameter|
        { name: parameter[:name], type: parameter[:type].to_s.gsub(/\b#{Regexp.escape(variable)}\b/, concrete_type) }
      end
      return false unless declared_parameters == expected_parameters
      return false unless operation[:return_type].to_s.gsub(/\b#{Regexp.escape(variable)}\b/, concrete_type) == method[:return_type]
      requires = Array(method[:clauses]).select { |clause| clause[:kind] == 'requires' }.map { |clause| clause[:text] }
      ensures = Array(method[:clauses]).select { |clause| clause[:kind] == 'ensures' }.map { |clause| clause[:text] }
      return false unless Array(operation[:requires]) == requires && Array(operation[:ensures]) == ensures
      effects = { 'reads' => [], 'writes' => [], 'fails' => [] }
      Array(method[:clauses]).each do |clause|
        next unless effects.key?(clause[:kind])
        effects[clause[:kind]] = clause[:text] == 'none' ? [] : clause[:text].to_s.split(',').map(&:strip).sort
      end
      declared_effects = operation[:effects].to_h { |key, value| [key.to_s, Array(value).map(&:to_s).sort] }
      effects == declared_effects.sort.to_h
    end

    def deep_symbolize(value)
      case value
      when Hash then value.to_h { |key, item| [key.to_sym, deep_symbolize(item)] }
      when Array then value.map { |item| deep_symbolize(item) }
      else value
      end
    end

    def specialize_generic_method(method, variable, concrete)
      specialized = Marshal.load(Marshal.dump(method))
      specialized[:target] = "#{method[:target]}[#{concrete}]"
      specialized[:params].each { |parameter| parameter[:type] = parameter[:type].gsub(/\b#{Regexp.escape(variable)}\b/, concrete) }
      specialized[:return_type] = specialized[:return_type].gsub(/\b#{Regexp.escape(variable)}\b/, concrete)
      specialized[:clauses].each do |clause|
        clause[:text] = clause[:text].gsub(/\b#{Regexp.escape(variable)}\b/, concrete) if clause[:text].is_a?(String)
      end
      specialized[:type_parameters] = []
      specialized[:service_constraints] = []
      specialized
    end

    def generic_unknown_obligation(target, instantiation, source_digest, code, message)
      { id: "#{target}[#{instantiation}]:generic_service", claim: message, status: 'UNKNOWN',
        scope: 'generic service instantiation', requested_scope: 'generic service instantiation', backend: 'none', assurance: 'unknown', basis: nil,
        axioms: [], assumptions: [], trusted_components: [], dependency_ids: [], source_digest: source_digest,
        evidence: nil, counterexample: nil, reason_codes: [code] }
    end

    # RV14 fetch-domain evidence is deliberately kept beside, not inside, the
    def source_fetch_domain_checks(methods, source, path, source_digest, backend: nil)
      return [] unless File.extname(path) == '.rbv'
      dialect = Frontend::Source.version_marker(source)&.dig(:version)
      return [] unless dialect && Frontend::Source::DIALECT_LEVEL.fetch(dialect, -1) >= Frontend::Source::DIALECT_LEVEL.fetch('1.1')

      checker = Verification::Lean.new
      Array(methods).flat_map do |method|
        body = method[:body].to_s
        parsed = Prism.parse(body)
        next [] unless parsed.success?
        fetch_nodes = []
        visit = lambda do |node|
          if node.is_a?(Prism::CallNode) && node.name == :fetch
            fetch_nodes << node
          end
          node.child_nodes.compact.each { |child| visit.call(child) }
        end
        parsed.value.child_nodes.compact.each { |node| visit.call(node) }
        fetch_nodes.map do |node|
          expression_source = node.location.slice
          expression = Analysis::FiniteCollections::Expression.new(expression_source)
          if backend == :smt
            next({ target: method[:target], status: 'UNKNOWN', scope: 'source-derived literal Map key-domain membership',
              complete: false, whole_contract_proved: false, promotion_eligible: false,
              reason_codes: ['BACKEND_NOT_RUN'], source_digest: source_digest,
              method_body_digest: Digest::SHA256.hexdigest(body.b), expression_digest: Digest::SHA256.hexdigest(expression_source.b),
              location: { line: method[:body_line].to_i + node.location.start_line - 1, column: node.location.start_column } })
          end
          evidence = expression.fetch_domain_report(lean_checker: checker)
          replay = expression.replay_fetch_domain_report(expression_source, evidence, lean_checker: checker)
          {
            target: method[:target], status: replay['status'],
            scope: replay['scope'], complete: replay['complete'],
            whole_contract_proved: false, promotion_eligible: false,
            source_digest: source_digest,
            method_body_digest: Digest::SHA256.hexdigest(body.b),
            expression_digest: Digest::SHA256.hexdigest(expression_source.b),
            location: { line: method[:body_line].to_i + node.location.start_line - 1,
                        column: node.location.start_column },
            evidence: replay
          }
        rescue StandardError => error
          {
            target: method[:target], status: 'UNKNOWN',
            scope: 'source-derived literal Map key-domain membership', complete: false,
            whole_contract_proved: false, promotion_eligible: false,
            source_digest: source_digest,
            method_body_digest: Digest::SHA256.hexdigest(body.b),
            expression_digest: Digest::SHA256.hexdigest(node.location.slice.to_s.b),
            location: { line: method[:body_line].to_i + node.location.start_line - 1,
                        column: node.location.start_column },
            errors: [{ code: 'FETCH_DOMAIN_ANALYSIS_FAILED', message: "#{error.class}: #{error.message}" }]
          }
        end
      end
    end

    def candidate_replay_summary(independent_result)
      summary = {
        status: independent_result[:valid] == true ? 'CANDIDATE_REPLAYED' : 'CANDIDATE_REJECTED',
        valid: independent_result[:valid] == true,
        checker_digest: Digest::SHA256.file(File.expand_path('evidence_checker.rb', __dir__)).hexdigest,
        errors: Array(independent_result[:errors])
      }
      timeout_budget = independent_result[:timeout_budget_seconds]
      lean_budget = independent_result[:lean_timeout_seconds]
      timeout_source = independent_result[:timeout_source]
      summary[:timeout_budget_seconds] = timeout_budget if timeout_budget.is_a?(Integer) && timeout_budget.between?(1, 630)
      summary[:lean_timeout_seconds] = lean_budget if lean_budget.is_a?(Integer) && lean_budget.between?(90, 600)
      if %w[default explicit_lean_plus_grace explicit_outer].include?(timeout_source)
        summary[:timeout_source] = timeout_source
      end
      summary
    end
    private_class_method :candidate_replay_summary

    # A K certificate is per-target, bound to the exact source body, Lean
    # source, and reparsed emitted Ruby bytes. It remains conditional and can
    # never grant release authority by itself.
    def translation_certificates_for(checks, source_digest)
      checks.filter_map do |check|
        obligation = Array(check[:obligations]).one? ? check[:obligations].first : nil
        evidence = obligation && obligation[:evidence]
        next unless check[:status] == 'CONDITIONAL' && obligation && evidence.is_a?(Hash)
        next unless evidence[:lean_valid] == true && evidence[:emitted_ruby_reparsed] == true
        proof_source = evidence[:lean_source]
        artifact_bytes = evidence[:emitted_ruby]
        translation_source = evidence[:translation_source_ruby]
        translation_source_digest = evidence[:translation_source_ruby_digest]
        next unless proof_source.is_a?(String) && artifact_bytes.is_a?(String) && translation_source.is_a?(String)
        next unless Digest::SHA256.hexdigest(translation_source) == translation_source_digest
        artifact_digest = Digest::SHA256.hexdigest(artifact_bytes)
        next unless evidence[:emitted_ruby_digest] == artifact_digest && evidence[:reparsed_artifact_digest] == artifact_digest

        certificate = {
          schema: 1, status: 'K_CERTIFICATE_READY', promotion_eligible: false,
          target: check[:target], obligation_id: obligation[:id], scope: obligation[:scope],
          source: { digest: source_digest, body_digest: evidence[:source_body_digest], k_ast_digest: evidence[:source_k_ast_digest],
                    normalized_ruby: translation_source, normalized_ruby_digest: translation_source_digest,
                    node_certificate: evidence[:translation_node_certificate],
                    node_certificate_digest: evidence[:translation_node_certificate_digest],
                    node_certificate_error: evidence[:translation_node_certificate_error],
                    node_certificate_status: evidence[:translation_node_certificate_status] },
          proof: { source: proof_source, digest: Digest::SHA256.hexdigest(proof_source),
                   kernel_valid: true, used_axioms: evidence[:used_axioms] || [],
                   approved_axiom_types: evidence[:approved_axiom_types] || {} },
          artifact: { bytes: artifact_bytes, digest: artifact_digest,
                      reparsed_digest: evidence[:reparsed_artifact_digest], body_digest: evidence[:emitted_body_digest],
                      target: evidence[:emitted_target] },
          assumptions: obligation[:assumptions], tcb: obligation[:trusted_components] || []
        }
        certificate[:certificate_digest] = Digest::SHA256.hexdigest(JSON.generate(canonical_json_material(certificate)))
        certificate
      end
    end

    def canonical_json_material(value)
      case value
      when Hash
        keys = value.keys.map(&:to_s)
        raise ArgumentError, 'certificate contains colliding string/symbol keys' unless keys.uniq.length == keys.length
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_json_material(value.fetch(key))] }
      when Array then value.map { |item| canonical_json_material(item) }
      else value
      end
    end

    # Reuse the release candidate checker as a non-promoting independent
    # replay. Its source checker runs in an isolated process; its translation
    # checker regenerates each K proof and exact Ruby artifact from the source.
    def replay_translation_certificates(path, report, candidate_root: nil)
      certificates = Array(report[:translation_certificates])
      checks = Array(report[:translation_checks])
      targets = Array(report[:target])
      unless certificates.all? { |item| item.is_a?(Hash) } && checks.all? { |item| item.is_a?(Hash) }
        return { status: 'REJECTED', candidate_only: true, promotion_eligible: false,
                 errors: [{ code: 'K_CERTIFICATE_FIELDS', message: 'translation checks and certificates must be objects' }] }
      end
      certificate_targets = certificates.map { |item| item[:target] || item['target'] }
      check_targets = checks.map { |item| item[:target] || item['target'] }
      unless targets.all? { |item| item.is_a?(String) && !item.empty? } &&
          certificate_targets.all? { |item| item.is_a?(String) && !item.empty? } &&
          check_targets.all? { |item| item.is_a?(String) && !item.empty? }
        return { status: 'REJECTED', candidate_only: true, promotion_eligible: false,
                 errors: [{ code: 'K_CERTIFICATE_TARGET_INVALID', message: 'source, check, and certificate targets must be nonempty strings' }] }
      end
      if targets.uniq.length != targets.length || certificate_targets.uniq.length != certificate_targets.length || check_targets.uniq.length != check_targets.length
        return { status: 'REJECTED', candidate_only: true, promotion_eligible: false,
                 errors: [{ code: 'K_CERTIFICATE_DUPLICATE_TARGET', message: 'source, check, and certificate target ids must be unique' }] }
      end
      unless !targets.empty? && certificates.length == targets.length && checks.length == targets.length &&
          certificate_targets.sort == targets.sort && check_targets.sort == targets.sort
        return { status: 'NOT_RUN', promotion_eligible: false, errors: [{ code: 'K_CERTIFICATE_COVERAGE', message: 'every target must have exactly one supported K certificate' }] }
      end
      regenerated_certificates = translation_certificates_for(checks, report[:policy_digest] || report['policy_digest'])
      expected_by_target = regenerated_certificates.to_h { |item| [item[:target], item] }
      certificate_mismatch = certificates.any? do |item|
        target = item[:target] || item['target']
        supplied_digest = item[:certificate_digest] || item['certificate_digest']
        material = item.reject { |key, _value| key.to_s == 'certificate_digest' }
        expected = expected_by_target[target]
        expected_material = expected&.reject { |key, _value| key.to_s == 'certificate_digest' }
        supplied_digest != Digest::SHA256.hexdigest(JSON.generate(canonical_json_material(material))) ||
          expected.nil? || canonical_json_material(material) != canonical_json_material(expected_material)
      end
      if certificate_mismatch || expected_by_target.length != certificates.length
        return { status: 'REJECTED', candidate_only: true, promotion_eligible: false,
                 errors: [{ code: 'K_CERTIFICATE_MISMATCH', message: 'per-target certificate content, proof, or emitted bytes differ from regenerated translation evidence' }] }
      end

      root = File.expand_path('../..', __dir__)
      manifest = {
        schema: 1, artifact_kind: 'release_source', synthetic_fixture: false,
        targets: targets, source_manifest: report[:input_manifest], expected_keys: report[:expected_keys],
        generated_artifacts: certificates.map do |certificate|
          { target: certificate[:target], path: "generated/#{Digest::SHA256.hexdigest(certificate[:target])[0, 16]}.rb",
            digest: certificate.dig(:artifact, :digest) }
        end,
        allowed_axiom_types: Verification::Lean::APPROVED_AXIOM_TYPES
      }
      replay = DependencyClosure.replay_candidate(report: report, manifest: manifest, repository_root: root,
        candidate_source_root: candidate_root)
      { status: replay[:status], candidate_only: replay[:candidate_only] == true,
        promotion_eligible: false, replay_digest: replay[:replay_digest],
        certificate_digests: certificates.map { |item| item[:certificate_digest] },
        translation_bridge_checks: replay[:translation_bridge_checks] || [],
        errors: replay[:errors] || [] }
    rescue StandardError => error
      { status: 'UNKNOWN', candidate_only: true, promotion_eligible: false,
        errors: [{ code: 'K_CERTIFICATE_REPLAY_FAILED', message: "#{error.class}: #{error.message}" }] }
    end

    # Compare two pure source methods on their common declared input domain.
    # A changed domain stays CONDITIONAL even when bodies agree on the overlap.
    def equivalent(left_path, right_path, target_a:, target_b:)
      left, left_pre = equivalence_input(left_path, target_a)
      right, right_pre = equivalence_input(right_path, target_b)
      raise IR::ParseError, 'parameter lists differ' unless left.params == right.params
      declarations = left.params.map { |p| "(declare-const #{p} Int)" }.join("\n")
      old_only = Verification::Z3.new.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{left_pre.smt})\n(assert (not #{right_pre.smt}))")
      new_only = Verification::Z3.new.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{right_pre.smt})\n(assert (not #{left_pre.smt}))")
      common = "(and #{left_pre.smt} #{right_pre.smt})"
      common_domain = Verification::Z3.new.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{common})")
      domain_kind = if old_only[:status] == :unsat && new_only[:status] == :unsat
                      'same'
                    elsif old_only[:status] == :sat && new_only[:status] == :unsat
                      'narrowed'
                    elsif old_only[:status] == :unsat && new_only[:status] == :sat
                      'widened'
                    elsif old_only[:status] == :sat && new_only[:status] == :sat
                      'changed'
                    else
                      'unknown'
                    end
      digest = Digest::SHA256.hexdigest(File.binread(left_path) + "\0" + File.binread(right_path))
      counterexample = nil
      z3 = if common_domain[:status] == :sat
             Verification::Z3.new.check_unsat("(set-logic ALL)\n#{declarations}\n(assert #{common})\n(assert (not (= #{left.smt} #{right.smt})))")
           else
             common_domain
           end
      if z3[:status] == :sat
        counterexample = find_equiv_counterexample(left, right, left_pre, right_pre)
      end
      lean_source = if common_domain[:status] == :sat && z3[:status] == :unsat
                      ['import Std', 'set_option autoImplicit false', "theorem rubyvow_equiv #{left.params.map { |p| "(#{p} : Int)" }.join(' ')} : (#{left_pre.lean}) ∧ (#{right_pre.lean}) → #{left.lean} = #{right.lean} := by omega"].join("\n")
                    end
      lean = lean_source ? Verification::Lean.new.check(lean_source) : { valid: false, output: 'Lean skipped because Z3 did not prove equivalence' }
      status = if common_domain[:status] != :sat
                 'UNKNOWN'
               elsif counterexample
                 'REFUTED'
               elsif z3[:status] == :unsat
                 domain_kind == 'same' ? 'SMT_VALID' : %w[narrowed widened changed].include?(domain_kind) ? 'CONDITIONAL' : 'UNKNOWN'
               else
                 'UNKNOWN'
               end
      obligation = {
        id: "#{target_a}<=>#{target_b}:equivalence", claim: 'source methods return the same value for every integer input in their common declared input domain',
        status: status, scope: 'ir', requested_scope: 'ir', backend: status == 'SMT_VALID' ? 'smt' : 'z3',
        assurance: status == 'SMT_VALID' ? 'smt_valid' : status == 'CONDITIONAL' ? 'common_domain_equivalence_with_domain_change' : status == 'REFUTED' ? 'independently_replayed_counterexample' : 'unknown',
        basis: status == 'SMT_VALID' ? 'relative_to_tcb' : nil, axioms: lean[:used_axioms] || [], assumptions: [],
        trusted_components: ['Prism', 'RubyVow source lowering', 'Z3', 'Lean kernel', 'CRuby'], dependency_ids: [],
        source_digest: digest, spec_digest: Digest::SHA256.hexdigest("#{target_a}\0#{target_b}"),
        artifact_digest: lean_source && Digest::SHA256.hexdigest(lean_source),
        evidence: { left_smt: left.smt, right_smt: right.smt, left_precondition_smt: left_pre.smt, right_precondition_smt: right_pre.smt,
                    input_domain: { comparison: domain_kind, left_only: old_only[:status].to_s, right_only: new_only[:status].to_s,
                                    common: common_domain[:status].to_s }, lean_source: lean_source, lean_output: lean[:output],
                    lean_valid: lean[:valid], used_axioms: lean[:used_axioms] || [], approved_axiom_types: lean[:approved_axiom_types] || {}, z3: z3[:detail] },
        counterexample: counterexample,
        reason_codes: status == 'UNKNOWN' ? [common_domain[:status] == :unsat ? 'NO_COMMON_INPUT_DOMAIN' : domain_kind == 'unknown' ? 'INPUT_DOMAIN_UNKNOWN' : 'EQUIVALENCE_UNKNOWN'] : status == 'CONDITIONAL' ? ['INPUT_DOMAIN_CHANGED'] : []
      }
      { schema: 3, target: [target_a, target_b], obligations: [obligation], status: status, errors: [], independent_checker: false, complete: false,
        source_digest: digest, reason_codes: obligation[:reason_codes], tcb: obligation[:trusted_components] }
    rescue IR::ParseError => e
      { schema: 3, target: [target_a, target_b], obligations: [], status: 'UNKNOWN', errors: [{ code: 'EQUIVALENCE_UNSUPPORTED', message: e.message }], reason_codes: ['EQUIVALENCE_UNSUPPORTED'] }
    end

    def equivalence_input(path, target)
      source = File.read(path, encoding: 'UTF-8')
      parsed = Frontend::Source.new(path, source).parse
      raise IR::ParseError, parsed.errors.map { |error| error[:message] }.join('; ') unless parsed.errors.empty?
      method = parsed.methods.find { |candidate| candidate[:target] == target }
      if method
        declared_clauses = Array(method[:clauses])
        effectful_kinds = %w[needs reads writes fails nondeterministic yields]
        raise IR::ParseError, 'equivalence requires an explicitly pure method' unless declared_clauses.any? { |clause| clause[:kind] == 'pure' }
        raise IR::ParseError, 'effectful methods require trace equivalence' if declared_clauses.any? { |clause| effectful_kinds.include?(clause[:kind].to_s) }
        raise IR::ParseError, 'equivalence supports only Integer parameters and results' unless
          method[:return_type] == 'Integer' && method[:params].all? { |parameter| parameter[:type] == 'Integer' }
        params = method[:params].map { |parameter| parameter[:name] }
        raise IR::ParseError, 'equivalence requires at least one parameter' if params.empty?
        method_name = '__rubyvow_equiv__'
        definition = method[:singleton] ? "def self.#{method_name}(#{params.join(', ')})" : "def #{method_name}(#{params.join(', ')})"
        class_name = method[:class_name] || 'RubyVowEquivalence'
        ruby = "class #{class_name}\n#{definition}\n#{method[:body]}\nend\nend\n"
        flow = IR::RubyFlow.from_source(ruby, "#{class_name}#{method[:singleton] ? '.' : '#'}#{method_name}")
        requires = method[:clauses].select { |clause| clause[:kind] == 'requires' }.map { |clause| clause[:text] }
        precondition = IR::Expression.new(requires.empty? ? 'true' : requires.map { |text| "(#{text})" }.join(' && '))
        parameter_types = params.to_h { |name| [name, :integer] }
        raise IR::ParseError, 'requires clauses must have Boolean type' unless precondition.inferred_type(precondition.tree, parameter_types) == :boolean
        unknown_names = expression_variable_names(precondition.tree) - params - %w[true false]
        raise IR::ParseError, "requires clause references unknown parameter(s): #{unknown_names.join(', ')}" unless unknown_names.empty?
        return [flow, precondition]
      end
      [IR::RubyFlow.from_file(path, target), IR::Expression.new('true')]
    end

    def expression_variable_names(tree)
      return [] unless tree.is_a?(Array)
      (tree[0] == :var ? [tree[1]] : []) + tree.drop(1).flat_map do |child|
        child.is_a?(Array) ? expression_variable_names(child) : []
      end
    end

    def find_equiv_counterexample(left, right, left_pre = IR::Expression.new('true'), right_pre = IR::Expression.new('true'))
      recurse = lambda do |index, env|
        if index == left.params.length
          return nil unless left_pre.evaluate(env) && right_pre.evaluate(env)
          l = left.evaluate(env)
          r = right.evaluate(env)
          return env.merge('left_result' => l, 'right_result' => r) unless l == r
          return nil
        end
        (-10..10).each do |value|
          found = recurse.call(index + 1, env.merge(left.params[index] => value))
          return found if found
        end
        nil
      end
      recurse.call(0, {})
    end
    private_class_method :find_equiv_counterexample

    def error(code, message, line, column)
      { code: code, message: message, line: line, column: column }
    end
  end
end
