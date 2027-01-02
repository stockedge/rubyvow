# frozen_string_literal: true

require "json"
require "optparse"
require "digest"
require "base64"
require "openssl"
require "fileutils"
require "open3"
require "find"
require "securerandom"
require "rubygems/package"
require_relative "consumers"
require_relative "soundness/protected_receipt"

module RubyVow
  module Acceptance
    BASE_SUITES = %w[conformance differential rails rubylemma proofs package].freeze
    NAMED_SUITES = %w[sql transactions quint concurrency layers linear results tasks history ownership synthesis lsp translation language11 guarantees models packages soundness checker-mutants proof-closure end-to-end].freeze
    T35_TESTS = %w[
      test/conformance/T35_test.rb
      test/verification/prism_bridge_test.rb
      test/verification/t35_bridge_matrix_test.rb
      test/named/full_k_proof_test.rb
      test/lean/k_semantics_totality_test.rb
    ].freeze
    T35_LEAN_SOURCES = %w[
      lean/RubyVow/KSemantics.lean
      lean/RubyVow/PrismBridge.lean
    ].freeze
    T49_TESTS = %w[
      test/conformance/T49_test.rb
      test/lean/acceptance_soundness_test.rb
    ].freeze
    T49_LEAN_SOURCES = %w[
      lean/RubyVow/Soundness.lean
      lean/RubyVow/AcceptanceSoundness.lean
      lean/RubyVow/ValueContractSoundness.lean
      lean/RubyVow/KSemantics.lean
    ].freeze
    T50_TESTS = %w[
      test/conformance/T50_test.rb
      test/verification/typed_totality_test.rb
      test/lean/k_semantics_totality_test.rb
    ].freeze
    T47_TESTS = %w[
      test/conformance/T47_test.rb
      test/verification/generic_service_replay_test.rb
    ].freeze
    FINAL_REPORT_CATALOG = {
      "proof_kernel_exclusions" => [
        { "id" => "SOURCE_TO_K_CORRESPONDENCE", "status" => "EXCLUDED",
          "scope" => "FullK acceptance theorem premises do not prove Prism or RubyVow source lowering corresponds to the supplied K expression.",
          "evidence_paths" => %w[lean/RubyVow/KSemantics.lean docs/traceability.md] },
        { "id" => "GENERAL_RUBY_RUNTIME", "status" => "EXCLUDED",
          "scope" => "The theorem covers the closed KExpr/IRExpr model and abstract calls, not arbitrary Ruby dynamic dispatch, native extensions, IO, or all CRuby behavior.",
          "evidence_paths" => %w[lean/RubyVow/KSemantics.lean docs/soundness-gates.md] },
        { "id" => "UNSUPPORTED_SOURCE_AND_CALL_COMPOSITION", "status" => "EXCLUDED",
          "scope" => "Unsupported Ruby syntax, arbitrary control flow, and general call composition are outside the checked source coverage subset.",
          "evidence_paths" => %w[docs/traceability.md test/named/full_k_proof_test.rb] }
      ],
      "assumptions" => [
        { "id" => "LEAN_KERNEL_AND_TOOLCHAIN", "status" => "ASSUMED",
          "statement" => "Lean kernel behavior and the selected Lean executable are trusted; kernel replay is evidence within that TCB.",
          "evidence_paths" => %w[docs/soundness-gates.md lib/rubyvow/verification/lean.rb] },
        { "id" => "PRISM_AND_SOURCE_LOWERING", "status" => "ASSUMED",
          "statement" => "Prism parsing and RubyVow source-to-K/IR lowering are trusted components; the FullK theorem does not prove their correspondence for every Ruby source.",
          "evidence_paths" => %w[docs/traceability.md lib/rubyvow/verification/full_k_proof.rb] },
        { "id" => "CRUBY_CORRESPONDENCE", "status" => "ASSUMED",
          "statement" => "Finite CRuby differential tests provide observations, not a general proof of correspondence with the modeled evaluator.",
          "evidence_paths" => %w[docs/soundness-gates.md test/conformance/T01_test.rb] },
        { "id" => "SOLVER_AND_ENVIRONMENT", "status" => "ASSUMED",
          "statement" => "Z3 and host process/environment behavior remain in the trusted execution boundary; solver-dependent outcomes are independently replayed where supported.",
          "evidence_paths" => %w[docs/soundness-gates.md lib/rubyvow/verification/z3.rb] }
      ],
      "upstream_asset_decisions" => [
        { "id" => "RUBYLEMMA_VERSIONED_CLI", "decision" => "ADOPTED_LIMITED",
          "upstream_revision" => "415f583d81b16fcb8185e1ba1e2969c956b95342",
          "scope" => "Used through an argv-based versioned CLI boundary for fixture-backed candidate discrimination; convergence is not proof or release approval.",
          "evidence_paths" => %w[docs/reuse-map.md lib/rubyvow/adapters/rubylemma.rb test/conformance/T15_test.rb] },
        { "id" => "RUBYLEMMA_OTHER_WORKFLOWS", "decision" => "REFERENCE_ONLY",
          "scope" => "Rule recovery, domain synthesis, verification portfolio, offline demo, and neutral Rails consumer were inspected but are not integrated as RubyVow proof evidence.",
          "evidence_paths" => %w[docs/reuse-map.md docs/v00-baseline-capture.md] }
      ],
      "remaining_risks" => [
        { "id" => "SPECIFICATION_WIDE_SOUNDNESS", "status" => "UNKNOWN",
          "risk" => "A specification-wide accept-sound theorem over all Ruby source ASTs, contracts, and outputs is not established.",
          "evidence_paths" => %w[docs/traceability.md lean/RubyVow/KSemantics.lean] },
        { "id" => "PROTECTED_RELEASE_REPLAY", "status" => "UNKNOWN",
          "risk" => "Local acceptance does not supply the external T54 receipt, independent protected environment, or release approval.",
          "evidence_paths" => %w[docs/soundness-gates.md lib/rubyvow/soundness/protected_receipt.rb] },
        { "id" => "GENERAL_RUBY_AND_FRAMEWORK_COVERAGE", "status" => "UNKNOWN",
          "risk" => "Unsupported Ruby constructs and general Rails/application runtime composition remain outside the accepted proof subset.",
          "evidence_paths" => %w[docs/traceability.md docs/integration/rails.md] }
      ]
    }.freeze
    T50_LEAN_SOURCES = %w[lean/RubyVow/KSemantics.lean].freeze
    CLI_TESTS = %w[
      test/cli_boundary_test.rb
      test/cli_backend_test.rb
      test/cli_source_effects_test.rb
      test/cli_integer_effects_test.rb
      test/effect_row_cli_test.rb
      test/init_cli_test.rb
      test/plan_validation_test.rb
      test/cli_contract_synthesis_test.rb
      test/verification/rv39_solver_conflict_test.rb
      test/cli_infer_test.rb
    ].freeze
    CORE_TESTS = %w[
      test/core_test.rb
      test/build_test.rb
      test/conformance/T02_build_duplicates_test.rb
      test/build_effect_rows_test.rb
      test/analysis/types_test.rb
      test/analysis/contract_synthesis_test.rb
      test/analysis/property_cli_test.rb
      test/analysis/contract_repair_test.rb
      test/frontend_lexical_preservation_test.rb
      test/verification/rv01_sidecar_resolution_test.rb
      test/frontend_effect_rows_test.rb
      test/analysis/source_effect_soundness_test.rb
      test/analysis/effect_row_override_test.rb
      test/analysis/yield_counts_test.rb
      test/analysis/yield_runtime_comparison_test.rb
      test/analysis/override_checker_test.rb
      test/checker_digest_test.rb
    ].freeze
    CLI_SHARED_SOURCES = %w[
      cli.rb evidence.rb evidence_checker.rb ledger.rb acceptance.rb initializer.rb build.rb
      frontend/source.rb analysis/source_effects.rb analysis/effect_inputs.rb analysis/yield_counts.rb
      analysis/contract_synthesis.rb analysis/contract_repair.rb
    ].freeze
    NAMED_SUITE_ADDITIONAL_TESTS = {
      "concurrency" => %w[test/runtime/concurrency_model_test.rb test/runtime/scheduler_replay_test.rb test/runtime/ractor_ownership_test.rb],
      "ownership" => %w[test/conformance/T29_exception_unwinding_regression_test.rb],
      "lsp" => %w[test/lsp_adjudication_test.rb]
    }.freeze
    NAMED_SUITE_NESTED_TESTS = {
      "concurrency" => %w[test/conformance/T34_test.rb test/integration/rv22_concurrency_integration_test.rb],
      "linear" => %w[test/conformance/T42_test.rb],
      "ownership" => %w[test/conformance/T29_test.rb]
    }.freeze
    T40_TEST_NAMES = {
      "test/named/end_to_end_test.rb" => %w[test_final_scenario_candidates_run_from_installed_gem_and_never_promote_release_claims],
      "test/named/t40_repaired_policy_proof_test.rb" => %w[test_lean_proof_is_bound_to_accepted_repaired_source_and_detects_mutation test_rejects_source_outside_the_structural_bridge],
      "test/named/t40_second_environment_test.rb" => %w[test_same_gem_package_replays_installed_only_scenario_in_fresh_gem_home]
    }.freeze
    SUITES = (%w[cli core integration packages end-to-end] + NAMED_SUITES + BASE_SUITES + (1..54).map { |n| format("t%02d", n) }).uniq.freeze
    SUITE_ALIASES = %w[v37 v38].freeze

    def self.repository_root
      File.expand_path("../..", __dir__)
    end

    def self.canonical_suite_name(name)
      { "v37" => "t49", "v38" => "t50" }.fetch(name.to_s, name.to_s)
    end

    def self.source_inventory(root: repository_root)
      root = File.expand_path(root)
      patterns = %w[.gitignore .gitattributes README.md WORK_LEDGER.md Gemfile Gemfile.lock *.gemspec upstream.lock.json bootstrap.lock.json .github/workflows/* bin/* exe/* tools/* schemas/* examples/**/* lean/**/*.lean lib/**/*.rb test/**/* docs/**/* work/plan.json work/spec-traceability.json work/generate-plan.rb work/resume.md]
      paths = patterns.flat_map { |pattern| Dir[File.join(root, pattern)] }.select do |path|
        File.file?(path) && !path.end_with?(".evidence.json", ".tmp") && !File.basename(path).include?(".tmp-") && !path.end_with?(".lock")
      end.uniq.sort
      paths.map do |path|
        { "source_path" => path.delete_prefix(root + File::SEPARATOR).tr("\\", "/"),
          "digest" => Digest::SHA256.file(path).hexdigest }
      end
    end

    def self.source_inventory_digest(inventory = source_inventory)
      Digest::SHA256.hexdigest(JSON.generate(inventory.sort_by { |entry| entry.fetch("source_path") }))
    end

    def self.plan_digest(root: repository_root)
      Digest::SHA256.file(File.join(File.expand_path(root), "work", "plan.json")).hexdigest
    end

    def self.final_report_assurance(root: repository_root)
      root = File.expand_path(root)
      paths = FINAL_REPORT_CATALOG.values.flatten.flat_map { |item| item.fetch("evidence_paths") }.uniq.sort
      evidence_refs = paths.map do |relative|
        absolute = File.expand_path(relative, root)
        raise "final report evidence source missing: #{relative}" unless File.file?(absolute)
        { "path" => relative, "sha256" => Digest::SHA256.file(absolute).hexdigest }
      end
      FINAL_REPORT_CATALOG.transform_values do |items|
        items.map { |item| item.reject { |key, _| key == "evidence_paths" } }
      end.merge("evidence_refs" => evidence_refs,
        "release_promotion" => false,
        "scope" => "Evidence-based local acceptance summary; finite checks and stated assumptions do not establish specification-wide proof or release approval.")
    end

    def self.final_report_assurance_digest(summary)
      Digest::SHA256.hexdigest(JSON.generate(summary))
    end

    def self.validate_final_report_assurance!(report, root: repository_root)
      return false unless report.is_a?(Hash)
      return false if report["local_diagnostic_resume"] == true ||
        Array(report["suites"]).any? { |suite| suite.is_a?(Hash) && (suite["resumed"] == true || suite[:resumed] == true) }
      expected = final_report_assurance(root: root)
      return false unless report["final_report_assurance"] == expected
      report["final_report_assurance_digest"] == final_report_assurance_digest(expected)
    rescue StandardError
      false
    end

    def self.run(argv)
      suite = nil; all = false; target = "full-spec"; output = nil; profile = nil
      checkpoint_dir = nil; resume_checkpoints = false
      OptionParser.new do |o|
        o.on("--suite NAME") { |v| suite = v }
        o.on("--all") { all = true }
        o.on("--profile NAME") { |v| profile = v }
        o.on("--target VERSION") { |v| target = v }
        o.on("--output PATH") { |v| output = v }
        o.on("--checkpoint-dir PATH", "Atomically save completed suites for local diagnostics") { |v| checkpoint_dir = v }
        o.on("--resume-checkpoints", "Reuse matching local diagnostic suite checkpoints") { resume_checkpoints = true }
      end.parse!(argv)
      raise "profile must be base" if profile && profile != "base"
      raise "--profile base requires --all and cannot be combined with --suite" if profile == "base" && (!all || suite)
      raise "unknown target compatibility value" unless %w[full-spec 2.0].include?(target)
      all = true if suite.nil? && !all
      names = profile == "base" ? BASE_SUITES : (all ? SUITES : [suite].compact)
      raise "select --suite or --all" if names.empty?
      unknown = names - (SUITES + BASE_SUITES + SUITE_ALIASES)
      raise "unknown suite(s): #{unknown.join(', ')}" unless unknown.empty?
      names = names.map { |name| canonical_suite_name(name) }.uniq
      raise "--resume-checkpoints requires --checkpoint-dir" if resume_checkpoints && !checkpoint_dir
      raise "suite checkpoints are available only for --all runs" if checkpoint_dir && (!all || suite || profile)
      if resume_checkpoints && %w[1 true yes].include?(ENV["RUBYVOW_ACCEPTANCE_AUTHORITATIVE"].to_s.downcase)
        raise "checkpoint reuse is disabled for authoritative acceptance runs"
      end
      if resume_checkpoints && %w[1 true yes].include?(ENV["RUBYVOW_CLEAN_GATE"].to_s.downcase)
        raise "checkpoint reuse is disabled for clean gates"
      end
      results = names.map do |name|
        fingerprint = checkpoint_fingerprint(name, target: target) if checkpoint_dir
        cached = read_suite_checkpoint(checkpoint_dir, name, fingerprint) if resume_checkpoints
        if cached
          cached.merge(resumed: true)
        elsif supported_suite?(name)
          result = run_test_suite(name)
          write_suite_checkpoint(checkpoint_dir, name, fingerprint, result) if checkpoint_dir
          result
        else
          is_test_id = name.match?(/\At\d{2}\z/)
          result = { name: name, status: "UNSUPPORTED", expected: (is_test_id ? 1 : nil), executed: 0,
            unexecuted_suites: 1, unexecuted_tests: (is_test_id ? 1 : nil), failed: 0, skipped: 1,
            reason: unsupported_suite_reason(name) }
          write_suite_checkpoint(checkpoint_dir, name, fingerprint, result) if checkpoint_dir
          result
        end
      end
      diagnostic_resume = resume_checkpoints && results.any? { |r| r[:resumed] }
      code = if results.any? { |r| r[:failed].to_i.positive? }
               1
             elsif all && profile != "base"
               results.all? { |r| r[:status] == "PROVED" } ? 0 : 3
             else
               results.all? { |r| %w[TESTED PROVED].include?(r[:status]) } ? 0 : 3
             end
      # Replayed checkpoints are useful for local recovery only. They can never
      # turn a final or clean-gate invocation into an authoritative pass.
      code = 3 if diagnostic_resume
      aggregate = code == 1 ? "REFUTED" : (results.all? { |r| r[:status] == "PROVED" } ? "PROVED" : (code.zero? ? "TESTED" : "UNKNOWN"))
      inventory = source_inventory
      assurance_summary = final_report_assurance
      report = { schema: 3, run_id: "local-#{Process.pid}-#{Time.now.utc.strftime('%Y%m%dT%H%M%SZ')}", target: "full-spec", status: (diagnostic_resume ? "UNKNOWN" : aggregate), complete: !diagnostic_resume && results.all? { |r| r[:failed].to_i.zero? && r[:skipped].to_i.zero? }, source_digest: source_inventory_digest(inventory), repository_manifest: inventory, repository_manifest_digest: source_inventory_digest(inventory), plan_digest: plan_digest, suites: results,
        final_report_assurance: assurance_summary,
        final_report_assurance_digest: final_report_assurance_digest(assurance_summary),
        totals: {
          suites_expected: results.length,
          suites_executed: results.count { |r| r[:skipped].to_i.zero? },
          suites_unexecuted: results.count { |r| r[:skipped].to_i.positive? },
          suites_failed: results.count { |r| r[:status] == "REFUTED" },
          tests_expected_known: results.sum { |r| r[:expected].to_i },
          tests_executed: results.sum { |r| r[:executed].to_i },
          tests_unexecuted_known: results.sum { |r| r[:unexecuted_tests].to_i },
          tests_failed: results.sum { |r| r[:failed].to_i },
          unknown_test_count_suites: results.count { |r| r[:status] == "UNSUPPORTED" && r[:expected].nil? }
        } }
      report[:local_diagnostic_resume] = true if diagnostic_resume
      report[:checkpoint_mode] = "fresh" if checkpoint_dir && !diagnostic_resume
      report[:profile] = "base" if profile == "base"
      if output
        atomic_write(output, JSON.pretty_generate(report) + "\n")
      end
      puts(JSON.generate(report))
      code
    rescue StandardError => e
      puts(JSON.generate({ schema: 3, status: "ERROR", complete: false, errors: [{ code: "ACCEPTANCE_ARGUMENT", message: e.message }] }))
      2
    end

    def self.atomic_write(path, content)
      destination = File.expand_path(path)
      directory = File.dirname(destination)
      FileUtils.mkdir_p(directory)
      lock_path = destination + ".lock"
      lock = File.open(lock_path, File::WRONLY | File::CREAT | File::EXCL, 0o600)
      temporary = File.join(directory, ".#{File.basename(destination)}.tmp-#{Process.pid}-#{SecureRandom.hex(8)}")
      begin
        File.open(temporary, "wb") do |file|
          file.write(content)
          file.flush
          file.fsync
        end
        File.rename(temporary, destination)
      ensure
        File.delete(temporary) if File.file?(temporary)
        lock.close
        File.delete(lock_path) if File.file?(lock_path)
      end
      destination
    rescue Errno::EEXIST
      raise "acceptance output is locked by a concurrent writer: #{destination}"
    end

    # Local recovery checkpoints are deliberately separate from acceptance
    # reports. Their key covers the full tracked source inventory, the exact
    # suite test list, target, Ruby runtime and locked dependencies.
    def self.checkpoint_fingerprint(name, target:, root: repository_root)
      root = File.expand_path(root)
      tests = suite_test_paths(name).map do |relative|
        path = File.expand_path(relative, root)
        { "path" => relative.tr("\\", "/"),
          "sha256" => File.file?(path) ? Digest::SHA256.file(path).hexdigest : "MISSING" }
      end
      lock = File.join(root, "Gemfile.lock")
      configured_tools = {
        "ruby" => ENV.fetch("RUBYVOW_RUBY", RbConfig.ruby),
        "lean" => ENV["RUBYVOW_LEAN"].to_s.empty? ? File.join(ENV.fetch("USERPROFILE", ""), ".elan", "toolchains", "leanprover--lean4---v4.37.1", "bin", "lean.exe") : ENV["RUBYVOW_LEAN"],
        "z3" => ENV.fetch("RUBYVOW_Z3", "z3"),
        "quint" => ENV.fetch("RUBYVOW_QUINT", "quint")
      }
      tools = configured_tools.transform_values { |command| executable_digest(command) }
      safe_environment = %w[RUBYVOW_RUBY RUBYVOW_LEAN RUBYVOW_Z3 RUBYVOW_QUINT RUBYVOW_LEAN_TIMEOUT_SECONDS RUBYVOW_T37_ARTIFACT_DIR RUBYVOW_T37_GEM_HOME].to_h do |key|
        value = ENV[key]
        [key, value.nil? ? nil : Digest::SHA256.hexdigest(value)]
      end
      safe_environment["RUBYVOW_PG_URL_configured"] = !ENV["RUBYVOW_PG_URL"].to_s.empty?
      identity = {
        "schema" => 1, "suite" => name, "target" => target,
        "source_inventory_digest" => source_inventory_digest(source_inventory(root: root)),
        "tests" => tests,
        "toolchain" => { "ruby" => RUBY_VERSION, "engine" => RUBY_ENGINE,
          "engine_version" => RUBY_ENGINE_VERSION, "platform" => RUBY_PLATFORM,
          "ruby_executable" => File.expand_path(RbConfig.ruby),
          "gemfile_lock_sha256" => File.file?(lock) ? Digest::SHA256.file(lock).hexdigest : nil,
          "executables" => tools, "environment" => safe_environment }
      }
      Digest::SHA256.hexdigest(JSON.generate(identity))
    end

    def self.executable_digest(command)
      candidate = command.to_s
      extensions = Gem.win_platform? ? (ENV.fetch("PATHEXT", ".EXE;.BAT;.CMD").split(";") + [""]) : [""]
      candidates = if candidate.include?(File::SEPARATOR) || candidate.include?("/")
                     extensions.map { |extension| candidate + extension }
                   else
                     ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).flat_map do |directory|
                       extensions.map { |extension| File.join(directory, candidate + extension) }
                     end
                   end
      path = candidates.find { |item| File.file?(item) && File.executable?(item) }
      path ? Digest::SHA256.file(path).hexdigest : "MISSING"
    rescue StandardError
      "MISSING"
    end

    def self.checkpoint_path(directory, name)
      File.join(File.expand_path(directory), "suite-#{name}.json")
    end

    def self.read_suite_checkpoint(directory, name, fingerprint)
      path = checkpoint_path(directory, name)
      return nil unless File.file?(path) && !File.symlink?(path)
      record = JSON.parse(File.read(path), allow_duplicate_key: false)
      return nil unless record.is_a?(Hash) && record["schema"] == 1 &&
        record["suite"] == name && record["fingerprint"] == fingerprint
      result = record["result"]
      return nil unless result.is_a?(Hash) && result["name"] == name &&
        %w[TESTED PROVED].include?(result["status"]) && result["failed"].to_i.zero? &&
        result["skipped"].to_i.zero? && result["exit_code"].to_i.zero?
      result.transform_keys(&:to_sym)
    rescue StandardError
      nil
    end

    def self.write_suite_checkpoint(directory, name, fingerprint, result)
      return unless %w[TESTED PROVED].include?(result[:status]) && result[:failed].to_i.zero? &&
        result[:skipped].to_i.zero? && result[:exit_code].to_i.zero?
      record = { schema: 1, suite: name, fingerprint: fingerprint, result: result }
      atomic_write(checkpoint_path(directory, name), JSON.pretty_generate(record) + "\n")
    end

    def self.run_test_suite(name)
      tests = suite_test_paths(name)
      outputs = tests.map do |rel|
        Open3.capture3({}, RbConfig.ruby, "-I", File.expand_path("../../lib", __dir__), File.expand_path("../../#{rel}", __dir__))
      end
      summarize_outputs(name, tests, outputs)
    end

    def self.suite_test_paths(name)
      if BASE_SUITES.include?(name)
        base_suite_tests(name)
      else
        case name
        when "cli" then CLI_TESTS
        when "core" then CORE_TESTS
        when "t35" then T35_TESTS
        when "t47" then T47_TESTS
        when "t49", "v37" then T49_TESTS
        when "t50", "v38" then T50_TESTS
        when "t40" then T40_TEST_NAMES.keys
        when "integration"
          Dir[File.expand_path("../../test/integration/*_test.rb", __dir__)].sort.map { |path| path.delete_prefix(File.expand_path("../..", __dir__) + File::SEPARATOR) }
        when *NAMED_SUITES
          named_suite_tests(name)
        else
          ["test/conformance/#{name.upcase}_test.rb"]
        end
      end
    end

    def self.summarize_outputs(name, tests, outputs)
      stdout = outputs.map(&:first).join("\n")
      stderr = outputs.map { |output| output[1] }.join("\n")
      statuses = outputs.map { |output| output[2] }
      process_ok = outputs.length == tests.length && !statuses.empty? && statuses.all? { |s| s && s.success? }
      code = process_ok ? 0 : 1
      count_pattern = /^\s*([0-9]+) runs?, ([0-9]+) assertions?, ([0-9]+) failures?, ([0-9]+) errors?, ([0-9]+) skips?\s*$/
      counts_by_process = outputs.map do |output|
        summaries = output[0].to_s.scan(count_pattern)
        name == "end-to-end" ? summaries.last(1) : summaries
      end
      run_counts = counts_by_process.flatten(1)
      runs = run_counts.sum { |row| row[0].to_i }
      assertions = run_counts.sum { |row| row[1].to_i }
      reported_failures = run_counts.sum { |row| row[2].to_i + row[3].to_i }
      skipped = run_counts.sum { |row| row[4].to_i }
      process_failures = outputs.each_with_index.count do |output, index|
        process_status = statuses[index]
        process_runs = counts_by_process[index].sum { |row| row[0].to_i }
        reported = counts_by_process[index].sum { |row| row[2].to_i + row[3].to_i }
        counts_by_process[index].empty? || process_runs.zero? || (!process_status&.success? && reported.zero?)
      end
      process_failures += [tests.length - outputs.length, 0].max
      failures = reported_failures + process_failures
      manifest_files = tests.dup
      if name.match?(/\At\d{2}\z/)
        fixture_prefix = File.expand_path("../../test/conformance/fixtures/#{name.upcase}", __dir__)
        manifest_files.concat(Dir["#{fixture_prefix}*"].map { |path| path.delete_prefix(File.expand_path("../..", __dir__) + File::SEPARATOR) })
        fixture_root = File.expand_path("../../test/fixtures", __dir__)
        manifest_files.concat(Dir[File.join(fixture_root, "**/*")].select { |path| File.file?(path) }.map { |path| path.delete_prefix(File.expand_path("../..", __dir__) + File::SEPARATOR) })
        manifest_files << "upstream.lock.json"
      end
      manifest_files.concat(NAMED_SUITE_NESTED_TESTS.fetch(name, []))
      source_root = File.expand_path("../../lib/rubyvow", __dir__)
      shared_sources = case name
                       when "cli" then CLI_SHARED_SOURCES
                       when "core" then %w[core.rb frontend/source.rb ir/expression.rb verification/checker.rb verification/lean.rb verification/z3.rb verification/process_runner.rb]
                       when "integration" then Dir[File.join(source_root, "runtime/**/*.rb"), File.join(source_root, "rails/**/*.rb"), File.join(source_root, "analysis/**/*.rb")].map { |path| path.delete_prefix(source_root + File::SEPARATOR) }
                       else Dir[File.join(source_root, "**/*.rb")].map { |path| path.delete_prefix(source_root + File::SEPARATOR) }
                       end
      manifest_files.concat(shared_sources.map { |rel| "lib/rubyvow/#{rel}" })
      manifest_files.concat(T35_LEAN_SOURCES) if name == "t35"
      manifest_files.concat(T49_LEAN_SOURCES) if %w[t49 v37].include?(name)
      manifest_files.concat(T50_LEAN_SOURCES) if %w[t50 v38].include?(name)
      manifest_files.concat((T49_LEAN_SOURCES + T50_LEAN_SOURCES).uniq) if name == "proofs"
      manifest_digest = Digest::SHA256.hexdigest(manifest_files.sort.map { |rel| "#{rel}:#{Digest::SHA256.file(File.expand_path("../../#{rel}", __dir__)).hexdigest}" }.join("\n"))
      result = { name: name, status: code.zero? && runs.positive? && failures.zero? && skipped.zero? ? "TESTED" : "REFUTED", expected: runs, executed: [runs - skipped, 0].max,
        unexecuted_suites: 0, unexecuted_tests: skipped, assertions: assertions, failed: failures,
        skipped: skipped, output: stdout, error: stderr,
        evidence_digest: Digest::SHA256.hexdigest(stdout + stderr), test_manifest_digest: manifest_digest,
        command: tests.map { |t| "ruby -I lib #{t}" }.join(" && "), exit_code: code }
      result[:consumer_diagnostic] = Consumers.diagnostic(result[:status], "suite #{name}: #{runs} runs, #{failures} failures, #{skipped} skips")
      result[:execution_log_digest] = Digest::SHA256.hexdigest(JSON.generate({
        command: result[:command], output: result[:output], error: result[:error], exit_code: result[:exit_code],
        expected: result[:expected], executed: result[:executed], failed: result[:failed], skipped: result[:skipped]
      }))
      result
    end

    def self.supported_suite?(name)
      return suite_test_files_available?(base_suite_tests(name)) if BASE_SUITES.include?(name)
      if %w[cli core].include?(name)
        tests = name == "cli" ? CLI_TESTS : CORE_TESTS
        return suite_test_files_available?(tests)
      end
      return true if name == "integration"
      if name == "end-to-end"
        required = %w[RUBYVOW_RUBY RUBYVOW_Z3 RUBYVOW_QUINT RUBYVOW_PG_URL]
        missing = required.any? do |key|
          value = ENV[key].to_s
          value.empty? || (key != "RUBYVOW_PG_URL" && !File.file?(value))
        end
        return false if missing
      end
      return t37_artifacts_available? if name == "t37"
      return named_suite_replay_tests(name).all? { |rel| File.file?(File.expand_path("../../#{rel}", __dir__)) } if NAMED_SUITES.include?(name)
      # These gates run only after external pins validate a protected receipt
      # bound to this exact checkout and complete suite inventory.
      return protected_receipt_available_for("T54", expected_suite: "test/conformance/#{name.upcase}_test.rb") if %w[t48 t54].include?(name)
      return t40_protected_receipt_available? if name == "t40"
      return t35_components_available? if name == "t35"
      return task_components_available?(T49_TESTS, T49_LEAN_SOURCES) if %w[t49 v37].include?(name)
      return task_components_available?(T50_TESTS, T50_LEAN_SOURCES) if %w[t50 v38].include?(name)
      name.match?(/\At\d{2}\z/) && File.file?(File.expand_path("../../test/conformance/#{name.upcase}_test.rb", __dir__))
    end

    def self.suite_test_files_available?(tests, root: File.expand_path("../..", __dir__))
      tests.all? { |rel| File.file?(File.expand_path(rel, root)) }
    end

    def self.unsupported_suite_reason(name)
      case name
      when "t48", "t54"
        "independently pinned protected receipt missing or rejected"
      when "t40"
        "independently pinned T40 installed-gem receipt missing or rejected"
      else
        "suite not implemented; cannot claim acceptance"
      end
    end

    def self.protected_receipt_available_for(prefix, expected_suite: nil)
      root = File.realpath(repository_root)
      receipt_path = ENV.fetch("RUBYVOW_#{prefix}_RECEIPT_FILE")
      key_config = ENV.fetch("RUBYVOW_#{prefix}_PUBLIC_KEY_FILE")
      raise ArgumentError, "protected receipt and key must not be symlinks" if File.symlink?(receipt_path) || File.symlink?(key_config)
      receipt_real = File.realpath(receipt_path)
      key_real = File.realpath(key_config)
      [receipt_real, key_real].each do |path|
        raise ArgumentError, "protected evidence must be outside the checkout" if path == root || path.start_with?(root + File::SEPARATOR)
        raise ArgumentError, "protected evidence must be regular files" unless File.file?(path) && !File.symlink?(path)
      end
      receipt_bytes = read_bounded_regular_file(receipt_real, 10 * 1024 * 1024)
      public_key_bytes = read_bounded_regular_file(key_real, 64 * 1024)
      expected = {
        "receipt_sha256" => ENV.fetch("RUBYVOW_#{prefix}_RECEIPT_SHA256"),
        "public_key_sha256" => ENV.fetch("RUBYVOW_#{prefix}_PUBLIC_KEY_SHA256"),
        "trusted_commit" => ENV.fetch("RUBYVOW_#{prefix}_TRUSTED_COMMIT"),
        "source_inventory_sha256" => ENV.fetch("RUBYVOW_#{prefix}_SOURCE_INVENTORY_SHA256"),
        "candidate_commit" => ENV.fetch("RUBYVOW_#{prefix}_CANDIDATE_COMMIT"),
        "candidate_inventory_sha256" => ENV.fetch("RUBYVOW_#{prefix}_CANDIDATE_INVENTORY_SHA256"),
        "toolchain_sha256" => ENV.fetch("RUBYVOW_#{prefix}_TOOLCHAIN_SHA256")
      }
      current_files = protected_candidate_inventory(root, expected_commit: expected.fetch("candidate_commit"))
      current_inventory_digest = Digest::SHA256.hexdigest(Soundness::ProtectedReceipt.canonical_json(current_files))
      return false unless current_inventory_digest == expected.fetch("candidate_inventory_sha256")
      result = Soundness::ProtectedReceipt.verify(envelope_bytes: receipt_bytes,
        public_key_bytes: public_key_bytes, expected: expected)
      return false unless result["valid"] == true && result["protected_replay_complete"] == true && result["release_promotion"] == false
      return true unless expected_suite
      envelope = JSON.parse(receipt_bytes, allow_duplicate_key: false)
      suites = envelope.dig("payload", "suites")
      suites.is_a?(Array) && suites.any? { |suite| suite["suite"] == expected_suite && suite["runs"].positive? && suite["failures"].zero? && suite["errors"].zero? && suite["skips"].zero? }
    rescue StandardError
      false
    end

    # T40 is independently signed separately because its installed-gem and
    # repaired-policy scenarios are not part of the T54 corpus receipt.
    def self.t40_protected_receipt_available?
      path = ENV.fetch("RUBYVOW_T40_RECEIPT_FILE")
      key = ENV.fetch("RUBYVOW_T40_PUBLIC_KEY_FILE")
      root = File.realpath(repository_root)
      return false if [path, key].any? { |item| File.symlink?(item) }
      [path, key].each do |item|
        real = File.realpath(item)
        return false if real == root || real.start_with?(root + File::SEPARATOR)
        return false unless File.file?(real) && !File.symlink?(real)
      end
      bytes = read_bounded_regular_file(File.realpath(path), 10 * 1024 * 1024)
      key_bytes = read_bounded_regular_file(File.realpath(key), 64 * 1024)
      expected_sha = ENV.fetch("RUBYVOW_T40_RECEIPT_SHA256")
      expected_key_sha = ENV.fetch("RUBYVOW_T40_PUBLIC_KEY_SHA256")
      return false unless Digest::SHA256.hexdigest(bytes) == expected_sha && Digest::SHA256.hexdigest(key_bytes) == expected_key_sha
      envelope = JSON.parse(bytes, allow_duplicate_key: false)
      return false unless envelope.is_a?(Hash) && envelope.keys.sort == %w[payload schema signature]
      payload = envelope.fetch("payload")
      signature = Base64.strict_decode64(envelope.fetch("signature"))
      public_key = OpenSSL::PKey.read(key_bytes)
      return false unless envelope.fetch("schema") == 1 && payload.is_a?(Hash) && payload.fetch("schema") == 1 &&
        payload.fetch("kind") == "rubyvow.t40.protected-installed-gem" && payload.fetch("status") == "T40_CHECKS_PASSED" &&
        public_key.oid == "ED25519" && signature.bytesize == 64 && Base64.strict_encode64(signature) == envelope.fetch("signature") &&
        public_key.verify(nil, signature, Soundness::ProtectedReceipt.canonical_json(payload))
      required = %w[trusted_commit candidate_commit source_inventory_sha256 candidate_inventory_sha256 toolchain_sha256 suite_runs scenario_receipts]
      return false unless payload.keys.sort == (required + %w[schema kind status]).sort &&
        payload.fetch("trusted_commit").match?(Soundness::ProtectedReceipt::COMMIT) &&
        payload.fetch("candidate_commit").match?(Soundness::ProtectedReceipt::COMMIT) &&
        %w[source_inventory_sha256 candidate_inventory_sha256 toolchain_sha256].all? { |name| payload.fetch(name).match?(Soundness::ProtectedReceipt::DIGEST) } &&
        %w[trusted_commit candidate_commit source_inventory_sha256 candidate_inventory_sha256 toolchain_sha256].all? do |name|
          payload.fetch(name) == ENV.fetch("RUBYVOW_T40_#{name.upcase}")
        end &&
        valid_t40_suite_runs?(payload.fetch("suite_runs")) &&
        payload.fetch("scenario_receipts").keys.sort == %w[A_permission B_orders B_concurrency C_install_remove D_tasks_replay].sort &&
        payload.fetch("scenario_receipts").values.all? do |scenario|
          scenario.is_a?(Hash) && scenario.keys.sort == %w[evidence_sha256 release_promotion status] &&
            scenario.fetch("status") == "PASSED" && scenario.fetch("release_promotion") == false &&
            scenario.fetch("evidence_sha256").match?(Soundness::ProtectedReceipt::DIGEST)
        end
      candidate_digest = protected_candidate_inventory(root, expected_commit: payload.fetch("candidate_commit"))
      Digest::SHA256.hexdigest(Soundness::ProtectedReceipt.canonical_json(candidate_digest)) == payload.fetch("candidate_inventory_sha256")
    rescue StandardError
      false
    end

    def self.protected_candidate_inventory(root, expected_commit: nil)
      root = File.realpath(root)
      git_metadata = File.join(root, ".git")
      if File.exist?(git_metadata)
        raise ArgumentError, "candidate git metadata cannot be a symlink" if File.symlink?(git_metadata)
        head, error, status = Open3.capture3("git", "-C", root, "rev-parse", "--verify", "HEAD")
        raise ArgumentError, "cannot read protected candidate HEAD: #{error.strip}" unless status.success?
        if expected_commit && head.strip != expected_commit
          raise ArgumentError, "protected candidate HEAD does not match receipt pin"
        end

        output, error, status = Open3.capture3("git", "-C", root, "ls-files", "-z")
        raise ArgumentError, "cannot enumerate tracked protected candidate files: #{error.strip}" unless status.success?
        tracked_paths = output.split("\0").reject(&:empty?).sort
        reject_untracked_source_files(root)
        return tracked_paths.map do |relative|
          path = File.join(root, relative)
          stat = File.lstat(path)
          raise ArgumentError, "candidate inventory contains symlink or non-regular path" unless stat.file? && !stat.symlink?
          { "bytes" => stat.size, "path" => relative.tr("\\", "/"), "sha256" => Digest::SHA256.file(path).hexdigest }
        end
      end

      # A clean source archive has no Git object database. In that case the
      # signed file inventory is the content identity; enumerate every file
      # and let the external candidate inventory digest reject additions.
      records = []
      Find.find(root) do |path|
        relative = path.delete_prefix(root + File::SEPARATOR).tr("\\", "/")
        if protected_generated_artifact?(relative)
          Find.prune if File.directory?(path)
          next
        end
        if relative == ".git" || relative.start_with?(".git/")
          Find.prune
          next
        end
        next if relative.empty?
        stat = File.lstat(path)
        raise ArgumentError, "candidate inventory contains symlink or non-regular path" if stat.symlink?
        next if stat.directory?
        raise ArgumentError, "candidate inventory contains non-regular path" unless stat.file?
        records << { "bytes" => stat.size, "path" => relative, "sha256" => Digest::SHA256.file(path).hexdigest }
      end
      records.sort_by { |item| item.fetch("path") }
    end

    def self.reject_untracked_source_files(root)
      output, error, status = Open3.capture3("git", "-C", root, "status", "--porcelain", "--ignored",
        "--untracked-files=all", "-z")
      raise ArgumentError, "cannot enumerate untracked candidate files: #{error.strip}" unless status.success?
      output.split("\0").each do |record|
        next unless record.length >= 4 && %w[?? !!].include?(record[0, 2])
        relative = record[3..].tr("\\", "/")
        next unless protected_source_path?(relative) && !protected_generated_artifact?(relative)
        raise ArgumentError, "candidate contains untracked source file: #{relative}"
      end
      true
    end

    def self.protected_source_path?(relative)
      path = relative.tr("\\", "/")
      path.match?(%r{\A(?:bin|exe|lib|tools|checker|lean|examples|schemas|test|\.github)/}) ||
        path.match?(/\A[^\/]+\.(?:rb|rbv|rbvs|gemspec)\z/) ||
        %w[Gemfile Gemfile.lock Rakefile upstream.lock.json bootstrap.lock.json].include?(path)
    end

    def self.protected_generated_artifact?(relative)
      path = relative.tr("\\", "/")
      return true if path == "artifacts" || path.start_with?("artifacts/")
      return true if path == ".rubyvow" || path.start_with?(".rubyvow/")
      return true if path.match?(%r{\A[^/]+\.gem\z})
      return true if path.match?(%r{\Awork/(?:gem-home[^/]*|rubyvow-t37-(?:artifacts|runtime-sources|gem-home|install-check)[^/]*|rubyvow-t54-recovery-[^/]*)(?:/|\z)})
      return true if path.end_with?(".tmp")
      path.match?(%r{\Atest/conformance/[^/]+\.evidence\.json\z})
    end

    def self.read_bounded_regular_file(path, byte_limit)
      stat = File.lstat(path)
      raise ArgumentError, "protected evidence must be a regular non-symlink file" unless stat.file? && !stat.symlink?
      raise ArgumentError, "protected evidence exceeds size limit" if stat.size > byte_limit
      bytes = File.open(path, "rb") { |file| file.read(byte_limit + 1) }
      raise ArgumentError, "protected evidence exceeds size limit" if bytes.bytesize > byte_limit
      bytes
    end

    def self.valid_t40_suite_runs?(runs)
      return false unless runs.is_a?(Array) && runs.length == T40_TEST_NAMES.length
      by_path = runs.to_h { |item| [item.fetch("path"), item] }
      return false unless by_path.keys.sort == T40_TEST_NAMES.keys.sort && by_path.length == runs.length
      T40_TEST_NAMES.all? do |path, expected_names|
        item = by_path.fetch(path)
        item.keys.sort == %w[assertions errors exit_code failures path runs skips test_names] &&
          item.fetch("exit_code").zero? && item.fetch("runs") == expected_names.length &&
          item.fetch("assertions").positive? && item.fetch("failures").zero? && item.fetch("errors").zero? &&
          item.fetch("skips").zero? && item.fetch("test_names").sort == expected_names.sort
      end
    rescue StandardError
      false
    end

    def self.t35_components
      T35_TESTS + T35_LEAN_SOURCES
    end

    def self.t35_components_available?(root: File.expand_path("../..", __dir__))
      t35_components.all? { |rel| File.file?(File.join(root, rel)) }
    end

    def self.task_components_available?(tests, sources, root: File.expand_path("../..", __dir__))
      (tests + sources).all? { |rel| File.file?(File.join(root, rel)) }
    end

    def self.base_suite_tests(name)
      case name
      when "conformance" then (1..24).map { |n| format("test/conformance/T%02d_test.rb", n) }
      when "differential" then ["test/conformance/T01_test.rb"]
      when "rails" then ["test/conformance/T12_test.rb", "test/integration/active_record_boundary_test.rb", "test/integration/rails_snapshot_test.rb"]
      when "rubylemma" then ["test/conformance/T15_test.rb"]
      when "proofs" then %w[test/conformance/T03_test.rb test/conformance/T08_test.rb test/conformance/T19_test.rb
        test/verification/typed_totality_test.rb
        test/lean/acceptance_soundness_test.rb test/lean/k_semantics_totality_test.rb]
      when "package" then ["test/base_suites/package_test.rb"]
      else []
      end
    end

    def self.named_suite_tests(name)
      base = "test/named/#{name.tr('-', '_')}_test.rb"
      [base, *NAMED_SUITE_ADDITIONAL_TESTS.fetch(name, [])]
    end

    def self.named_suite_replay_tests(name)
      (named_suite_tests(name) + NAMED_SUITE_NESTED_TESTS.fetch(name, [])).uniq
    end

    def self.t37_artifacts_available?
      root = File.expand_path("../..", __dir__)
      lock = JSON.parse(File.read(File.join(root, "test/fixtures/spec_packages/t37_runtime_lock.json")))
      return false unless lock["schema"] == 1 && lock["packages"].is_a?(Array) && !lock["packages"].empty?
      configured = ENV["RUBYVOW_T37_ARTIFACT_DIR"].to_s
      artifact_dir = configured.empty? ? File.join(root, "work/rubyvow-t37-artifacts") : configured
      configured_home = ENV["RUBYVOW_T37_GEM_HOME"].to_s
      gem_home = configured_home.empty? ? File.join(root, "work/rubyvow-t37-gem-home") : configured_home
      return false unless File.directory?(artifact_dir) && File.directory?(gem_home)
      lock["packages"].all? do |package|
        artifact_path = File.join(artifact_dir, package.fetch("artifact"))
        suffix = package.fetch("platform") == "ruby" ? "" : "-#{package.fetch('platform')}"
        gem_dir = File.join(gem_home, "gems", "#{package.fetch('name')}-#{package.fetch('version')}#{suffix}")
        next false unless File.file?(artifact_path) && Digest::SHA256.file(artifact_path).hexdigest == package.fetch("sha256") && File.directory?(gem_dir)
        specification = Gem::Package.new(artifact_path).spec
        specification.name == package.fetch("name") && specification.version.to_s == package.fetch("version") &&
          specification.platform.to_s == package.fetch("platform")
      end
    rescue StandardError
      false
    end
  end
end
