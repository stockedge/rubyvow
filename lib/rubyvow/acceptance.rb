# frozen_string_literal: true

require "json"
require "optparse"
require "digest"
require "fileutils"
require "open3"
require "securerandom"
require "rubygems/package"
require_relative "consumers"

module RubyVow
  module Acceptance
    BASE_SUITES = %w[conformance differential rails rubylemma proofs package].freeze
    NAMED_SUITES = %w[sql transactions quint concurrency layers linear results tasks history ownership synthesis lsp translation language11 guarantees models packages soundness checker-mutants proof-closure end-to-end].freeze
    T35_TESTS = %w[
      test/conformance/T35_test.rb
      test/verification/prism_bridge_test.rb
      test/verification/t35_bridge_matrix_test.rb
    ].freeze
    T35_LEAN_SOURCES = %w[
      lean/RubyVow/KSemantics.lean
      lean/RubyVow/PrismBridge.lean
    ].freeze
    SUITES = (%w[cli core integration packages end-to-end] + NAMED_SUITES + BASE_SUITES + (1..54).map { |n| format("t%02d", n) }).uniq.freeze

    def self.repository_root
      File.expand_path("../..", __dir__)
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

    def self.run(argv)
      suite = nil; all = false; target = "full-spec"; output = nil; profile = nil
      OptionParser.new do |o|
        o.on("--suite NAME") { |v| suite = v }
        o.on("--all") { all = true }
        o.on("--profile NAME") { |v| profile = v }
        o.on("--target VERSION") { |v| target = v }
        o.on("--output PATH") { |v| output = v }
      end.parse!(argv)
      raise "profile must be base" if profile && profile != "base"
      raise "--profile base requires --all and cannot be combined with --suite" if profile == "base" && (!all || suite)
      raise "unknown target compatibility value" unless %w[full-spec 2.0].include?(target)
      all = true if suite.nil? && !all
      names = profile == "base" ? BASE_SUITES : (all ? SUITES : [suite].compact)
      raise "select --suite or --all" if names.empty?
      unknown = names - (SUITES + BASE_SUITES)
      raise "unknown suite(s): #{unknown.join(', ')}" unless unknown.empty?
      results = names.map do |name|
        if supported_suite?(name)
          run_test_suite(name)
        else
          is_test_id = name.match?(/\At\d{2}\z/)
          { name: name, status: "UNSUPPORTED", expected: (is_test_id ? 1 : nil), executed: 0,
            unexecuted_suites: 1, unexecuted_tests: (is_test_id ? 1 : nil), failed: 0, skipped: 1,
            reason: "suite not implemented; cannot claim acceptance" }
        end
      end
      code = if results.any? { |r| r[:failed].to_i.positive? }
               1
             elsif all && profile != "base"
               results.all? { |r| r[:status] == "PROVED" } ? 0 : 3
             else
               results.all? { |r| %w[TESTED PROVED].include?(r[:status]) } ? 0 : 3
             end
      aggregate = code == 1 ? "REFUTED" : (results.all? { |r| r[:status] == "PROVED" } ? "PROVED" : (code.zero? ? "TESTED" : "UNKNOWN"))
      inventory = source_inventory
      report = { schema: 3, run_id: "local-#{Process.pid}-#{Time.now.utc.strftime('%Y%m%dT%H%M%SZ')}", target: "full-spec", status: aggregate, complete: results.all? { |r| r[:failed].to_i.zero? && r[:skipped].to_i.zero? }, source_digest: source_inventory_digest(inventory), repository_manifest: inventory, repository_manifest_digest: source_inventory_digest(inventory), plan_digest: plan_digest, suites: results,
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

    def self.run_test_suite(name)
      tests = if BASE_SUITES.include?(name)
                base_suite_tests(name)
              else
                case name
                when "cli" then %w[test/cli_boundary_test.rb test/plan_validation_test.rb]
                when "core" then ["test/core_test.rb"]
                when "t35" then T35_TESTS
                when "integration"
                  Dir[File.expand_path("../../test/integration/*_test.rb", __dir__)].sort.map { |path| path.delete_prefix(File.expand_path("../..", __dir__) + File::SEPARATOR) }
                when *NAMED_SUITES
                  ["test/named/#{name.tr('-', '_')}_test.rb"]
                else
                  ["test/conformance/#{name.upcase}_test.rb"]
                end
              end
      outputs = tests.map do |rel|
        Open3.capture3({}, RbConfig.ruby, "-I", File.expand_path("../../lib", __dir__), File.expand_path("../../#{rel}", __dir__))
      end
      summarize_outputs(name, tests, outputs)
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
        reported = counts_by_process[index].sum { |row| row[2].to_i + row[3].to_i }
        counts_by_process[index].empty? || (!process_status&.success? && reported.zero?)
      end
      failures = reported_failures + process_failures
      manifest_files = tests.dup
      if name.match?(/\At\d{2}\z/)
        fixture_prefix = File.expand_path("../../test/conformance/fixtures/#{name.upcase}", __dir__)
        manifest_files.concat(Dir["#{fixture_prefix}*"].map { |path| path.delete_prefix(File.expand_path("../..", __dir__) + File::SEPARATOR) })
        fixture_root = File.expand_path("../../test/fixtures", __dir__)
        manifest_files.concat(Dir[File.join(fixture_root, "**/*")].select { |path| File.file?(path) }.map { |path| path.delete_prefix(File.expand_path("../..", __dir__) + File::SEPARATOR) })
        manifest_files << "upstream.lock.json"
      end
      source_root = File.expand_path("../../lib/rubyvow", __dir__)
      shared_sources = case name
                       when "cli" then %w[cli.rb evidence.rb evidence_checker.rb ledger.rb acceptance.rb]
                       when "core" then %w[core.rb frontend/source.rb ir/expression.rb verification/checker.rb verification/lean.rb verification/z3.rb verification/process_runner.rb]
                       when "integration" then Dir[File.join(source_root, "runtime/**/*.rb"), File.join(source_root, "rails/**/*.rb"), File.join(source_root, "analysis/**/*.rb")].map { |path| path.delete_prefix(source_root + File::SEPARATOR) }
                       else Dir[File.join(source_root, "**/*.rb")].map { |path| path.delete_prefix(source_root + File::SEPARATOR) }
                       end
      manifest_files.concat(shared_sources.map { |rel| "lib/rubyvow/#{rel}" })
      manifest_files.concat(T35_LEAN_SOURCES) if name == "t35"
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
      return base_suite_tests(name).all? { |rel| File.file?(File.expand_path("../../#{rel}", __dir__)) } if BASE_SUITES.include?(name)
      return true if %w[cli core integration].include?(name)
      if name == "end-to-end"
        required = %w[RUBYVOW_RUBY RUBYVOW_Z3 RUBYVOW_QUINT RUBYVOW_PG_URL]
        missing = required.any? do |key|
          value = ENV[key].to_s
          value.empty? || (key != "RUBYVOW_PG_URL" && !File.file?(value))
        end
        return false if missing
      end
      return t37_artifacts_available? if name == "t37"
      return File.file?(File.expand_path("../../test/named/#{name.tr('-', '_')}_test.rb", __dir__)) if NAMED_SUITES.include?(name)
      # Candidate end-to-end scenarios remain separate from the protected
      # release proof required to complete T40.
      return false if name == "t40"
      # T54 is a fixed-corpus gate. Individual F01/F02/F12 probes do not
      # satisfy it; keep the suite visibly unsupported until every mutation
      # and protected replay requirement is present.
      return false if name == "t54"
      # T48 replays candidate artifacts but release acceptance requires an
      # externally protected RUBYVOW_TRUSTED_CHECKER_DIGEST, not present here.
      return false if name == "t48"
      return t35_components_available? if name == "t35"
      name.match?(/\At\d{2}\z/) && File.file?(File.expand_path("../../test/conformance/#{name.upcase}_test.rb", __dir__))
    end

    def self.t35_components
      T35_TESTS + T35_LEAN_SOURCES
    end

    def self.t35_components_available?(root: File.expand_path("../..", __dir__))
      t35_components.all? { |rel| File.file?(File.join(root, rel)) }
    end

    def self.base_suite_tests(name)
      case name
      when "conformance" then (1..24).map { |n| format("test/conformance/T%02d_test.rb", n) }
      when "differential" then ["test/conformance/T01_test.rb"]
      when "rails" then ["test/conformance/T12_test.rb", "test/integration/active_record_boundary_test.rb", "test/integration/rails_snapshot_test.rb"]
      when "rubylemma" then ["test/conformance/T15_test.rb"]
      when "proofs" then %w[test/conformance/T03_test.rb test/conformance/T08_test.rb test/conformance/T19_test.rb]
      when "package" then ["test/base_suites/package_test.rb"]
      else []
      end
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
