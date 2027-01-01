# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "rubygems"
require "tmpdir"
require_relative "offline_synthesis"

module RubyVow
  module Analysis
    # Generates a bounded policy repair proposal from checked-in RSpec cases,
    # RBS, the Rails schema migration, the RubyVow contract and its truth table.
    # It verifies provenance and reruns the obligations and runtime oracle; it
    # never changes approval state or writes into the source fixture.
    class ProvenanceBoundSynthesis
      FIXTURE = "test/fixtures/t12_rails_policy".freeze
      INPUTS = %w[
        Gemfile Gemfile.lock
        app/policies/mutated_document_policy.rb
        db/migrate/20261230000000_create_policy_records.rb
        spec/document_policy_spec.rb
        specs/document_policy.rbv
        sig/document_policy.rbs
      ].freeze
      TRACE_PATH = "test/fixtures/document_policy_conformance.json".freeze
      CONTRACT_SHA256 = "0bf14d18056f22271c9fb65f5937be50b1fc54a43d928fbcb4ae082846ae5a4a".freeze
      SEED = 0
      BUDGET = 20_000

      def initialize(root:, z3_path: ENV["RUBYVOW_Z3"], gem_home: ENV["RUBYVOW_T36_GEM_HOME"])
        @root = File.expand_path(root)
        @z3_path = z3_path
        @gem_home = gem_home
      end

      def propose
        bytes = read_inputs
        trace = parse_trace(bytes.fetch(TRACE_PATH))
        lock = parse_lock(bytes.fetch("#{FIXTURE}/Gemfile.lock"))
        rbs = parse_rbs(bytes.fetch("#{FIXTURE}/sig/document_policy.rbs"), lock)
        schema = validate_schema(bytes.fetch("#{FIXTURE}/db/migrate/20261230000000_create_policy_records.rb"))
        contract = check_contract(bytes.fetch("#{FIXTURE}/specs/document_policy.rbv"))

        bad_source = bytes.fetch("#{FIXTURE}/app/policies/mutated_document_policy.rb")
          .sub("class MutatedDocumentPolicy", "class DocumentPolicy")
        before = run_rspec(bad_source, bytes.fetch("#{FIXTURE}/spec/document_policy_spec.rb"), lock)
        examples = trace.fetch("truth_table").map do |row|
          { input: { same_tenant: row.fetch("same_tenant"), admin: row.fetch("admin"), owner: row.fetch("owner") },
            expected: row.fetch("allowed") }
        end
        synthesis = OfflineSynthesis.new.propose_boolean_repair(source: bad_source,
          old_expression: "actor.admin || (actor.tenant_id == document.tenant_id && actor.id == document.owner_id)",
          examples: examples, max_candidates: BUDGET)
        raise "synthesis did not produce a deterministic candidate" unless
          synthesis.fetch(:status) == "PROPOSED_REPAIR" && synthesis.fetch(:matching_candidates).positive?

        expression = source_expression(synthesis.fetch(:candidate_expression))
        repaired_source = source_from_candidate(expression)
        after = run_rspec(repaired_source, bytes.fetch("#{FIXTURE}/spec/document_policy_spec.rb"), lock)
        security = replay_security_properties(synthesis.fetch(:candidate_expression), examples)
        raise "mutated-source control did not expose a defect" unless before.fetch("status") == "FAILED" &&
          before.fetch("example_count") == 8 && before.fetch("failure_count").positive?
        raise "repaired RSpec oracle did not pass all examples" unless after.fetch("status") == "PASSED"
        raise "repair failed the security partition" unless security.fetch("status") == "PASSED"

        input_digests = bytes.to_h { |path, content| [path, Digest::SHA256.hexdigest(content)] }
        checker_digest = Digest::SHA256.file(File.expand_path("offline_synthesis.rb", __dir__)).hexdigest
        acceptance_blockers = ["Candidate remains unapproved; independent contract ownership review is required.",
          "The migration is source-bound; this flow does not claim a live Rails or database replay."]
        unless rbs.fetch("version") == lock.fetch("rbs")
          acceptance_blockers << "RBS runtime version does not match the fixture lockfile."
        end
        if synthesis.fetch(:matching_candidates) > 1
          acceptance_blockers << "The finite example set has multiple matching expressions; the tie-break is proposal-only."
        end
        report = {
          "schema" => 1, "kind" => "rubyvow_t36_provenance_bound_candidate",
          "status" => "PROPOSED_REPAIR", "approved" => false, "diff_accepted" => false,
          "proof_status" => "NOT_PROVED", "plan_state_effect" => "NONE",
          "target" => "DocumentPolicy.allowed?", "candidate_expression" => synthesis.fetch(:candidate_expression),
          "repaired_source_sha256" => Digest::SHA256.hexdigest(repaired_source),
          "candidate_source" => repaired_source,
          "inputs" => input_digests,
          "trace_rows" => examples.length,
          "determinism" => { "seed" => SEED, "candidate_budget" => BUDGET,
            "search_count" => synthesis.fetch(:searched), "matching_candidates" => synthesis.fetch(:matching_candidates),
            "candidate_set_status" => synthesis.fetch(:matching_candidates) == 1 ? "UNIQUE" : "AMBIGUOUS_TIE_BROKEN_DETERMINISTICALLY",
            "selection_rule" => synthesis.fetch(:selection_rule) },
          "provenance_checks" => {
            "rbs_parse_status" => rbs.fetch("status"), "rbs_parser_version" => rbs.fetch("version"),
            "rbs_validation_status" => rbs.fetch("validation_status"),
            "rbs_lock_version" => lock.fetch("rbs"), "rbs_runtime_matches_lock" => rbs.fetch("version") == lock.fetch("rbs"),
            "prism_lock" => lock.fetch("prism"), "prism_runtime" => rbs.fetch("prism_runtime"),
            "prism_runtime_matches_lock" => lock.fetch("prism") == rbs.fetch("prism_runtime"),
            "rspec_lock_version" => lock.fetch("rspec"), "rspec_runtime_version" => after.fetch("rspec_version"),
            "rspec_runtime_matches_lock" => lock.fetch("rspec") == after.fetch("rspec_version"),
            "schema_status" => schema.fetch("status"), "schema_contract" => schema,
            "rubyvow_contract_status" => contract.fetch("status"), "checker_source_sha256" => checker_digest,
            "candidate_workflow_sha256" => Digest::SHA256.file(__FILE__).hexdigest
          },
          "solver_provenance" => { "z3_version" => contract.fetch("z3_version"),
            "z3_executable_sha256" => contract.fetch("z3_executable_sha256") },
          "reruns" => { "mutated_source_rspec" => before, "candidate_source_rspec" => after,
            "contract_obligations" => contract.fetch("obligations"), "security_properties" => security },
          "acceptance_blockers" => acceptance_blockers
        }
        report
      rescue KeyError, JSON::ParserError, ArgumentError, IOError, SystemCallError, Gem::LoadError => error
        { "schema" => 1, "kind" => "rubyvow_t36_provenance_bound_candidate", "status" => "REJECTED",
          "approved" => false, "diff_accepted" => false, "reason" => error.class.name.split("::").last,
          "reason_digest" => Digest::SHA256.hexdigest(error.message) }
      end

      private

      def read_inputs
        paths = INPUTS.map { |path| "#{FIXTURE}/#{path}" } + [TRACE_PATH]
        paths.to_h do |relative|
          absolute = File.expand_path(relative, @root)
          raise ArgumentError, "input escapes repository" unless absolute.start_with?(@root + File::SEPARATOR)
          raise IOError, "input missing or symlinked" unless File.file?(absolute) && !File.symlink?(absolute)
          [relative, File.binread(absolute)]
        end
      end

      def parse_trace(bytes)
        trace = JSON.parse(bytes)
        rows = trace.fetch("truth_table")
        expected = [false, true].repeated_permutation(3).map { |tenant, admin, owner| [tenant, admin, owner] }
        observed = rows.map { |row| [row.fetch("same_tenant"), row.fetch("admin"), row.fetch("owner")] }
        serialize = ->(row) { JSON.generate(row) }
        raise ArgumentError, "trace domain must contain exactly eight unique Boolean rows" unless
          rows.length == 8 && observed.uniq.length == 8 && observed.map(&serialize).sort == expected.map(&serialize).sort &&
          rows.all? { |row| [true, false].include?(row.fetch("allowed")) }
        security = rows.all? do |row|
          row.fetch("allowed") == (row.fetch("same_tenant") && (row.fetch("admin") || row.fetch("owner")))
        end
        raise ArgumentError, "trace contradicts the approved policy predicate" unless security
        trace
      end

      def parse_rbs(bytes, lock)
        prism_version = lock.fetch("prism_version")
        rbs_version = lock.fetch("rbs")
        unless [prism_version, rbs_version].all? { |version| version.is_a?(String) && Gem::Version.correct?(version) }
          raise ArgumentError, "lockfile contains an invalid Prism or RBS version"
        end
        gem "prism", "=#{prism_version}"
        gem "rbs", "=#{rbs_version}"
        require "rbs"
        _buffer, _comments, declarations = RBS::Parser.parse_signature(bytes.force_encoding(Encoding::UTF_8))
        names = declarations.filter_map { |declaration| declaration.name.to_s if declaration.respond_to?(:name) }
        required = %w[_PolicyActor _PolicyDocument DocumentPolicy]
        raise ArgumentError, "RBS declarations omit policy boundary" unless (required - names).empty?
        policy = declarations.find { |declaration| declaration.name.to_s == "DocumentPolicy" }
        method = policy.members.find do |member|
          member.is_a?(RBS::AST::Members::MethodDefinition) && member.kind == :singleton && member.name == :allowed?
        end
        raise ArgumentError, "RBS omits singleton policy signature" unless method && method.overloads.length == 1
        function = method.overloads.first.method_type.type
        parameters = function.required_positionals.map do |parameter|
          [parameter.name.to_s, parameter.type.name.name.to_s]
        end
        raise ArgumentError, "RBS policy signature differs from the typed actor/document boundary" unless
          parameters == [["actor", "_PolicyActor"], ["document", "_PolicyDocument"]] &&
          function.return_type.is_a?(RBS::Types::Bases::Bool)
        validation_log = nil
        Dir.mktmpdir("rubyvow-t36-rbs") do |directory|
          signature_path = File.join(directory, "document_policy.rbs")
          File.binwrite(signature_path, bytes)
          runner = <<~'RUBY'
            require 'rubygems'
            executable = ARGV.shift
            prism = ARGV.shift
            rbs = ARGV.shift
            gem 'prism', "=#{prism}"
            gem 'rbs', "=#{rbs}"
            load executable
          RUBY
          rbs_executable = Gem.bin_path("rbs", "rbs", "=#{rbs_version}")
          stdout, stderr, process = Open3.capture3(RbConfig.ruby, "-e", runner, rbs_executable,
            prism_version, rbs_version, "-I", directory, "validate")
          raise ArgumentError, "RBS validation failed" unless process.success?
          validation_log = stdout + stderr
        end
        { "status" => "PARSED", "validation_status" => "VALID", "version" => RBS::VERSION,
          "prism_runtime" => "#{Gem.loaded_specs.fetch('prism').version}-#{Gem.loaded_specs.fetch('prism').platform}",
          "validator_sha256" => Digest::SHA256.file(Gem.bin_path("rbs", "rbs", "=#{rbs_version}")).hexdigest,
          "validation_log_sha256" => Digest::SHA256.hexdigest(validation_log) }
      end

      def parse_lock(bytes)
        text = bytes.force_encoding(Encoding::UTF_8)
        rspec = text[/^    rspec-core \(([^)]+)\)/, 1]
        rbs = text[/^    rbs \(([^)]+)\)/, 1]
        expectations = text[/^    rspec-expectations \(([^)]+)\)/, 1]
        mocks = text[/^    rspec-mocks \(([^)]+)\)/, 1]
        support = text[/^    rspec-support \(([^)]+)\)/, 1]
        prism = text[/^    prism \(([^)]+)\)/, 1]
        raise ArgumentError, "lockfile lacks exact RSpec/RBS/Prism versions" unless [rspec, rbs, expectations, mocks, support, prism].all?
        { "rspec" => rspec, "rbs" => rbs, "rspec_expectations" => expectations,
          "rspec_mocks" => mocks, "rspec_support" => support, "prism" => prism,
          "prism_version" => prism.split("-", 2).first }
      end

      def validate_schema(bytes)
        text = bytes.force_encoding(Encoding::UTF_8)
        expected = { "users" => { "tenant_id" => "integer", "admin" => "boolean", "owner_id" => "integer" },
          "documents" => { "tenant_id" => "integer", "owner_id" => "integer", "status" => "string" } }
        tables = text.scan(/create_table\s+:([a-z_]+)\s+do\s+\|table\|(.*?)(?=^\s*end\s*$)/m).to_h do |name, body|
          columns = body.scan(/table\.(integer|boolean|string)\s+:([a-z_]+)/).to_h do |type, column|
            [column, type]
          end
          [name, columns]
        end
        raise ArgumentError, "migration schema differs from RBS policy fields" unless
          expected.all? { |table, columns| columns.all? { |column, type| tables.fetch(table, {})[column] == type } }
        { "status" => "SOURCE_SCHEMA_MATCHED", "tables" => expected.keys.sort,
          "columns" => expected }
      end

      def check_contract(contract_bytes)
        require_relative "../core"
        unless Digest::SHA256.hexdigest(contract_bytes) == CONTRACT_SHA256
          raise ArgumentError, "approved contract bytes changed; synthesis cannot reinterpret a spec change as a repair"
        end
        raise ArgumentError, "RUBYVOW_Z3 must name the configured solver executable" unless @z3_path && File.file?(@z3_path)
        configured = Core.executable_identity(ENV.fetch("RUBYVOW_Z3", "z3"))
        supplied = Core.executable_identity(@z3_path)
        raise ArgumentError, "RUBYVOW_Z3 differs from the solver executable selected for contract replay" unless
          supplied && configured && supplied.fetch(:resolved) == configured.fetch(:resolved) && supplied.fetch(:sha256) == configured.fetch(:sha256)
        z3_output, z3_error, z3_status = Open3.capture3(@z3_path, "-version")
        raise ArgumentError, "Z3 version probe failed" unless z3_status.success?
        result = nil
        Dir.mktmpdir("rubyvow-t36-contract") do |directory|
          contract_path = File.join(directory, "document_policy.rbv")
          File.binwrite(contract_path, contract_bytes)
          result = Core.check(contract_path)
        end
        raise ArgumentError, "contract obligation rerun was not SMT_VALID" unless
          result[:status] == "SMT_VALID" && result[:obligations].is_a?(Array) && !result[:obligations].empty? &&
          result[:obligations].all? { |obligation| obligation[:status] == "SMT_VALID" }
        { "status" => result[:status], "z3_version" => (z3_output + z3_error).strip,
          "z3_executable_sha256" => Digest::SHA256.file(@z3_path).hexdigest,
          "obligations" => result.fetch(:obligations).map do |obligation|
            { "id" => obligation.fetch(:id), "status" => obligation.fetch(:status) }
          end }
      end

      def run_rspec(source, spec, lock)
        raise ArgumentError, "RUBYVOW_T36_GEM_HOME is required for pinned RSpec replay" unless @gem_home && File.directory?(@gem_home)
        gem_home = File.expand_path(@gem_home)
        env = { "GEM_HOME" => gem_home, "GEM_PATH" => gem_home }
        rspec = File.join(gem_home, "gems", "rspec-core-#{lock.fetch('rspec')}", "exe", "rspec")
        raise ArgumentError, "RSpec executable is unavailable in configured gem home" unless File.file?(rspec)
        result = nil
        Dir.mktmpdir("rubyvow-t36-rspec") do |directory|
          source_path = File.join(directory, "document_policy.rb")
          spec_path = File.join(directory, "document_policy_spec.rb")
          json_path = File.join(directory, "rspec.json")
          runner_path = File.join(directory, "pinned_rspec_runner.rb")
          metadata_path = File.join(directory, "runner-metadata.json")
          File.binwrite(source_path, source)
          File.binwrite(spec_path, spec)
          pins = { "rspec-core" => lock.fetch("rspec"), "rspec-expectations" => lock.fetch("rspec_expectations"),
            "rspec-mocks" => lock.fetch("rspec_mocks"), "rspec-support" => lock.fetch("rspec_support") }
          pin_source = pins.map { |name, version| "gem #{name.inspect}, #{"=#{version}".inspect}" }.join("\n")
          runtime_record = pins.keys.map { |name| "#{name.inspect} => Gem.loaded_specs.fetch(#{name.inspect}).version.to_s" }.join(", ")
          File.binwrite(runner_path, "require 'rubygems'\nrequire 'json'\n#{pin_source}\n" \
            "File.binwrite(#{metadata_path.inspect}, JSON.generate({#{runtime_record}}))\nload #{rspec.inspect}\n")
          stdout, stderr, process = Open3.capture3(env, RbConfig.ruby, runner_path, "--seed", SEED.to_s,
            "--format", "json", "--out", json_path, "-r", source_path, spec_path)
          parsed = File.file?(json_path) ? JSON.parse(File.read(json_path)) : {}
          runtime = File.file?(metadata_path) ? JSON.parse(File.read(metadata_path)) : {}
          summary = parsed.fetch("summary", {})
          count = summary.fetch("example_count", 0)
          failures = summary.fetch("failure_count", 0)
          version = runtime.fetch("rspec-core", "MISSING")
          versions_match = runtime == { "rspec-core" => lock.fetch("rspec"),
            "rspec-expectations" => lock.fetch("rspec_expectations"), "rspec-mocks" => lock.fetch("rspec_mocks"),
            "rspec-support" => lock.fetch("rspec_support") }
          result = { "status" => process.success? && count == 8 && failures.zero? && versions_match ? "PASSED" : "FAILED",
            "example_count" => count, "failure_count" => failures, "exit_code" => process.exitstatus,
            "seed" => SEED, "rspec_version" => version, "dependency_versions" => runtime,
            "execution_sha256" => Digest::SHA256.hexdigest(JSON.generate(
              source_sha256: Digest::SHA256.hexdigest(source), spec_sha256: Digest::SHA256.hexdigest(spec),
              exit_code: process.exitstatus, example_count: count, failure_count: failures,
              seed: SEED, rspec_version: version)) }
        end
        result
      end

      def source_expression(expression)
        tree = IR::Expression.new(expression).tree
        variables = { "same_tenant" => "(actor.tenant_id == document.tenant_id)",
          "admin" => "actor.admin", "owner" => "(actor.id == document.owner_id)",
          "true" => "true", "false" => "false" }
        emit = lambda do |node|
          case node[0]
          when :var then variables.fetch(node[1]) { raise ArgumentError, "candidate uses unknown policy input" }
          when :unary then "(!#{emit.call(node[2])})"
          when :binary then "(#{emit.call(node[2])} #{node[1]} #{emit.call(node[3])})"
          else raise ArgumentError, "candidate uses unsupported expression node"
          end
        end
        emit.call(tree)
      end

      def source_from_candidate(expression)
        <<~RUBY
          # frozen_string_literal: true
          class DocumentPolicy
            def self.allowed?(actor, document)
              #{expression}
            end
          end
        RUBY
      end

      def replay_security_properties(expression, examples)
        evaluator = IR::Expression.new(expression)
        replayed = examples.all? { |example| evaluator.evaluate(example.fetch(:input).transform_keys(&:to_s)) == example.fetch(:expected) }
        denied_cross_tenant = examples.select { |example| !example.fetch(:input).fetch(:same_tenant) }.all? { |example| !evaluator.evaluate(example.fetch(:input).transform_keys(&:to_s)) }
        allows_qualified = examples.select do |example|
          example.fetch(:input).fetch(:same_tenant) && (example.fetch(:input).fetch(:admin) || example.fetch(:input).fetch(:owner))
        end.all? { |example| evaluator.evaluate(example.fetch(:input).transform_keys(&:to_s)) }
        { "status" => replayed && denied_cross_tenant && allows_qualified ? "PASSED" : "FAILED",
          "truth_table_replayed" => replayed, "cross_tenant_denied" => denied_cross_tenant,
          "same_tenant_admin_or_owner_allowed" => allows_qualified }
      end
    end
  end
end
