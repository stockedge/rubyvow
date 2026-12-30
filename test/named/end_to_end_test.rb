# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "open3"
require "rbconfig"
require "digest"
require "fileutils"
require "securerandom"
require_relative "../support/installed_rubyvow"

class EndToEndInstalledGemTest < Minitest::Test
  include InstalledRubyVow

  def test_final_scenario_candidates_run_from_installed_gem_and_never_promote_release_claims
    with_installed_rubyvow do |invoke, gem_root|
      Dir.mktmpdir("rubyvow-final-e2e") do |root|
        # A: the fixture producer's eight-case policy table is fixed, while
        # synthesis only sees a subset and cannot auto-approve its proposal.
        fixture_path = File.expand_path("../fixtures/document_policy_conformance.json", __dir__)
        policy_fixture = JSON.parse(File.read(fixture_path))
        truth_table = policy_fixture.fetch("truth_table")
        assert_equal 8, truth_table.length
        assert_equal 8, truth_table.map { |row| row.values_at("same_tenant", "admin", "owner") }.uniq.length
        truth_table.each do |row|
          expected = row.fetch("same_tenant") && (row.fetch("admin") || row.fetch("owner"))
          assert_equal expected, row.fetch("allowed")
        end
        synthesis = write_json(root, "permission-observations.json", {
          "examples" => [
            { "input" => { "tenant_match" => true, "admin" => false }, "expected" => true },
            { "input" => { "tenant_match" => true, "admin" => true }, "expected" => true }
          ], "max_candidates" => 200
        })
        output, error, process = invoke.call("synthesize", synthesis, "--format", "json")
        assert_includes [0, 3], process.exitstatus, error
        proposal = JSON.parse(output)
        assert_includes %w[UNIQUE_CANDIDATE AMBIGUOUS], proposal.fetch("status")
        refute proposal.fetch("approved")

        # B: a finite order-state search records its bound and cannot become a proof.
        order_model = write_json(root, "order-model.json", {
          "property" => "state >= 0", "generators" => { "state" => { "type" => "integer", "min" => 0, "max" => 3 } }
        })
        output, error, process = invoke.call("model-check", order_model, "--format", "json")
        assert_equal 3, process.exitstatus, error
        bounded = JSON.parse(output)
        assert_equal "BOUNDED", bounded.fetch("status")
        assert_equal 4, bounded.fetch("explored")
        refute bounded.fetch("complete")

        # C: the executable and library come from the installed gem tree.
        source = File.join(root, "ordinary.rb")
        File.write(source, "class Ordinary; def self.call; :ok; end; end\n")
        baseline = Open3.capture3(RbConfig.ruby, "-e", "load ARGV.fetch(0); puts Ordinary.call", source)
        assert baseline[2].success?, baseline[1]
        installed_probe = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), "-e",
          "require 'rubyvow'; load ARGV.fetch(0); puts [RubyVow::Core.respond_to?(:check), Ordinary.call, File.realpath(RubyVow::Core.method(:check).source_location.first)].join(':')", source)
        assert installed_probe[2].success?, installed_probe[1]
        fields = installed_probe[0].strip.split(":", 3)
        assert_equal ["true", "ok"], fields.first(2)
        assert fields.fetch(2).start_with?(File.join(gem_root, "lib") + File::SEPARATOR), fields.fetch(2)
        assert_equal "ok", baseline[0].strip
        output, error, process = invoke.call("check", source, "--format", "json")
        assert_includes [1, 2, 3, 4], process.exitstatus, error
        check = JSON.parse(output)
        assert_equal "check", check.fetch("command")
        refute_equal "PROVED", check.fetch("status")
        ordinary_check_output = output
        ordinary_check_error = error
        ordinary_check_exit = process.exitstatus

        # D: candidate claims without protected, independently trusted evidence
        # must not create a publication directory.
        evidence = write_json(root, "claimed-proof.json", {
          "schema" => 3, "target" => ["Ordinary.call"], "status" => "UNKNOWN",
          "complete" => false, "independent_checker" => false, "obligations" => []
        })
        manifest = write_json(root, "release-manifest.json", {
          "schema" => 1, "targets" => ["Ordinary.call"], "expected_keys" => [],
          "source_manifest" => [], "artifact_kind" => "release_source"
        })
        destination = File.join(root, "release-candidate")
        output, error, process = invoke.call("build", "--verified", "--evidence", evidence,
          "--manifest", manifest, "--output", destination, "--format", "json")
        assert_equal 3, process.exitstatus, error
        assert_equal "UNKNOWN", JSON.parse(output).fetch("status")
        refute File.exist?(destination)
        build_output = output
        build_error = error
        build_exit = process.exitstatus

        # A free-form human name cannot approve a contract change. The CLI
        # reports the changed claim and untrusted approval source explicitly.
        old_contract = write_contract(root, "before.rbv", "result == x")
        new_contract = write_contract(root, "after.rbv", "result >= x")
        preview_output, preview_error, preview_process = invoke.call("spec-diff", old_contract, new_contract, "--format", "json")
        assert_equal 3, preview_process.exitstatus, preview_error
        preview = JSON.parse(preview_output)
        approval_lock = write_json(root, "approval-lock.json", { "schema" => 1, "approvals" => [
          { "reviewed_by" => "security-reviewer", "change_digest" => preview.fetch("change_digest"),
            "old_digest" => preview.fetch("old_digest"), "new_digest" => preview.fetch("new_digest") }
        ] })
        diff_output, diff_error, diff_process = invoke.call("spec-diff", old_contract, new_contract,
          "--approval-lock", approval_lock, "--format", "json")
        assert_equal 3, diff_process.exitstatus, diff_error
        approval_rejection = JSON.parse(diff_output)
        assert_equal "UNAPPROVED_CHANGE", approval_rejection.fetch("status")
        assert_includes approval_rejection.fetch("reason_codes"), "APPROVAL_REQUIRED"
        assert_includes approval_rejection.fetch("reason_codes"), "APPROVAL_SOURCE_UNTRUSTED"
        refute_includes approval_rejection.fetch("reason_codes"), "APPROVED_CHANGE"
        substitution = run_in_tree_substitution_control(gem_root)
        assert_equal "REJECTED_IN_TREE_RUBYVOW", substitution.fetch("status"), substitution.inspect

        # D: child tasks cancel cooperatively, finish before store release,
        # and a separate installed-gem process replays the virtual trace.
        task_evidence = run_task_replay_evidence(gem_root)
        assert_equal "TESTED", task_evidence.fetch("task_status"), task_evidence.fetch("task_stderr")
        assert_equal 1, task_evidence.fetch("release_count")
        assert_operator task_evidence.fetch("cancel_index"), :<, task_evidence.fetch("release_index")
        assert_equal "TESTED", task_evidence.fetch("replay_status")
        assert_equal "REFUTED", task_evidence.fetch("tamper_status")
        assert_equal "UNKNOWN", task_evidence.fetch("changed_program_status")

        # Compose the exact Rails/Rack policy, persisted order/Quint, and
        # PostgreSQL concurrency suites only when their locked tools are
        # explicitly supplied. Missing external services remain visible gaps.
        policy = run_configured_suite("test/conformance/T12_test.rb", %w[RUBYVOW_RUBY RUBYVOW_Z3], gem_root)
        orders = run_configured_suite("test/integration/rv20_quint_rails_integration_test.rb", %w[RUBYVOW_RUBY RUBYVOW_QUINT], gem_root)
        concurrency = run_configured_suite("test/integration/rv22_concurrency_integration_test.rb", %w[RUBYVOW_RUBY RUBYVOW_PG_URL], gem_root)
        write_t40_evidence({ "schema" => 1, "kind" => "rubyvow_t40_candidate_evidence",
          "overall_status" => "INCOMPLETE", "complete" => false,
          "installed_gem" => { "root" => gem_root, "tree_digest" => installed_gem_tree_digest(gem_root) },
          "configured_children" => [policy, orders, concurrency],
          "note" => "pre-assertion snapshot preserves child outputs when a scenario fails" })
        [policy, orders, concurrency].each do |evidence|
          assert_includes %w[TESTED UNSUPPORTED], evidence.fetch("status"), JSON.pretty_generate(evidence)
          assert_equal "TESTED", evidence.fetch("status") if evidence["executed"]
          assert_operator evidence.fetch("missing").length, :>, 0 if evidence.fetch("status") == "UNSUPPORTED"
        end
        assert_includes policy.fetch("test"), "T12_test.rb"
        assert_includes orders.fetch("test"), "rv20_quint_rails_integration_test.rb"
        assert_includes concurrency.fetch("test"), "rv22_concurrency_integration_test.rb"
        if policy.fetch("executed")
          assert_includes policy.fetch("output"), "RUBYVOW_LOAD_AUDIT=PASS"
          assert_includes policy.fetch("output"), "BOOL_ROWS=8"
          assert_includes policy.fetch("output"), "MUTANT=204:approved"
          assert_includes policy.fetch("output"), "GEM_REMOVED=403:pending"
        end
        if orders.fetch("executed")
          assert_includes orders.fetch("output"), "RUBYVOW_LOAD_AUDIT=PASS"
          assert_includes orders.fetch("output"), "GRID=12"
        end
        assert_includes concurrency.fetch("output"), "RUBYVOW_LOAD_AUDIT=PASS" if concurrency.fetch("executed")

        t40 = {
          "schema" => 1, "kind" => "rubyvow_t40_candidate_evidence", "overall_status" => "INCOMPLETE",
          "complete" => false, "run_id" => "local-#{Process.pid}-#{Time.now.utc.strftime('%Y%m%dT%H%M%SZ')}",
          "installed_gem" => { "name" => "rubyvow", "version" => "0", "root" => gem_root,
            "core_source_digest" => Digest::SHA256.file(File.join(gem_root, "lib", "rubyvow", "core.rb")).hexdigest,
            "installed_tree_digest" => installed_gem_tree_digest(gem_root) },
          "scenarios" => {
            "A_permission" => { "status" => "PARTIAL", "truth_table_rows" => truth_table.length,
              "candidate_status" => proposal.fetch("status"), "approved" => proposal.fetch("approved"),
              "child" => policy, "gaps" => ["automatic semantic repair and update invalidation are missing"] },
            "B_orders" => { "status" => (orders.fetch("status") == "TESTED" && concurrency.fetch("status") == "TESTED" ? "TESTED" : "UNSUPPORTED"), "quint_rails_child" => orders,
              "concurrency_child" => concurrency },
            "C_install_remove" => { "status" => (policy.fetch("status") == "TESTED" ? "TESTED" : "UNSUPPORTED"), "ordinary_ruby_before" => baseline[0],
            "ordinary_ruby_with_gem" => installed_probe[0], "ordinary_check" => ordinary_check_output,
            "ordinary_check_error" => ordinary_check_error, "ordinary_check_exit" => ordinary_check_exit,
              "child" => policy, "substitution_control" => substitution },
            "D_tasks_replay" => task_evidence.merge("build_output" => build_output, "build_error" => build_error,
              "build_exit" => build_exit, "build_status" => JSON.parse(build_output).fetch("status"),
              "approval_rejection" => approval_rejection, "approval_rejection_output" => diff_output,
              "approval_preview_output" => preview_output, "approval_preview_error" => preview_error,
              "approval_preview_exit" => preview_process.exitstatus,
              "approval_rejection_error" => diff_error, "approval_rejection_exit" => diff_process.exitstatus)
          },
          "gaps" => ["semantic permission repair and gem-update invalidation are not implemented",
            ("RV20 Quint/Rails unavailable: #{orders.fetch('missing').join(', ')}" unless orders.fetch("executed")),
            ("RV22 PostgreSQL concurrency unavailable: #{concurrency.fetch('missing').join(', ')}" unless concurrency.fetch("executed")),
            "protected independent release proof is unavailable"].compact,
          "child_outputs" => [policy, orders, concurrency,
            { "test" => "installed-gem-task-child", "output" => task_evidence.fetch("task_stdout"), "error" => task_evidence.fetch("task_stderr") },
            { "test" => "installed-gem-replay-child", "output" => task_evidence.fetch("replay_stdout"), "error" => task_evidence.fetch("replay_stderr") },
            { "test" => "installed-gem-check", "output" => ordinary_check_output, "error" => ordinary_check_error, "exit_code" => ordinary_check_exit },
            { "test" => "installed-gem-build-verified-rejection", "output" => build_output, "error" => build_error, "exit_code" => build_exit },
            { "test" => "installed-gem-approval-rejection", "output" => diff_output, "error" => diff_error, "exit_code" => diff_process.exitstatus }]
        }
        write_t40_evidence(t40)
      end
    end
  end

  private

  def write_json(root, name, value)
    path = File.join(root, name)
    File.write(path, JSON.pretty_generate(value))
    path
  end

  def write_contract(root, name, claim)
    path = File.join(root, name)
    File.write(path, <<~RBV)
      class DiffExample
        verified def self.call(x: Integer) -> Integer
          ensures #{claim}
          x
        end
      end
    RBV
    path
  end

  def run_configured_suite(relative_test, required_env, gem_root)
    missing = required_env.select { |key| ENV[key].to_s.empty? || (key != "RUBYVOW_PG_URL" && !File.file?(ENV[key])) }
    return { "test" => relative_test, "status" => "UNSUPPORTED", "missing" => missing, "executed" => false } unless missing.empty?
    root = File.expand_path("../..", __dir__)
    environment = required_env.to_h { |key| [key, ENV.fetch(key)] }
    installed_lib = File.realpath(File.join(gem_root, "lib"))
    environment["RUBYVOW_EXPECTED_GEM_ROOT"] = File.realpath(gem_root)
    inherited_rubyopt = ENV["RUBYOPT"].to_s.strip
    environment["RUBYOPT"] = [inherited_rubyopt, "-I#{installed_lib}", "-r rubyvow"].reject(&:empty?).join(" ")
    probe_code = <<~'RUBY'
      require "rubyvow"
      source = File.realpath(RubyVow::Core.method(:check).source_location.fetch(0))
      expected = File.realpath(ARGV.fetch(0))
      abort "CORE_NOT_FROM_INSTALLED_GEM=#{source}" unless source.start_with?(expected + File::SEPARATOR)
      puts "RUBYVOW_CORE=#{source}"
    RUBY
    probe_out, probe_err, probe_process = Open3.capture3(RbConfig.ruby, "-I", installed_lib, "-e", probe_code, installed_lib)
    unless probe_process.success?
      return { "test" => relative_test, "status" => "REFUTED", "missing" => [], "executed" => false,
        "exit_code" => probe_process.exitstatus, "output" => probe_out, "error" => probe_err,
        "load_provenance" => { "expected_gem_lib" => installed_lib, "verified" => false } }
    end
    test_loader = <<~'RUBY'
      expected = File.realpath(ENV.fetch("RUBYVOW_EXPECTED_GEM_ROOT"))
      features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
      abort "RUBYVOW_IN_TREE_OR_MISSING_FEATURE=#{features.inspect}" if
        features.empty? || features.any? { |path| !path.start_with?(expected + File::SEPARATOR) }
      puts "RUBYVOW_LOAD_AUDIT=PASS GEM_ROOT=#{expected} FEATURES=#{features.length}"
      load ARGV.fetch(0)
    RUBY
    stdout, stderr, process = Open3.capture3(environment, RbConfig.ruby, "-I", installed_lib, "-r", "rubyvow",
      "-e", test_loader, File.join(root, relative_test), chdir: root)
    counts = stdout.to_s.scan(/([0-9]+) runs?, ([0-9]+) assertions?, ([0-9]+) failures?, ([0-9]+) errors?, ([0-9]+) skips?/).last
    load_audit = stdout.to_s.include?("RUBYVOW_LOAD_AUDIT=PASS")
    clean = process.success? && load_audit && counts && counts[2].to_i.zero? && counts[3].to_i.zero? && counts[4].to_i.zero?
    missing_suite = counts && counts[4].to_i.positive?
    { "test" => relative_test, "status" => clean ? "TESTED" : (missing_suite ? "UNSUPPORTED" : "REFUTED"),
      "missing" => missing_suite ? ["suite skipped one or more external checks"] : [], "executed" => clean, "exit_code" => process.exitstatus,
      "output" => stdout, "error" => stderr,
      "load_provenance" => { "expected_gem_lib" => installed_lib, "probe_output" => probe_out,
        "suite_process_marker" => stdout.lines.find { |line| line.start_with?("RUBYVOW_LOAD_AUDIT=") }.to_s.strip,
        "verified" => load_audit, "test_command_load_paths" => [installed_lib],
        "in_tree_rubyvow_lib_added" => false } }
  end

  def run_in_tree_substitution_control(gem_root)
    root = File.expand_path("../..", __dir__)
    expected = File.realpath(gem_root)
    code = <<~'RUBY'
      require File.join(ARGV.fetch(0), "lib", "rubyvow")
      source = File.realpath(RubyVow::Core.method(:check).source_location.fetch(0))
      expected = File.realpath(ARGV.fetch(1))
      abort "SUBSTITUTION_GUARD_FAILED source=#{source}" if source.start_with?(expected + File::SEPARATOR)
      puts "REJECTED_IN_TREE_RUBYVOW source=#{source}"
    RUBY
    output, error, process = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), "-e", code, root, expected)
    { "status" => process.success? && output.start_with?("REJECTED_IN_TREE_RUBYVOW") ? "REJECTED_IN_TREE_RUBYVOW" : "FAILED",
      "output" => output, "error" => error, "exit_code" => process.exitstatus }
  end

  def installed_gem_tree_digest(gem_root)
    files = Dir.glob(File.join(gem_root, "{lib,exe}/**/*"), File::FNM_EXTGLOB).select { |path| File.file?(path) }.sort
    digest = Digest::SHA256.new
    files.each do |path|
      digest.update(path.delete_prefix(gem_root).tr("\\", "/"))
      digest.update("\0")
      digest.update(File.binread(path))
      digest.update("\0")
    end
    digest.hexdigest
  end

  def run_task_replay_evidence(gem_root)
    task_child = <<~'RUBY'
      require "rubyvow"
      require "digest"
      require "json"
      expected_root = File.realpath(ARGV.fetch(0))
      source = File.realpath(RubyVow::Runtime.method(:scope).source_location.fetch(0))
      abort "RUBYVOW_NOT_FROM_INSTALLED_GEM" unless source.start_with?(expected_root + File::SEPARATOR)
      events = []
      release_count = 0
      resource = RubyVow::Runtime::ResourceScope.new([
        { name: "App::Store", needs: [], acquire: ->(_) { events << "store_acquired"; Object.new },
          release: ->(_store) { release_count += 1; events << "store_released" } }
      ])
      begin
        resource.run do
          RubyVow::Runtime::TaskScope.new(limit: 2).run do |scope|
            started = Queue.new
            scope.fork do |token|
              events << "sibling_started"
              started << true
              begin
                loop { token.check!; Thread.pass }
              rescue RubyVow::Runtime::TaskScopeError
                events << "sibling_cancelled"
                raise
              end
            end
            started.pop
            failed = scope.fork { |_token| events << "failing_child"; raise "controlled child failure" }
            begin
              scope.await(failed)
            rescue RuntimeError => error
              events << "failure_observed:#{error.message}"
            end
          end
        end
      rescue RubyVow::Runtime::TaskScopeError
        events << "scope_joined_after_cancellation"
      end
      trace_program = Digest::SHA256.file(File.join(expected_root, "lib/rubyvow/runtime/tasks.rb")).hexdigest
      scheduler = RubyVow::Runtime::VirtualScheduler.new(program_digest: trace_program, seed: 41, max_events: 8, choices: [1])
      scheduler.schedule(time: 1, kind: "store_response", payload: { "order" => 1 })
      scheduler.schedule(time: 1, kind: "child_failure", payload: { "task" => 1 })
      scheduler.schedule(time: 2, kind: "task_join", payload: { "task" => 0 })
      virtual = scheduler.run
      puts JSON.generate({ "gem_source" => source, "events" => events, "resource_events" => resource.events,
        "release_count" => release_count, "virtual_status" => virtual.fetch("status"),
        "snapshot" => scheduler.snapshot })
    RUBY
    task_stdout, task_stderr, task_status = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"),
      "-e", task_child, gem_root)
    task = JSON.parse(task_stdout)
    events = task.fetch("events")
    cancel_index = events.index("sibling_cancelled")
    release_index = events.index("store_released")
    release_count = task.fetch("release_count")
    snapshot = task.fetch("snapshot")
    trace_program = snapshot.fetch("program_digest")
    replay_child = <<~'RUBY'
      require "rubyvow"
      require "json"
      program_digest = ARGV.fetch(0)
      def schedule(digest)
        RubyVow::Runtime::VirtualScheduler.new(program_digest: digest, seed: 41, max_events: 8, choices: [1])
          .schedule(time: 1, kind: "store_response", payload: { "order" => 1 })
          .schedule(time: 1, kind: "child_failure", payload: { "task" => 1 })
          .schedule(time: 2, kind: "task_join", payload: { "task" => 0 })
      end
      saved = JSON.parse(STDIN.read)
      replay = schedule(program_digest).replay(saved)
      tampered = Marshal.load(Marshal.dump(saved))
      tampered.fetch("trace").first["payload"] = { "changed" => true }
      tamper = schedule(program_digest).replay(tampered)
      changed = schedule("changed-#{program_digest}").replay(saved)
      puts JSON.generate({ "replay_status" => replay.fetch("status"),
        "tamper_status" => tamper.fetch("status"), "changed_program_status" => changed.fetch("status") })
    RUBY
    replay_stdout, replay_stderr, replay_status = Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"),
      "-e", replay_child, trace_program, stdin_data: JSON.generate(snapshot))
    replay = JSON.parse(replay_stdout)
    { "task_status" => task_status.success? ? "TESTED" : "REFUTED", "task_stdout" => task_stdout,
      "task_stderr" => task_stderr, "events" => events, "resource_events" => task.fetch("resource_events"),
      "release_count" => release_count, "cancel_index" => cancel_index || -1, "release_index" => release_index || -1,
      "replay_status" => replay.fetch("replay_status"), "tamper_status" => replay.fetch("tamper_status"),
      "changed_program_status" => replay.fetch("changed_program_status"),
      "replay_stdout" => replay_stdout, "replay_stderr" => replay_stderr,
      "replay_process_status" => replay_status.success? ? "TESTED" : "REFUTED" }
  end

  def write_t40_evidence(evidence)
    root = File.expand_path("../..", __dir__)
    directory = File.join(root, "artifacts")
    FileUtils.mkdir_p(directory)
    path = File.join(directory, "t40-e2e.json")
    temporary = "#{path}.tmp-#{Process.pid}-#{SecureRandom.hex(6)}"
    File.write(temporary, JSON.pretty_generate(evidence) + "\n")
    File.rename(temporary, path)
    path
  ensure
    File.delete(temporary) if temporary && File.file?(temporary)
  end
end
