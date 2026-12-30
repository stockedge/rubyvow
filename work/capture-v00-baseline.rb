# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "optparse"
require "pathname"
require "rbconfig"
require "rubygems/package"
require "stringio"
require "tmpdir"
require "timeout"
require_relative "../lib/rubyvow/cli"
require_relative "../lib/rubyvow/dependency_closure"

module RubyVowV00Baseline
  module_function

  def capture(root: File.expand_path("..", __dir__), ruby_exe: RbConfig.ruby,
              upstream_root: ENV["RUBYLEMMA_ROOT"], lock_path: nil, bootstrap_lock_path: nil, timeout_seconds: 120)
    root = File.realpath(root)
    lock_path ||= File.join(root, "upstream.lock.json")
    bootstrap_lock_path ||= File.join(root, "bootstrap.lock.json")
    upstream_lock = JSON.parse(File.read(lock_path), allow_duplicate_key: false)
    bootstrap_lock = JSON.parse(File.read(bootstrap_lock_path), allow_duplicate_key: false)
    ruby_exe = File.realpath(ruby_exe)
    report = {
      "schema" => 1, "kind" => "v00_local_baseline_capture", "approved" => false,
      "plan_state_effect" => "NONE", "independent_review" => "NOT_REVIEWED",
      "root" => root, "lock_path" => relative(lock_path, root),
      "lock_sha256" => Digest::SHA256.file(lock_path).hexdigest,
      "bootstrap_lock_path" => relative(bootstrap_lock_path, root),
      "bootstrap_lock_sha256" => Digest::SHA256.file(bootstrap_lock_path).hexdigest,
      "ruby_executable" => ruby_exe,
      "source_bindings" => source_bindings(root, lock_path, bootstrap_lock_path),
      "plan_binding" => plan_binding(root),
      "upstream" => verify_upstream(upstream_root, upstream_lock),
      "runtime_matrix" => runtime_matrix(root, ruby_exe, bootstrap_lock, timeout_seconds),
      "fail_closed_controls" => fail_closed_controls,
      "unchanged_app_baseline" => rails_baseline(root, ruby_exe, timeout_seconds),
      "test_execution" => run_test_suite(root, ruby_exe, timeout_seconds),
      "bootstrap_replay" => run_full_bootstrap(root, ruby_exe, upstream_root, timeout_seconds)
    }
    report["upstream_experiments"] = run_upstream_experiments(upstream_root, ruby_exe, upstream_lock, timeout_seconds)
    report["status"] = capture_complete?(report) ? "CAPTURED_UNREVIEWED" : "INCOMPLETE_CAPTURE"
    report["complete"] = report["status"] == "CAPTURED_UNREVIEWED"
    report
  rescue StandardError => error
    { "schema" => 1, "kind" => "v00_local_baseline_capture", "status" => "INCOMPLETE_CAPTURE",
      "complete" => false, "approved" => false, "plan_state_effect" => "NONE",
      "independent_review" => "NOT_REVIEWED", "errors" => [{ "class" => error.class.name, "message" => error.message }] }
  end

  def verify_upstream(upstream_root, lock)
    return { "status" => "UNVERIFIED", "reason" => "RUBYLEMMA_ROOT was not supplied" } if upstream_root.to_s.empty?
    path = File.realpath(upstream_root)
    return { "status" => "UNVERIFIED", "reason" => "checkout path is not a directory" } unless File.directory?(path)

    revision = git(path, "rev-parse", "HEAD")
    remote = git(path, "remote", "get-url", "origin")
    dirty = git(path, "status", "--porcelain")
    locked = lock.fetch("dependencies").fetch("rubylemma")
    revision_ok = revision.fetch("status") == 0 && revision.fetch("stdout").strip == locked.fetch("revision")
    remote_provenance = verify_remote_origin(remote.fetch("stdout").strip, locked.fetch("repository"), locked.fetch("revision"))
    remote_ok = remote.fetch("status") == 0 && remote_provenance.fetch("valid")
    clean = dirty.fetch("status") == 0 && dirty.fetch("stdout").empty?
    { "status" => revision_ok && remote_ok && clean ? "VERIFIED" : "REJECTED",
      "path" => path, "locked_revision" => locked.fetch("revision"),
      "observed_revision" => revision.fetch("stdout").strip,
      "locked_repository" => locked.fetch("repository"), "observed_remote" => remote.fetch("stdout").strip,
      "remote_provenance" => remote_provenance, "clean" => clean,
      "git_commands" => [revision, remote, dirty] }
  rescue StandardError => error
    { "status" => "UNVERIFIED", "path" => upstream_root.to_s,
      "reason" => "#{error.class}: #{error.message}" }
  end

  def verify_remote_origin(remote, repository, revision, seen: [])
    normalized_repository = repository.sub(/\.git\z/, "")
    normalized_remote = remote.sub(/\.git\z/, "")
    return { "valid" => true, "kind" => "canonical_url", "observed" => remote } if normalized_remote == normalized_repository
    return { "valid" => false, "kind" => "unverified_remote", "observed" => remote } unless File.directory?(remote)

    path = File.realpath(remote)
    return { "valid" => false, "kind" => "remote_cycle", "path" => path } if seen.include?(path) || seen.length >= 8
    origin = git(path, "remote", "get-url", "origin")
    head = git(path, "rev-parse", "HEAD")
    dirty = git(path, "status", "--porcelain")
    nested = if origin.fetch("status") == 0
               verify_remote_origin(origin.fetch("stdout").strip, repository, revision, seen: seen + [path])
             else
               { "valid" => false, "kind" => "origin_unavailable" }
             end
    valid = origin.fetch("status") == 0 && origin.fetch("stdout").strip.sub(/\.git\z/, "") == normalized_repository &&
      head.fetch("status") == 0 && head.fetch("stdout").strip == revision
    valid ||= nested.fetch("valid") && head.fetch("status") == 0 && head.fetch("stdout").strip == revision
    { "valid" => valid, "kind" => "local_verified_mirror", "path" => path,
      "origin" => origin.fetch("stdout").strip, "revision" => head.fetch("stdout").strip,
      "working_tree_clean" => dirty.fetch("status") == 0 && dirty.fetch("stdout").empty?,
      "nested_provenance" => nested }
  rescue StandardError => error
    { "valid" => false, "kind" => "unverified_remote", "observed" => remote,
      "reason" => "#{error.class}: #{error.message}" }
  end

  def runtime_matrix(root, ruby_exe, lock, timeout_seconds)
    app = File.join(root, "test", "fixtures", "t12_rails_policy")
    return { "status" => "UNVERIFIED", "reason" => "locked Rails fixture is missing" } unless File.directory?(app)
    env = child_env(ruby_exe, app)
    script = <<~'RUBY'
      require "json"
      require "rails"
      require "sqlite3"
      require "rubygems"
      require "bundler"
      puts JSON.generate({ ruby: RUBY_VERSION, engine: RUBY_ENGINE, platform: RUBY_PLATFORM,
        bundler: Gem::Specification.find_by_name("bundler").version.to_s, rails: Rails.version, sqlite3: SQLite3::VERSION,
        rspec_rails: Gem::Specification.find_by_name("rspec-rails").version.to_s })
    RUBY
    result = run([ruby_exe, "-e", script], env: env, chdir: app,
      timeout_seconds: timeout_seconds)
    observed = result["status"] == 0 ? JSON.parse(result.fetch("stdout").lines.last) : nil
    expected = lock.fetch("rails_fixture").transform_values { |value| value.is_a?(Hash) ? value["version"] : value }
    expected["ruby"] = lock.dig("runtime", "ruby", "requirement")
    checks = observed && {
      "ruby" => Gem::Requirement.new(expected.fetch("ruby")).satisfied_by?(Gem::Version.new(observed.fetch("ruby"))),
      "bundler" => observed.fetch("bundler") == expected.fetch("bundler"),
      "rails" => observed.fetch("rails") == expected.fetch("rails"),
      "sqlite3" => observed.fetch("sqlite3") == expected.fetch("sqlite3"),
      "rspec_rails" => observed.fetch("rspec_rails") == expected.fetch("rspec-rails")
    }
    { "status" => result["status"] == 0 && checks.values.all? ? "VERIFIED" : "UNVERIFIED",
      "selected_combination" => observed, "expected" => expected, "checks" => checks,
      "command" => result.fetch("command"), "exit_code" => result["status"],
      "stdout" => result["stdout"], "stderr" => result["stderr"] }
  rescue StandardError => error
    { "status" => "UNVERIFIED", "reason" => "#{error.class}: #{error.message}" }
  end

  def rails_baseline(root, ruby_exe, timeout_seconds)
    source = File.join(root, "test", "fixtures", "t12_rails_policy")
    return { "status" => "UNVERIFIED", "reason" => "synthetic Rails app fixture is missing" } unless File.directory?(source)
    before = file_manifest(source)
    Dir.mktmpdir("rubyvow-v00-rails-") do |temporary|
      app = File.join(temporary, "app")
      FileUtils.cp_r(source, app)
      script = <<~'RUBY'
        require "json"
        ENV["RAILS_ENV"] = "test"
        Dir.chdir(ARGV.fetch(0))
        require "tzinfo"
        require "tzinfo/data"
        TZInfo::DataSource.set(:ruby)
        require File.join(Dir.pwd, "config/environment")
        require "rack/mock"
        abort "RubyVow loaded in unmodified app baseline" if $LOADED_FEATURES.any? { |path| path.match?(%r{[/\\]rubyvow[/\\]}) }
        ActiveRecord::MigrationContext.new(File.join(Dir.pwd, "db/migrate")).migrate
        cross_admin = User.create!(tenant_id: 20, admin: true)
        owner = User.create!(id: 7, tenant_id: 10, admin: false)
        denied_document = Document.create!(tenant_id: 10, owner_id: 99, status: "pending")
        owner_document = Document.create!(tenant_id: 10, owner_id: owner.id, status: "pending")
        mutant_document = Document.create!(tenant_id: 10, owner_id: 99, status: "pending")
        request = Rack::MockRequest.new(Rails.application)
        denied = request.post("/documents/#{denied_document.id}/authorize", "HTTP_X_ACTOR_ID" => cross_admin.id.to_s, "HTTP_HOST" => "example.test")
        denied_state = Document.find(denied_document.id).status
        owner_response = request.post("/documents/#{owner_document.id}/authorize", "HTTP_X_ACTOR_ID" => owner.id.to_s, "HTTP_HOST" => "example.test")
        owner_state = Document.find(owner_document.id).status
        mutant = request.post("/documents/#{mutant_document.id}/authorize?mutant=1", "HTTP_X_ACTOR_ID" => cross_admin.id.to_s, "HTTP_HOST" => "example.test")
        mutant_state = Document.find(mutant_document.id).status
        result = { ruby: RUBY_VERSION, rails: Rails.version, rubyvow_loaded: false,
          cross_tenant_admin: { status: denied.status, db_state: denied_state },
          same_tenant_owner: { status: owner_response.status, db_state: owner_state },
          unsafe_mutant_control: { status: mutant.status, db_state: mutant_state } }
        puts "V00_BASELINE=#{JSON.generate(result)}"
      RUBY
      env = child_env(ruby_exe, app).merge("RAILS_ENV" => "test")
      result = run([ruby_exe, "-e", script, app], env: env,
        chdir: app, timeout_seconds: timeout_seconds)
      match = result.fetch("stdout").match(/^V00_BASELINE=(\{.*\})$/)
      observed = match && JSON.parse(match[1])
      after = file_manifest(source)
      controls_ok = observed && observed.dig("cross_tenant_admin", "status") == 403 && observed.dig("cross_tenant_admin", "db_state") == "pending" &&
        observed.dig("same_tenant_owner", "status") == 204 && observed.dig("same_tenant_owner", "db_state") == "approved" &&
        observed.dig("unsafe_mutant_control", "status") == 204 && observed.dig("unsafe_mutant_control", "db_state") == "approved" &&
        observed["rubyvow_loaded"] == false
      { "status" => result["status"] == 0 && before == after && controls_ok ? "VERIFIED" : "REJECTED",
        "fixture" => relative(source, root), "fixture_file_count" => before.length,
        "fixture_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(before)),
        "source_unchanged_after_run" => before == after, "controls" => observed,
        "command" => result.fetch("command"), "exit_code" => result["status"],
        "stdout" => result["stdout"], "stderr" => result["stderr"] }
    end
  rescue StandardError => error
    { "status" => "UNVERIFIED", "reason" => "#{error.class}: #{error.message}" }
  end

  def run_upstream_experiments(upstream_root, ruby_exe, lock, timeout_seconds)
    upstream = verify_upstream(upstream_root, lock)
    return { "status" => "UNVERIFIED", "reason" => upstream.fetch("reason", upstream.fetch("status")), "experiments" => [] } unless upstream["status"] == "VERIFIED"
    root = upstream.fetch("path")
    Dir.mktmpdir("rubyvow-v00-rubylemma-") do |temporary|
      disposable = File.join(temporary, "checkout")
      copy = copy_tracked_checkout(root, disposable)
      FileUtils.mkdir_p(File.join(disposable, "rails_formal", "evidence"))
      isolated_env = { "RUBYLEMMA_ROOT" => nil }
      demo = run([ruby_exe, File.join(disposable, "tools", "run_spec_only_demo.rb")], env: isolated_env, chdir: disposable,
        timeout_seconds: timeout_seconds)
      demo_expectations = %w[DEMO_Q1=answerable_from_spec Q2=unsupported Q4=underspecified Q5=evidence_stale/impl_violates_approved_spec]
      demo["expected_markers"] = demo_expectations
      demo["observation_status"] = demo["status"] == 0 && demo_expectations.all? { |marker| demo.fetch("stdout").include?(marker) } ? "MATCHED_EXPECTATION" : "MISMATCH"
      controls = %w[AdminPolicy AdminAndActivePolicy RaisingAdminPolicy].map do |klass|
        source = File.join(disposable, "test", "fixtures", "version_space", "admin_policy.rb")
        spec = File.join(disposable, "test", "fixtures", "version_space", "admin_policy.json")
        command = [ruby_exe, File.join(disposable, "tools", "version_space_cegis.rb"), "--allow-execution",
          "--spec", spec, "--impl-file", source, "--class", klass, "--method", "allowed?"]
        control_env = isolated_env.merge("Z3_BIN" => ENV["RUBYVOW_Z3"])
        result = run(command, env: control_env,
          chdir: disposable, timeout_seconds: timeout_seconds)
        result["control"] = klass
        expected = case klass
                   when "AdminPolicy" then { "exit_code" => 0, "status" => "converged_for_supplied_candidates",
                     "converged" => true, "remaining_candidates" => ["admin"] }
                   when "AdminAndActivePolicy" then { "exit_code" => 0, "status" => "converged_for_supplied_candidates",
                     "converged" => true, "remaining_candidates" => ["admin and active"] }
                   when "RaisingAdminPolicy" then { "exit_code" => 1, "status" => "runtime_error",
                     "converged" => false, "stop_reason" => "runtime_error",
                     "remaining_candidates" => ["admin", "admin and active"] }
                   end
        begin
          result["report"] = JSON.parse(result.fetch("stdout"))
          observed = result.fetch("report")
          expected_match = result.fetch("status") == expected.fetch("exit_code") && observed["converged"] == expected.fetch("converged")
          expected_match &&= observed["status"] == expected.fetch("status")
          expected_match &&= observed["remaining_candidates"] == expected.fetch("remaining_candidates") if expected.key?("remaining_candidates")
          expected_match &&= observed["stop_reason"] == expected.fetch("stop_reason") if expected.key?("stop_reason")
          result["expected"] = expected
          result["observation_status"] = expected_match ? "MATCHED_EXPECTATION" : "MISMATCH"
        rescue JSON::ParserError
          result["observation_status"] = "INVALID"
        end
        result
      end
      neutral_path = File.join(disposable, "test", "neutral_rails_real_integration_test.rb")
      neutral_env = isolated_env.merge("PATH" => [File.dirname(ruby_exe), ENV.fetch("PATH", "")].reject(&:empty?).join(File::PATH_SEPARATOR),
        "BUNDLE_GEMFILE" => nil, "ML50_RAILS_REPORT" => nil)
      neutral = run([ruby_exe, neutral_path], env: neutral_env, chdir: disposable, timeout_seconds: timeout_seconds)
      neutral["test_counts"] = parse_test_counts(neutral.fetch("stdout"))
      neutral["observation_status"] = neutral.fetch("status") == 0 && neutral.fetch("test_counts").then do |counts|
        counts && counts.fetch("runs").positive? && counts.fetch("assertions").positive? &&
          counts.fetch("failures").zero? && counts.fetch("errors").zero? && counts.fetch("skips").zero?
      end ? "VERIFIED" : "MISMATCH"
      { "status" => demo["observation_status"] == "MATCHED_EXPECTATION" &&
          controls.all? { |item| item["observation_status"] == "MATCHED_EXPECTATION" } &&
          neutral["observation_status"] == "VERIFIED" ? "OBSERVED" : "INCOMPLETE",
        "disposable_copy" => true, "copy_file_count" => copy.fetch("file_count"),
        "copy_manifest_sha256" => copy.fetch("manifest_sha256"),
        "demo" => demo, "cegis_controls" => controls, "neutral_rails_integration" => neutral }
    end
  rescue StandardError => error
    { "status" => "INCOMPLETE", "reason" => "#{error.class}: #{error.message}", "experiments" => [] }
  end

  def copy_tracked_checkout(source, destination)
    FileUtils.mkdir_p(destination)
    stdout, stderr, status = Open3.capture3("git", "-C", source, "ls-files", "-z")
    raise "cannot enumerate pinned checkout files: #{stderr}" unless status.success?
    files = stdout.split("\0").reject(&:empty?).select { |path| required_upstream_path?(path) }
    raise "pinned checkout has no tracked files" if files.empty?
    root = File.realpath(source)
    target = File.realpath(destination)
    manifest = files.sort.map do |relative_path|
      relative_path = relative_path.tr("/", File::SEPARATOR)
      raise "unsafe tracked path" if Pathname.new(relative_path).absolute? || relative_path.split(File::SEPARATOR).include?("..")
      original = File.join(root, relative_path)
      metadata = File.lstat(original)
      raise "tracked symlinks are not copied" if metadata.symlink?
      next unless metadata.file?
      output = File.expand_path(relative_path, target)
      raise "copy target escapes temporary checkout" unless output.start_with?(target + File::SEPARATOR)
      FileUtils.mkdir_p(File.dirname(output))
      FileUtils.copy_file(original, output)
      { "path" => relative_path.tr("\\", "/"), "sha256" => Digest::SHA256.file(original).hexdigest }
    end
    manifest.compact!
    { "file_count" => manifest.length,
      "manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(manifest)) }
  end

  def required_upstream_path?(path)
    path == "tools/run_spec_only_demo.rb" || path == "tools/version_space_cegis.rb" || path.start_with?("lib/") ||
      path == "test/neutral_rails_real_integration_test.rb" ||
      path.start_with?("test/fixtures/version_space/") ||
      path.start_with?("test/fixtures/rails_demo/neutral_rails_consumer/") ||
      path == "test/fixtures/rspec_expectation_extractor/amount_approval_rule.rb"
  end

  def capture_complete?(report)
    report.dig("upstream", "status") == "VERIFIED" &&
      report.dig("runtime_matrix", "status") == "VERIFIED" &&
      report.dig("fail_closed_controls", "status") == "VERIFIED" &&
      report.dig("unchanged_app_baseline", "status") == "VERIFIED" &&
      report.dig("test_execution", "status_label") == "VERIFIED" &&
      report.dig("bootstrap_replay", "status") == "READY" &&
      report.dig("upstream_experiments", "status") == "OBSERVED"
  end

  def run_test_suite(root, ruby_exe, timeout_seconds)
    test_path = File.join(root, "test", "v00_baseline_capture_test.rb")
    env = { "PATH" => [File.dirname(ruby_exe), ENV.fetch("PATH", "")].reject(&:empty?).join(File::PATH_SEPARATOR),
      "BUNDLE_GEMFILE" => nil, "RUBYLEMMA_ROOT" => nil, "ML50_RAILS_REPORT" => nil }
    command = [ruby_exe, "-I", File.join(root, "lib"), test_path]
    result = run(command, env: env, chdir: root, timeout_seconds: timeout_seconds)
    counts = parse_test_counts(result.fetch("stdout"))
    valid = result.fetch("status") == 0 && counts && counts.fetch("runs").positive? &&
      counts.fetch("failures").zero? && counts.fetch("errors").zero? && counts.fetch("skips").zero?
    result.merge("status_label" => valid ? "VERIFIED" : "FAILED", "test_counts" => counts,
      "replay_command" => command)
  end

  def run_full_bootstrap(root, ruby_exe, upstream_root, timeout_seconds)
    command = [ruby_exe, File.join(root, "bin", "bootstrap"), "--profile", "full", "--format", "json"]
    env = { "PATH" => [File.dirname(ruby_exe), ENV.fetch("PATH", "")].reject(&:empty?).join(File::PATH_SEPARATOR),
      "RUBYVOW_RUBY" => ruby_exe, "RUBYLEMMA_ROOT" => upstream_root,
      "RUBYVOW_Z3" => ENV["RUBYVOW_Z3"], "RUBYVOW_LEAN" => ENV["RUBYVOW_LEAN"] }
    result = run(command, env: env, chdir: root, timeout_seconds: timeout_seconds)
    parsed = JSON.parse(result.fetch("stdout"))
    { "status" => result.fetch("status") == 0 && parsed["status"] == "READY" ? "READY" : "INCOMPLETE",
      "command" => command, "exit_code" => result.fetch("status"), "report" => parsed,
      "stderr" => result.fetch("stderr") }
  rescue JSON::ParserError => error
    { "status" => "INCOMPLETE", "command" => command, "exit_code" => result && result["status"],
      "parse_error" => error.message, "stdout" => result && result["stdout"], "stderr" => result && result["stderr"] }
  end

  def parse_test_counts(output)
    match = output.to_s.scan(/^\s*(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\s*$/).last
    return unless match
    %w[runs assertions failures errors skips].zip(match.map(&:to_i)).to_h
  end

  def plan_binding(root)
    plan_path = File.join(root, "work", "plan.json")
    ledger_path = File.join(root, "WORK_LEDGER.md")
    plan = JSON.parse(File.read(plan_path))
    item = plan.fetch("items").find { |candidate| candidate.fetch("id") == "V00" }
    raise "V00 plan item is missing" unless item
    { "plan_path" => "work/plan.json", "plan_sha256" => Digest::SHA256.file(plan_path).hexdigest,
      "ledger_path" => "WORK_LEDGER.md", "ledger_sha256" => Digest::SHA256.file(ledger_path).hexdigest,
      "item_id" => "V00", "state" => item.fetch("state"),
      "evidence_is_empty" => item["evidence"].nil?, "plan_state_effect" => "NONE" }
  end

  def write_report(report, path, root: File.expand_path("..", __dir__))
    root = File.realpath(root)
    destination = File.expand_path(path, root)
    raise ArgumentError, "output path must stay inside repository" unless destination.start_with?(root + File::SEPARATOR)
    parent = File.dirname(destination)
    relative_parent = parent == root ? "" : parent.delete_prefix(root + File::SEPARATOR)
    cursor = root
    relative_parent.split(File::SEPARATOR).reject(&:empty?).each do |component|
      cursor = File.join(cursor, component)
      raise ArgumentError, "output directory cannot traverse symlinks" if File.symlink?(cursor)
      if File.exist?(cursor)
        raise ArgumentError, "output parent is not a directory" unless File.directory?(cursor)
      else
        Dir.mkdir(cursor)
      end
    end
    real_parent = File.realpath(parent)
    raise ArgumentError, "output directory resolves outside repository" unless real_parent == root || real_parent.start_with?(root + File::SEPARATOR)
    raise ArgumentError, "output file cannot be a symlink" if File.symlink?(destination)
    File.binwrite(destination, JSON.pretty_generate(report) + "\n")
    destination
  end

  def fail_closed_controls
    empty_proved = RubyVow::CLI.adjudicate("status" => "PROVED", "obligations" => [])
    assumption = { "id" => "v00_control", "status" => "PROVED", "backend" => "lean",
      "assurance" => "kernel_checked", "basis" => "relative_to_tcb",
      "assumptions" => ["x > 0", "x <= 0"],
      "evidence" => { "used_axioms" => [], "approved_axiom_types" => {} } }
    policy_result = RubyVow::DependencyClosure.validate_axiom_policy([assumption], { "allowed_axiom_types" => {} })
    ok = empty_proved == 3 && policy_result.fetch(:status) == "UNKNOWN" &&
      policy_result.dig(:errors, 0, :code) == "EXTERNAL_ASSUMPTIONS_PRESENT"
    { "status" => ok ? "VERIFIED" : "REJECTED",
      "empty_proved_obligations_exit" => empty_proved,
      "external_assumptions_status" => policy_result.fetch(:status),
      "external_assumptions_code" => policy_result.dig(:errors, 0, :code),
      "expected" => { "empty_proved_obligations_exit" => 3,
        "external_assumptions_status" => "UNKNOWN", "external_assumptions_code" => "EXTERNAL_ASSUMPTIONS_PRESENT" } }
  end

  def source_bindings(root, upstream_lock_path, bootstrap_lock_path)
    paths = [__FILE__, File.join(root, "test", "v00_baseline_capture_test.rb"), upstream_lock_path,
      bootstrap_lock_path, File.join(root, "WORK_LEDGER.md"), File.join(root, "work", "plan.json"),
      File.join(root, "test", "fixtures", "t12_rails_policy", "Gemfile.lock")]
    paths.select { |path| File.file?(path) }.map do |path|
      { "source_path" => relative(path, root), "sha256" => Digest::SHA256.file(path).hexdigest,
        "canonical_lf_sha256" => canonical_lf_sha256(path) }
    end.sort_by { |entry| entry.fetch("source_path") }
  end

  def canonical_lf_sha256(path)
    text = File.binread(path).force_encoding(Encoding::UTF_8)
    return unless text.valid_encoding?
    Digest::SHA256.hexdigest(text.gsub(/\r\n?/, "\n"))
  end

  def file_manifest(path)
    Dir[File.join(path, "**", "*")].select { |entry| File.file?(entry) }.sort.map do |entry|
      { "path" => entry.delete_prefix(path + File::SEPARATOR).tr("\\", "/"),
        "sha256" => Digest::SHA256.file(entry).hexdigest }
    end
  end

  def child_env(ruby_exe, app)
    runtime_bin = File.dirname(ruby_exe)
    { "PATH" => [runtime_bin, ENV.fetch("PATH", "")].reject(&:empty?).join(File::PATH_SEPARATOR),
      "BUNDLE_GEMFILE" => File.join(app, "Gemfile"), "BUNDLE_FROZEN" => "true",
      "BUNDLE_WITHOUT" => "" }
  end

  def run(command, env: {}, chdir: nil, timeout_seconds: 120)
    stdout = stderr = ""
    status = nil
    Timeout.timeout(timeout_seconds) do
      stdout, stderr, process = Open3.capture3(env, *command, chdir: chdir)
      status = process.exitstatus || 128
    end
    { "command" => command, "status" => status, "stdout" => stdout, "stderr" => stderr }
  rescue Timeout::Error
    { "command" => command, "status" => 124, "stdout" => stdout, "stderr" => stderr, "timed_out" => true }
  end

  def git(path, *args)
    stdout, stderr, process = Open3.capture3("git", "-C", path, *args)
    { "command" => ["git", "-C", path, *args], "stdout" => stdout, "stderr" => stderr, "status" => process.exitstatus || 128 }
  end

  def relative(path, root)
    File.expand_path(path).delete_prefix(root + File::SEPARATOR).tr("\\", "/")
  end

  if $PROGRAM_NAME == __FILE__
    begin
      options = { root: File.expand_path("..", __dir__), ruby_exe: ENV["RUBYVOW_RUBY"] || RbConfig.ruby,
        upstream_root: ENV["RUBYLEMMA_ROOT"], output: nil }
      OptionParser.new do |parser|
        parser.on("--root PATH") { |value| options[:root] = value }
        parser.on("--ruby PATH") { |value| options[:ruby_exe] = value }
        parser.on("--rubylemma PATH") { |value| options[:upstream_root] = value }
        parser.on("--output PATH") { |value| options[:output] = value }
      end.parse!
      report = capture(root: options[:root], ruby_exe: options[:ruby_exe], upstream_root: options[:upstream_root])
      if options[:output]
        RubyVowV00Baseline.write_report(report, options[:output], root: options[:root])
      else
        puts(JSON.pretty_generate(report))
      end
      exit(report["complete"] ? 0 : 3)
    rescue StandardError => error
      warn JSON.generate({ "schema" => 1, "kind" => "v00_local_baseline_capture",
        "status" => "ERROR", "complete" => false, "approved" => false,
        "plan_state_effect" => "NONE", "errors" => [{ "code" => "CAPTURE_WRITE_FAILED",
          "class" => error.class.name }] })
      exit 2
    end
  end
end
