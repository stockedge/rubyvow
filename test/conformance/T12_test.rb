# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "json"
require "digest"
require "pathname"
require "tmpdir"
require "fileutils"
require "rubyvow/ir/expression"

class T12Test < Minitest::Test
  PROJECT_ROOT = Pathname(__dir__).join("../..").realpath
  FIXTURE = PROJECT_ROOT.join("test/fixtures/t12_rails_policy")

  RAILS_HARNESS = <<~'RUBY'
    app_root, gem_home, contract_path, spec_path, truth_table_path, base_gem_path = ARGV
    ENV["RAILS_ENV"] = "test"
    Dir.chdir(app_root)
    repaired_policy_path = ENV["RUBYVOW_T40_REPAIRED_POLICY"]
    if repaired_policy_path && !repaired_policy_path.empty?
      require "digest"
      repaired_policy_path = File.realpath(repaired_policy_path)
      File.binwrite(File.join(app_root, "app/policies/document_policy.rb"), File.binread(repaired_policy_path))
      puts "T40_REPAIRED_POLICY_LOADED=#{Digest::SHA256.file(repaired_policy_path).hexdigest}"
    end
    require "fileutils"
    require "open3"
    require File.join(app_root, "config/environment")
    require "rack/mock"

    recognized = Rails.application.routes.recognize_path("/documents/1/authorize", method: :post)
    abort "T12 route did not resolve: #{recognized.inspect}" unless
      recognized[:controller] == "t12" && recognized[:action] == "authorize"
    ActiveRecord::MigrationContext.new(File.join(app_root, "db/migrate")).migrate
    actor = User.create!(tenant_id: 20, admin: true)
    document = Document.create!(tenant_id: 10, owner_id: 7, status: "pending")
    rack = Rack::MockRequest.new(Rails.application)
    request = ->(query = "") do
      rack.post("/documents/#{document.id}/authorize#{query}",
                "HTTP_X_ACTOR_ID" => actor.id.to_s, "HTTP_HOST" => "example.test")
    end
    request_with_document_update_trace = ->(call) do
      updates = []
      subscriber = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
        sql = payload[:sql].to_s
        updates << sql if sql.match?(/\A\s*UPDATE\b/i) && sql.match?(/\bdocuments\b/i)
      end
      begin
        [call.call, updates]
      ensure
        ActiveSupport::Notifications.unsubscribe(subscriber)
      end
    end

    baseline, baseline_updates = request_with_document_update_trace.call(request)
    baseline_state = Document.find(document.id).status
    abort "baseline denied result mismatch: #{baseline.status}/#{baseline_state}" unless
      baseline.status == 403 && baseline_state == "pending"
    abort "denied request reached protected document update: #{baseline_updates.inspect}" unless baseline_updates.empty?

    require "rubyvow"
    installed_gem = Gem.loaded_specs.fetch("rubyvow")
    abort "RubyVow loaded outside isolated GEM_HOME: #{installed_gem.full_gem_path}" unless
      File.expand_path(installed_gem.full_gem_path).start_with?(File.expand_path(gem_home))
    loaded_rubyvow_features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }.map { |path| File.realpath(path) }
    abort "RubyVow feature loaded outside installed gem: #{loaded_rubyvow_features.inspect}" if
      loaded_rubyvow_features.empty? || loaded_rubyvow_features.any? do |path|
        !path.start_with?(File.realpath(installed_gem.full_gem_path) + File::SEPARATOR)
      end
    puts "RUBYVOW_LOAD_AUDIT=PASS GEM_ROOT=#{File.realpath(installed_gem.full_gem_path)} FEATURES=#{loaded_rubyvow_features.length}"
    gem_stage = request.call
    gem_stage_state = Document.find(document.id).status
    abort "gem stage changed request behavior" unless gem_stage.status == baseline.status && gem_stage_state == baseline_state

    contract_report = RubyVow::Core.check(contract_path)
    unless contract_report[:status] == "SMT_VALID" && contract_report[:complete] == false &&
        contract_report.fetch(:obligations).all? do |obligation|
          obligation[:status] == "SMT_VALID" && obligation.dig(:evidence, :lean_valid) == true &&
            obligation.dig(:evidence, :z3).to_s.match?(/unsat/i)
        end
      abort "Boolean policy proof failed: #{contract_report[:status]} #{contract_report[:obligations].inspect}"
    end
    parsed_contract = RubyVow::Frontend::Source.new(contract_path, File.read(contract_path)).parse
    parsed_method = parsed_contract.methods.fetch(0)
    expression = RubyVow::IR::Expression.new(parsed_method.fetch(:body))
    oracle = JSON.parse(File.read(truth_table_path)).fetch("truth_table")
    oracle.each do |row|
      env = row.slice("same_tenant", "admin", "owner")
      actual = expression.evaluate(env)
      abort "Bool truth table mismatch for #{env.inspect}: #{actual.inspect}" unless actual == row.fetch("allowed")
    end
    puts "T40_PHASE=language BOOL_ROWS=#{oracle.length}"
    if repaired_policy_path && !repaired_policy_path.empty?
      saved_actor = actor
      saved_document = document
      oracle.each do |row|
        actor = User.create!(tenant_id: row.fetch("same_tenant") ? 10 : 20, admin: row.fetch("admin"))
        document = Document.create!(tenant_id: 10,
          owner_id: row.fetch("owner") ? actor.id : actor.id + 10_000, status: "pending")
        response, updates = request_with_document_update_trace.call(request)
        actual = response.status == 204
        state = Document.find(document.id).status
        expected = row.fetch("allowed")
        abort "T40 repaired Rack policy mismatch for #{row.inspect}: #{response.status}/#{state}" unless
          actual == expected && state == (expected ? "approved" : "pending")
        abort "T40 repaired Rack update ordering mismatch for #{row.inspect}: #{updates.inspect}" unless
          updates.length == (expected ? 1 : 0)
      end
      actor = saved_actor
      document = saved_document
      puts "T40_REPAIRED_RACK=#{oracle.length}:PASS"
    end
    mutant_source = File.read(contract_path).sub(
      "    same_tenant && (admin || owner)\n",
      "    admin || (same_tenant && owner)\n"
    )
    mutant_path = File.join(app_root, "specs/document_policy_mutant.rbv")
    File.write(mutant_path, mutant_source)
    mutant_report = RubyVow::Core.check(mutant_path)
    unless mutant_report[:status] == "REFUTED" && mutant_report.fetch(:obligations).any? { |obligation| obligation[:status] == "REFUTED" }
      abort "inverted Boolean policy was not refuted: #{mutant_report[:status]} #{mutant_report[:obligations].inspect}"
    end
    witness = mutant_report.fetch(:obligations).find { |obligation| obligation[:status] == "REFUTED" }.fetch(:counterexample)
    unless witness && witness["same_tenant"] == false && witness["admin"] == true && witness["owner"] == false
      abort "policy mutant lacks cross-tenant admin witness: #{witness.inspect}"
    end
    contract_stage = request.call
    contract_state = Document.find(document.id).status
    abort "contract stage changed request behavior" unless contract_stage.status == baseline.status && contract_state == baseline_state

    before_reload = DocumentPolicy
    Rails.application.reloader.reload!
    after_reload = DocumentPolicy
    abort "Zeitwerk reload reused stale DocumentPolicy" if before_reload.equal?(after_reload)
    reload_stage = request.call
    reload_state = Document.find(document.id).status
    abort "reload changed authorization behavior: status=#{reload_stage.status} body=#{reload_stage.body.inspect} state=#{reload_state}" unless
      reload_stage.status == baseline.status && reload_state == "pending"

    mutant, mutant_updates = request_with_document_update_trace.call(-> { request.call("?mutant=1") })
    mutant_state = Document.find(document.id).status
    abort "admin-before-tenant mutant did not expose counterexample" unless
      mutant.status == 204 && mutant_state == "approved" && mutant_updates.length == 1

    require "rspec/core"
    rspec_status = RSpec::Core::Runner.run([spec_path])
    abort "RSpec policy suite failed: #{rspec_status}" unless rspec_status.zero?
    gem_path = File.realpath(installed_gem.full_gem_path)
    gem_spec_path = File.realpath(installed_gem.loaded_from)
    abort "RubyVow gem path escaped the isolated GEM_HOME" unless gem_path.start_with?(File.expand_path(gem_home) + File::SEPARATOR)
    abort "RubyVow gemspec escaped the isolated GEM_HOME" unless gem_spec_path.start_with?(File.expand_path(gem_home) + File::SEPARATOR)
    FileUtils.rm_rf(gem_path)
    FileUtils.rm_f(gem_spec_path)
    removed_env = { "GEM_HOME" => gem_home, "GEM_PATH" => [gem_home, base_gem_path].join(File::PATH_SEPARATOR),
      "RUBYOPT" => nil, "RAILS_ENV" => "test" }
    removed_probe = <<~'REMOVED_RUBY'
      app_root = ARGV.fetch(0)
      gem_home = ARGV.fetch(1)
      Dir.chdir(app_root)
      require File.join(app_root, "config/environment")
      require "rack/mock"
      abort "RubyVow gemspec remained after removal" unless Dir.glob(File.join(gem_home, "specifications", "rubyvow-*.gemspec")).empty?
      actor = User.find_by!(tenant_id: 20, admin: true)
      document = Document.find_by!(tenant_id: 10)
      document.update!(status: "pending")
      response = Rack::MockRequest.new(Rails.application).post("/documents/#{document.id}/authorize",
        "HTTP_X_ACTOR_ID" => actor.id.to_s, "HTTP_HOST" => "example.test")
      state = Document.find(document.id).status
      abort "removal changed the baseline policy: #{response.status}/#{state}" unless response.status == 403 && state == "pending"
      abort "RubyVow unexpectedly loaded after gem removal" if Gem.loaded_specs.key?("rubyvow")
      rubyvow_features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }
      abort "RubyVow code remained loaded after gem removal: #{rubyvow_features.inspect}" unless rubyvow_features.empty?
      puts "GEM_REMOVED=403:pending GEMSPEC=ABSENT LOADED_SPEC=ABSENT"
    REMOVED_RUBY
    removed_out, removed_err, removed_status = Open3.capture3(removed_env, RbConfig.ruby, "-e", removed_probe, app_root, gem_home)
    abort "removed-gem Rails probe failed: #{removed_err} #{removed_out}" unless removed_status.success?
    puts ["BASELINE=#{baseline.status}:#{baseline_state} GEM=#{gem_stage.status}:#{gem_stage_state}",
          "CONTRACT=#{contract_stage.status}:#{contract_state} RELOAD=#{reload_stage.status}",
          "MUTANT=#{mutant.status}:#{mutant_state} DENIED_UPDATES=#{baseline_updates.length} MUTANT_UPDATES=#{mutant_updates.length} CONTRACT_CHECK=#{contract_report[:status]} LEAN=VALID Z3=UNSAT BOOL_ROWS=#{oracle.length} INVERTED=#{mutant_report[:status]} RSpec=PASS GEM_REMOVED=403:pending GEMSPEC=ABSENT"].join(" ")
  RUBY

  def test_ir_counterexample_detects_admin_before_tenant_check
    fixture = JSON.parse(PROJECT_ROOT.join("test/fixtures/document_policy_conformance.json").read)
    source = RubyVow::IR::Expression.new(fixture.fetch("policy_ir"))
    mutant = RubyVow::IR::Expression.new("admin || (same_tenant && owner)")
    env = { "same_tenant" => false, "admin" => true, "owner" => false }
    assert_equal false, source.evaluate(env)
    assert_equal true, mutant.evaluate(env)
  end

  def test_real_rails_migration_gem_contract_reload_rspec_and_rack_counterexample
    ruby = ENV["RUBYVOW_RUBY"]
    skip "set RUBYVOW_RUBY to the isolated Ruby with Rails/sqlite3/RSpec" unless ruby && File.file?(ruby)
    probe, _probe_error, probe_status = Open3.capture3(ruby, "-e", "require 'rails'; require 'sqlite3'; require 'rspec/core'")
    skip "configured Ruby lacks Rails/sqlite3/RSpec: #{probe}" unless probe_status.success?

    z3 = ENV["RUBYVOW_Z3"]
    unless z3 && File.file?(z3)
      z3 = File.expand_path("../../../../work/z3_solver/z3_solver-5.3.3.0.data/data/bin/z3.exe", __dir__)
    end
    skip "explicit RUBYVOW_Z3 is unavailable" unless File.file?(z3)

    Dir.mktmpdir("rubyvow-t12-rails") do |root|
      app_root = File.join(root, "rails-app")
      FileUtils.cp_r(FIXTURE.to_s, app_root)
      gem_path = File.join(root, "rubyvow.gem")
      gem_home = File.join(root, "gem-home")
      Dir.mkdir(gem_home)

      built, build_error, build_status = Open3.capture3(
        ruby, "-S", "gem", "build", "rubyvow.gemspec", "--output", gem_path,
        chdir: PROJECT_ROOT.to_s
      )
      assert build_status.success?, "local gem build failed: #{build_error}\n#{built}"
      installed, install_error, install_status = Open3.capture3(
        ruby, "-S", "gem", "install", "--local", "--ignore-dependencies", "--no-document",
        "--install-dir", gem_home, gem_path
      )
      assert install_status.success?, "isolated gem install failed: #{install_error}\n#{installed}"

      base_gem_path, path_status = Open3.capture2(ruby, "-e", "puts Gem.path.join(File::PATH_SEPARATOR)")
      assert path_status.success?
      env = { "RAILS_ENV" => "test", "RUBYVOW_Z3" => z3, "RUBYOPT" => nil, "GEM_HOME" => gem_home,
              "GEM_PATH" => [gem_home, base_gem_path.strip].join(File::PATH_SEPARATOR) }
      repaired_policy = ENV["RUBYVOW_T40_REPAIRED_POLICY"]
      env["RUBYVOW_T40_REPAIRED_POLICY"] = repaired_policy if repaired_policy && !repaired_policy.empty?
      stdout, stderr, status = Open3.capture3(env, ruby, "-e", RAILS_HARNESS,
                                              app_root, gem_home,
                                              File.join(app_root, "specs/document_policy.rbv"),
                                              File.join(app_root, "spec/document_policy_spec.rb"),
                                              PROJECT_ROOT.join("test/fixtures/document_policy_conformance.json").to_s,
                                              base_gem_path.strip)
      assert status.success?, "isolated Rails policy app failed (#{status.exitstatus}): #{stderr}\n#{stdout}"
      assert_includes stdout, "BASELINE=403:pending GEM=403:pending CONTRACT=403:pending RELOAD=403"
      assert_includes stdout, "MUTANT=204:approved DENIED_UPDATES=0 MUTANT_UPDATES=1 CONTRACT_CHECK=SMT_VALID LEAN=VALID Z3=UNSAT BOOL_ROWS=8 INVERTED=REFUTED RSpec=PASS"
      assert_includes stdout, "GEM_REMOVED=403:pending GEMSPEC=ABSENT"
      if repaired_policy && !repaired_policy.empty?
        assert_includes stdout, "T40_REPAIRED_POLICY_LOADED=#{Digest::SHA256.file(repaired_policy).hexdigest}"
        assert_includes stdout, "T40_REPAIRED_RACK=8:PASS"
        assert_includes stdout, "T40_PHASE=language BOOL_ROWS=8"
      end
      required_markers = [
        "RUBYVOW_LOAD_AUDIT=PASS",
        "BASELINE=403:pending GEM=403:pending CONTRACT=403:pending RELOAD=403",
        "MUTANT=204:approved DENIED_UPDATES=0 MUTANT_UPDATES=1 CONTRACT_CHECK=SMT_VALID LEAN=VALID Z3=UNSAT BOOL_ROWS=8 INVERTED=REFUTED RSpec=PASS",
        "GEM_REMOVED=403:pending GEMSPEC=ABSENT"
      ]
      required_markers.each do |marker|
        evidence_line = stdout.lines.find { |line| line.include?(marker) }
        refute_nil evidence_line, "T12 omitted nested scenario evidence: #{marker}"
        puts "E2E_CHILD=T12 #{evidence_line.strip}"
      end
      if repaired_policy && !repaired_policy.empty?
        ["T40_REPAIRED_POLICY_LOADED=", "T40_REPAIRED_RACK=8:PASS", "T40_PHASE=language BOOL_ROWS=8"].each do |marker|
          evidence_line = stdout.lines.find { |line| line.include?(marker) }
          refute_nil evidence_line, "T12 omitted repaired-policy evidence: #{marker}"
          puts "E2E_CHILD=T12 #{evidence_line.strip}"
        end
      end
    end
  end
end
