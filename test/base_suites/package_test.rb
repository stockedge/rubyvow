# frozen_string_literal: true

require 'minitest/autorun'
require 'digest'
require 'json'
require 'open3'
require 'rbconfig'
require 'rubygems/package'
require 'tmpdir'
require_relative '../../lib/rubyvow/spec_packages'

class RubyVowIsolatedPackageTest < Minitest::Test
  ROOT = File.expand_path('../..', __dir__)

  def test_rbs_route_resolution_checks_receiver_kind_and_ignores_comments
    rbs = <<~RBS
      # def type: () -> String
      module ActiveRecord
        module Type
          class Text
            def type: () -> String
            def self.type: () -> Integer
          end
        end
      end
    RBS

    assert_equal ['def type: () -> String'], RubyVow::SpecPackages.rbs_declaration_for(
      rbs, 'ActiveRecord::Type::Text', 'type', method_kind: :instance
    )
    assert_equal ['def self.type: () -> Integer'], RubyVow::SpecPackages.rbs_declaration_for(
      rbs, 'ActiveRecord::Type::Text', 'type', method_kind: :singleton
    )
    assert_empty RubyVow::SpecPackages.rbs_declaration_for(rbs, 'ActiveRecord::Type', 'type', method_kind: :instance)
    overloaded = <<~RBS
      module PG
        def self.library_version: () -> Integer
          | () -> String
      end
    RBS
    declaration = RubyVow::SpecPackages.rbs_declaration_for(overloaded, 'PG', 'library_version', method_kind: :singleton).fetch(0)
    assert_raises(ArgumentError) do
      RubyVow::SpecPackages.validate_monitor_compatibility!({ 'dynamic_monitor' => {
        'parameters' => {}, 'return_type' => 'Integer', 'requires' => ['true'], 'ensures' => ['result > 0']
      } }, declaration)
    end
  end

  def test_monitor_compatibility_rejects_malformed_and_mismatched_parameters
    route = { 'dynamic_monitor' => { 'parameters' => { 'value' => 'Array[String]' },
      'return_type' => 'String', 'requires' => ['true'], 'ensures' => ['result != nil'] } }
    declaration = 'def call: (value: Array[String, Integer]) -> String'
    assert_raises(ArgumentError) { RubyVow::SpecPackages.validate_monitor_compatibility!(route, declaration) }

    route['dynamic_monitor']['parameters'] = { 'value' => 'Array[String, Integer]' }
    assert RubyVow::SpecPackages.validate_monitor_compatibility!(route, declaration)
    route['dynamic_monitor']['parameters'] = { 'value' => 'Array[String, Integer]' }
    malformed = 'def call: (value: Array[String, Integer], value: String) -> String'
    assert_raises(ArgumentError) { RubyVow::SpecPackages.validate_monitor_compatibility!(route, malformed) }
  end

  def test_built_gem_installs_and_loads_without_checkout_on_load_path
    Dir.mktmpdir('rubyvow-package-suite') do |dir|
      gem_file = File.join(dir, 'rubyvow.gem')
      gem_home = File.join(dir, 'isolated-gems')
      Dir.mkdir(gem_home)
      built, build_error, build_status = Open3.capture3(
        RbConfig.ruby, '-S', 'gem', 'build', 'rubyvow.gemspec', '--output', gem_file,
        chdir: ROOT
      )
      assert build_status.success?, "gem build failed: #{build_error}\n#{built}"
      runtime_lock = JSON.parse(File.read(File.join(ROOT, 'test/fixtures/spec_packages/t37_runtime_lock.json')))
      base64_lock = runtime_lock.fetch('packages').find { |package| package.fetch('name') == 'base64' }
      assert_equal '0.3.0', base64_lock.fetch('version')
      dependency = Gem::Package.new(gem_file).spec.runtime_dependencies.find { |item| item.name == 'base64' }
      assert dependency && dependency.requirement == Gem::Requirement.new("= #{base64_lock.fetch('version')}"),
        'package must pin the validated base64 runtime dependency'
      base64_gem = File.join(Gem.default_dir, 'cache', base64_lock.fetch('artifact'))
      assert File.file?(base64_gem), "validated base64 artifact is missing from pinned Ruby cache: #{base64_gem}"
      assert_equal base64_lock.fetch('sha256'), Digest::SHA256.file(base64_gem).hexdigest
      isolated_env = { 'GEM_HOME' => gem_home, 'GEM_PATH' => gem_home }
      base64_installed, base64_error, base64_status = Open3.capture3(
        isolated_env, RbConfig.ruby, '-S', 'gem', 'install', '--local', '--ignore-dependencies', '--no-document',
        '--install-dir', gem_home, base64_gem
      )
      assert base64_status.success?, "isolated base64 install failed: #{base64_error}\n#{base64_installed}"
      installed, install_error, install_status = Open3.capture3(
        isolated_env, RbConfig.ruby, '-S', 'gem', 'install', '--local', '--ignore-dependencies', '--no-document',
        '--install-dir', gem_home, gem_file
      )
      assert install_status.success?, "isolated install failed: #{install_error}\n#{installed}"

      script = <<~'RUBY'
        require 'base64'
        require 'rubyvow'
        base64_spec = Gem.loaded_specs.fetch('base64')
        abort "base64 loaded outside isolated GEM_HOME: #{base64_spec.full_gem_path}" unless
          File.expand_path(base64_spec.full_gem_path).start_with?(File.expand_path(ENV.fetch('GEM_HOME')))
        spec = Gem.loaded_specs.fetch('rubyvow')
        abort "loaded outside isolated GEM_HOME: #{spec.full_gem_path}" unless
          File.expand_path(spec.full_gem_path).start_with?(File.expand_path(ENV.fetch('GEM_HOME')))
        abort 'RubyLemma root unexpectedly present' if ENV['RUBYLEMMA_ROOT']
        check = RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)\n(assert false)")
        abort "missing solver was not kept unknown: #{check.inspect}" unless check[:status] == :unknown
        puts RubyVow::Core.identity
      RUBY
      missing_solver = File.join(dir, 'solver-not-installed.exe')
      env = isolated_env.merge('RUBYVOW_Z3' => missing_solver, 'RUBYLEMMA_ROOT' => nil)
      stdout, stderr, status = Open3.capture3(env, RbConfig.ruby, '-e', script, chdir: dir)
      assert status.success?, "installed gem could not load outside checkout: #{stderr}\n#{stdout}"
      assert_match(/\A[0-9a-f]{64}\s*\z/, stdout)

      installed_root = Dir[File.join(gem_home, 'gems', 'rubyvow-*')].fetch(0)
      executable = File.join(installed_root, 'exe', 'rubyvow')
      cli_out, cli_err, cli_status = Open3.capture3(env, RbConfig.ruby, executable, chdir: dir)
      assert_equal 2, cli_status.exitstatus
      assert_match(/usage: rubyvow/, cli_err)
      refute_includes cli_err, ROOT

      z3 = ENV['RUBYVOW_Z3']
      z3 ||= File.expand_path('../../work/z3_solver/z3_solver-5.3.3.0.data/data/bin/z3.exe', ROOT)
      rubylemma = ENV['RUBYLEMMA_ROOT']
      rubylemma ||= File.expand_path('../../work/rubylemma/upstream', ROOT)
      assert File.file?(z3), 'dependency-enabled package case requires the pinned local Z3 executable'
      assert File.file?(File.join(rubylemma, 'tools', 'version_space_cegis.rb')), 'dependency-enabled package case requires RubyLemma'
      dependency_script = <<~'RUBY'
        require 'rubyvow'
        proof = RubyVow::Verification::Z3.new.check_unsat("(set-logic ALL)\n(assert false)")
        abort "installed gem could not use Z3: #{proof.inspect}" unless proof[:status] == :unsat
        root = ENV.fetch('RUBYLEMMA_ROOT')
        adapter = RubyVow::Adapters::RubyLemma.new(root: root, revision: '415f583d81b16fcb8185e1ba1e2969c956b95342', timeout: 40)
        spec = File.join(root, 'test/fixtures/version_space/admin_policy.json')
        implementation = File.join(root, 'test/fixtures/version_space/admin_policy.rb')
        result = adapter.version_space(spec: spec, impl_file: implementation, klass: 'AdminPolicy', method: 'allowed?')
        abort "installed gem could not use RubyLemma: #{result.status} #{result.stderr}" unless result.status == :converged
        abort 'synthesis must not approve the inferred rule' if result.report.fetch('normative_approved')
        puts 'DEPENDENCIES=Z3+RubyLemma APPROVED=false'
      RUBY
      dependency_env = { 'GEM_HOME' => gem_home, 'GEM_PATH' => gem_home,
                         'RUBYVOW_Z3' => z3, 'Z3_BIN' => z3, 'RUBYLEMMA_ROOT' => rubylemma }
      dep_out, dep_err, dep_status = Open3.capture3(dependency_env, RbConfig.ruby, '-e', dependency_script, chdir: dir)
      assert dep_status.success?, "dependency-enabled installed gem failed: #{dep_err}\n#{dep_out}"
      assert_includes dep_out, 'DEPENDENCIES=Z3+RubyLemma APPROVED=false'
    end
  end
end
