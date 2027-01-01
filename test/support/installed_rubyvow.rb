# frozen_string_literal: true

require "tmpdir"
require "fileutils"
require "open3"
require "rbconfig"
require "digest"
require "json"
require "rubygems/package"
require "rubygems/installer"
require_relative "../../tools/t40_protected_job"

module InstalledRubyVow
  def with_installed_rubyvow
    root = File.expand_path("../..", __dir__)
    directory = Dir.mktmpdir("rubyvow-installed-gem-")
    original_directory = Dir.pwd
    primary_error = nil
    begin
      package = File.join(directory, "rubyvow.gem")
      candidate_package = ENV["RUBYVOW_T40_CANDIDATE_GEM"]
      if candidate_package && !candidate_package.empty?
        candidate_root = ENV.fetch("RUBYVOW_T40_CANDIDATE_ROOT")
        package_receipt = RubyVowT40ProtectedJob.verify_candidate_gem!(candidate_root: candidate_root,
          gem_path: candidate_package, expected_sha256: ENV.fetch("RUBYVOW_T40_CANDIDATE_GEM_SHA256"))
        package = File.realpath(candidate_package)
        spec = Gem::Package.new(package).spec
        build_output = "verified candidate package sha256=#{package_receipt.fetch('package_sha256')}"
      else
        spec = Gem::Specification.load(File.join(root, "rubyvow.gemspec"))
        raise "could not load rubyvow.gemspec" unless spec
        build_output = Gem::Package.build(spec, true, false, package)
      end
      install_root = File.join(directory, "install")
      installer = Gem::Installer.at(package, install_dir: install_root, ignore_dependencies: true,
        wrappers: false, env_shebang: true)
      installer_result = installer.install
      gem_root = File.join(install_root, "gems", "rubyvow-#{spec.version}")
      receipt = { "origin" => candidate_package ? "trusted T40 harness verified candidate package" : "local rubyvow.gemspec and source tree", "package_path" => package,
        "package_digest" => Digest::SHA256.file(package).hexdigest, "package_bytes" => File.size(package),
        "package_version" => spec.version.to_s, "build_output" => build_output.to_s,
        "installer_result" => installer_result.to_s, "install_root" => File.realpath(install_root),
        "installed_gem_root" => File.realpath(gem_root),
        "candidate_package_manifest_sha256" => package_receipt && package_receipt.fetch("package_files_sha256") }
      executable = File.join(gem_root, "exe", "rubyvow")
      invoke = lambda do |*arguments, stdin: ""|
        Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), executable, *arguments, stdin_data: stdin)
      end
      yield invoke, gem_root, receipt
    rescue Exception => error
      primary_error = error
      raise
    ensure
      begin
        cleanup_installed_gem_sandbox(directory, original_directory: original_directory,
          primary_error: primary_error)
      rescue StandardError => cleanup_error
        raise cleanup_error unless primary_error
        warn "RubyVow temporary gem cleanup failed after #{primary_error.class}: #{cleanup_error.class}: #{cleanup_error.message}"
      end
    end
  end

  def cleanup_installed_gem_sandbox(directory, original_directory:, primary_error: nil,
      remove_entry: nil, retry_wait: ->(attempt) { sleep(0.1 * attempt) })
    # Return to the caller's stable directory before removing the disposable
    # install. Windows can report EACCES or EBUSY briefly for recently used
    # gem trees, so removal below makes bounded retries.
    Dir.chdir(original_directory) if File.directory?(original_directory) && Dir.pwd != original_directory
    remove_installed_gem_sandbox(directory, remove_entry: remove_entry, retry_wait: retry_wait)
  rescue StandardError => cleanup_error
    raise unless primary_error
    warn "RubyVow temporary gem cleanup failed after #{primary_error.class}: #{primary_error.message}; #{cleanup_error.class}: #{cleanup_error.message}"
    false
  end

  def remove_installed_gem_sandbox(directory, remove_entry: nil,
      retry_wait: ->(attempt) { sleep(0.1 * attempt) })
    return unless directory && File.directory?(directory)

    remove_entry ||= ->(path) { FileUtils.remove_entry(path) }
    attempts = 0
    begin
      remove_entry.call(directory)
    rescue Errno::EACCES, Errno::EBUSY, Errno::ENOTEMPTY
      attempts += 1
      raise if attempts >= 5
      retry_wait.call(attempts)
      retry
    end
    raise IOError, "temporary gem sandbox remained after cleanup: #{directory}" if File.exist?(directory)
    true
  end

  def verify_installed_gem_in_second_environment(initial_install_receipt:, ordinary_source_path:, baseline_output:,
                                                  repaired_source_path:, policy_fixture_path:)
    package_path = File.expand_path(initial_install_receipt.fetch("package_path"))
    expected_package_digest = initial_install_receipt.fetch("package_digest")
    return second_environment_failure("INITIAL_PACKAGE_MISSING") unless File.file?(package_path)
    actual_package_digest = Digest::SHA256.file(package_path).hexdigest
    return second_environment_failure("INITIAL_PACKAGE_DIGEST_MISMATCH") unless actual_package_digest == expected_package_digest

    Dir.mktmpdir("rubyvow-second-gem-only-") do |directory|
      second_package = File.join(directory, "rubyvow.gem")
      FileUtils.cp(package_path, second_package)
      copied_package_digest = Digest::SHA256.file(second_package).hexdigest
      gem_home = File.join(directory, "gem-home")
      Dir.mkdir(gem_home)
      installer = Gem::Installer.at(second_package, install_dir: gem_home, ignore_dependencies: true,
        wrappers: false, env_shebang: true)
      installer.install
      second_gem_root = File.realpath(File.join(gem_home, "gems", "rubyvow-#{initial_install_receipt.fetch('package_version')}"))
      copied_source = File.join(directory, "ordinary.rb")
      FileUtils.cp(ordinary_source_path, copied_source)
      source_digest = Digest::SHA256.file(copied_source).hexdigest
      copied_repaired_source = File.join(directory, "document_policy_repaired.rb")
      copied_policy_fixture = File.join(directory, "document_policy_fixture.json")
      FileUtils.cp(repaired_source_path, copied_repaired_source)
      FileUtils.cp(policy_fixture_path, copied_policy_fixture)
      repaired_source_digest = Digest::SHA256.file(copied_repaired_source).hexdigest
      fixture_digest = Digest::SHA256.file(copied_policy_fixture).hexdigest

      child = <<~'RUBY'
        require "json"
        require "digest"
        require "rubyvow"
        expected_gem_root = File.realpath(ARGV.fetch(1))
        source_path = File.realpath(ARGV.fetch(0))
        repaired_source_path = File.realpath(ARGV.fetch(4))
        policy_fixture_path = File.realpath(ARGV.fetch(5))
        spec = Gem.loaded_specs.fetch("rubyvow")
        installed_root = File.realpath(spec.full_gem_path)
        core_path = File.realpath(RubyVow::Core.method(:check).source_location.fetch(0))
        loaded_features = $LOADED_FEATURES.select { |path| path.include?("/rubyvow/") || path.include?("\\rubyvow\\") }
          .map { |path| File.realpath(path) }
        gem_home = File.realpath(ENV.fetch("GEM_HOME"))
        expected_gem_home = File.realpath(ARGV.fetch(2))
        checkout_root = File.realpath(ARGV.fetch(3))
        load source_path
        ordinary_output = "#{Ordinary.call}\n"
        load repaired_source_path
        rows = JSON.parse(File.read(policy_fixture_path)).fetch("truth_table")
        Actor = Struct.new(:tenant_id, :admin, :id)
        Document = Struct.new(:tenant_id, :owner_id)
        mismatches = rows.reject do |row|
          actor = Actor.new(row.fetch("same_tenant") ? 10 : 20, row.fetch("admin"), 7)
          document = Document.new(10, row.fetch("owner") ? actor.id : actor.id + 10_000)
          DocumentPolicy.allowed?(actor, document) == row.fetch("allowed")
        end
        mutation_mismatches = rows.count do |row|
          mutant = row.fetch("admin") || (row.fetch("same_tenant") && row.fetch("owner"))
          mutant != row.fetch("allowed")
        end
        repair_replay = { "rows" => rows.length, "mismatches" => mismatches.length,
          "mutation_mismatches" => mutation_mismatches,
          "repaired_source_sha256" => Digest::SHA256.file(repaired_source_path).hexdigest,
          "policy_fixture_sha256" => Digest::SHA256.file(policy_fixture_path).hexdigest }
        checks = {
          "loaded_gem_is_second_install" => installed_root == expected_gem_root,
          "core_is_from_second_install" => core_path.start_with?(expected_gem_root + File::SEPARATOR),
          "all_rubyvow_features_are_from_second_install" => !loaded_features.empty? &&
            loaded_features.all? { |path| path.start_with?(expected_gem_root + File::SEPARATOR) },
          "isolated_gem_home_matches" => gem_home == expected_gem_home,
          "checkout_absent_from_load_path" => $LOAD_PATH.none? { |path|
            expanded = File.expand_path(path)
            expanded == checkout_root || expanded.start_with?(checkout_root + File::SEPARATOR)
          },
          "checkout_absent_from_gem_paths" => Gem.path.none? { |path|
            expanded = File.expand_path(path)
            expanded == checkout_root || expanded.start_with?(checkout_root + File::SEPARATOR)
          },
          "eight_case_policy_matches_fixture" => rows.length == 8 && mismatches.empty?,
          "admin_precedence_mutation_is_detected" => mutation_mismatches.positive?
        }
        puts JSON.generate({ "checks" => checks, "ordinary_output" => ordinary_output,
          "loaded_feature_count" => loaded_features.length,
          "core_relative_path" => core_path.delete_prefix(expected_gem_root + File::SEPARATOR).tr("\\", "/"),
          "source_sha256" => Digest::SHA256.file(source_path).hexdigest, "repair_replay" => repair_replay })
        exit(checks.values.all? ? 0 : 1)
      RUBY
      # Keep the second RubyVow install isolated while allowing only the
      # Prism version validated by this checkout's bootstrap lock.
      require "prism"
      prism_spec = Gem.loaded_specs.fetch("prism")
      bootstrap_path = File.expand_path("../../bootstrap.lock.json", __dir__)
      validated_prism_versions = JSON.parse(File.read(bootstrap_path)).dig("runtime", "prism", "validated_versions")
      raise "loaded Prism version is not validated by bootstrap.lock.json" unless
        validated_prism_versions.is_a?(Array) && validated_prism_versions.include?(prism_spec.version.to_s) &&
        File.realpath(prism_spec.base_dir) == File.realpath(Gem.default_dir)
      runtime_gem_paths = [gem_home, prism_spec.base_dir].uniq.join(File::PATH_SEPARATOR)
      env = { "GEM_HOME" => gem_home, "GEM_PATH" => runtime_gem_paths, "RUBYOPT" => nil,
        "RUBYLIB" => nil, "RUBYVOW_Z3" => nil, "RUBYLEMMA_ROOT" => nil }
      checkout_root = File.expand_path("../..", __dir__)
      stdout, stderr, process = Open3.capture3(env, RbConfig.ruby, "-e", child,
        copied_source, second_gem_root, gem_home, checkout_root, copied_repaired_source,
        copied_policy_fixture, chdir: directory)
      payload = JSON.parse(stdout)
      checks = payload.fetch("checks")
      repair_replay = payload.fetch("repair_replay")
      repair_verified = checks.fetch("eight_case_policy_matches_fixture") &&
        checks.fetch("admin_precedence_mutation_is_detected") && repair_replay.fetch("rows") == 8 &&
        repair_replay.fetch("mismatches").zero? && repair_replay.fetch("mutation_mismatches").positive? &&
        repair_replay.fetch("repaired_source_sha256") == repaired_source_digest &&
        repair_replay.fetch("policy_fixture_sha256") == fixture_digest
      all_valid = process.success? && checks.values.all? && payload.fetch("source_sha256") == source_digest &&
        payload.fetch("ordinary_output") == baseline_output && copied_package_digest == expected_package_digest && repair_verified
      {
        "status" => all_valid ? "TESTED" : "REFUTED",
        "verified" => all_valid,
        "package_sha256" => copied_package_digest,
        "package_digest_matches_first_environment" => copied_package_digest == expected_package_digest,
        "source_sha256" => source_digest,
        "ordinary_output_matches_first_environment" => payload.fetch("ordinary_output") == baseline_output,
        "checks" => checks,
        "loaded_feature_count" => payload.fetch("loaded_feature_count"),
        "core_relative_path" => payload.fetch("core_relative_path"),
        "repair_replay" => repair_replay.merge("status" => repair_verified ? "TESTED" : "REFUTED",
          "verified" => repair_verified),
        "second_install_is_distinct" => File.realpath(initial_install_receipt.fetch("installed_gem_root")) != second_gem_root,
        "child_exit_code" => process.exitstatus,
        "child_stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "child_stderr_sha256" => Digest::SHA256.hexdigest(stderr)
      }
    end
  rescue JSON::ParserError, KeyError, Errno::ENOENT, Gem::Exception => error
    second_environment_failure("SECOND_ENVIRONMENT_#{error.class.name.gsub(/[^A-Za-z0-9]/, '_').upcase}")
  end

  def second_environment_failure(reason)
    { "status" => "REFUTED", "verified" => false, "reason_code" => reason }
  end
end
