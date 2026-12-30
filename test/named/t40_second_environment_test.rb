# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "open3"
require "rbconfig"
require_relative "../support/installed_rubyvow"

class T40SecondEnvironmentTest < Minitest::Test
  include InstalledRubyVow
  ROOT = File.expand_path("../..", __dir__)

  def test_same_gem_package_replays_installed_only_scenario_in_fresh_gem_home
    with_installed_rubyvow do |_invoke, _gem_root, receipt|
      Dir.mktmpdir("rubyvow-second-environment-app") do |app_root|
        source = File.join(app_root, "ordinary.rb")
        File.write(source, "class Ordinary; def self.call; :ok; end; end\n")
        repaired_source = File.join(app_root, "document_policy_repaired.rb")
        File.write(repaired_source, <<~RUBY)
          class DocumentPolicy
            def self.allowed?(actor, document)
              same_tenant = actor.tenant_id == document.tenant_id
              admin = actor.admin
              owner = actor.id == document.owner_id
              same_tenant && (admin || owner)
            end
          end
        RUBY
        policy_fixture = File.join(ROOT, "test", "fixtures", "document_policy_conformance.json")
        baseline, baseline_error, baseline_status = Open3.capture3(
          RbConfig.ruby, "-e", "load ARGV.fetch(0); puts Ordinary.call", source,
          chdir: app_root
        )
        assert baseline_status.success?, baseline_error

        result = verify_installed_gem_in_second_environment(initial_install_receipt: receipt,
          ordinary_source_path: source, baseline_output: baseline,
          repaired_source_path: repaired_source, policy_fixture_path: policy_fixture)

        assert_equal "TESTED", result.fetch("status"), result.inspect
        assert result.fetch("verified")
        assert result.fetch("package_digest_matches_first_environment")
        assert result.fetch("ordinary_output_matches_first_environment")
        assert result.fetch("second_install_is_distinct")
        assert_equal %w[admin_precedence_mutation_is_detected all_rubyvow_features_are_from_second_install
          checkout_absent_from_gem_paths checkout_absent_from_load_path core_is_from_second_install
          eight_case_policy_matches_fixture isolated_gem_home_matches loaded_gem_is_second_install].sort,
          result.fetch("checks").select { |_key, value| value }.keys.sort
        assert_match(/\A[0-9a-f]{64}\z/, result.fetch("package_sha256"))
        assert_match(/\A[0-9a-f]{64}\z/, result.fetch("source_sha256"))
        assert_equal "TESTED", result.dig("repair_replay", "status")
        assert_equal 8, result.dig("repair_replay", "rows")
        assert_equal 0, result.dig("repair_replay", "mismatches")
        assert_operator result.dig("repair_replay", "mutation_mismatches"), :>, 0
      end
    end
  end
end
