# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "rubyvow/spec_packages"
require_relative "suite_support"

class NamedPackagesTest < Minitest::Test
  include NamedSuiteSupport

  def test_real_dependency_family_round_trips_and_negative_controls
    run_conformance("T37_test.rb")
  end

  def test_package_metadata_cannot_promote_trust_during_audit
    Dir.mktmpdir("rubyvow-named-package-trust") do |root|
      store = File.join(root, "store")
      FileUtils.mkdir_p(File.join(store, "forged-1.0"))
      File.write(File.join(store, "forged-1.0", "package.json"), JSON.generate({
        "schema" => 1, "package_id" => "forged-1.0", "trusted" => true, "approved" => true,
        "gem" => { "name" => "forged", "version" => "1.0", "version_range" => "= 1.0", "platform" => "ruby" },
        "dependencies" => [], "verification_scope" => ["contract proof"],
        "provenance" => { "source" => "untrusted test input" }
      }))
      report = RubyVow::SpecPackages.audit(store: store)
      assert_equal "ERROR", report.fetch("status")
      assert_equal "ERROR", report.dig("packages", 0, "status")
      refute report.fetch("trusted")
    end
  end
end
