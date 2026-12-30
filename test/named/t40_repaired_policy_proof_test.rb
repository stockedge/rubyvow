# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../support/t40_repaired_policy_proof"

class T40RepairedPolicyProofTest < Minitest::Test
  include T40RepairedPolicyProof
  ROOT = File.expand_path("../..", __dir__)
  SOURCE = <<~RUBY
    class DocumentPolicy
      def self.allowed?(actor, document)
        same_tenant = actor.tenant_id == document.tenant_id
        admin = actor.admin
        owner = actor.id == document.owner_id
        same_tenant && (admin || owner)
      end
    end
  RUBY

  def test_lean_proof_is_bound_to_accepted_repaired_source_and_detects_mutation
    Dir.mktmpdir("t40-source-proof") do |dir|
      source_path = File.join(dir, "document_policy.rb")
      fixture_path = File.join(ROOT, "test", "fixtures", "document_policy_conformance.json")
      File.write(source_path, SOURCE)

      proof = prove_repaired_policy_source(source_path: source_path, fixture_path: fixture_path)
      assert_equal "PROVED", proof.fetch("status"), proof.inspect
      assert_equal Digest::SHA256.hexdigest(File.binread(source_path)), proof.fetch("source_sha256")
      assert_equal 8, proof.fetch("domain_rows")
      assert proof.fetch("lean_checked")
      assert proof.dig("admin_first_mutation", "lean_refutation_checked")
      refute proof.dig("admin_first_mutation", "is_repaired_source")
      assert_equal "NOT_PROVIDED", proof.fetch("external_approval")

      mutant = SOURCE.sub("same_tenant && (admin || owner)", "admin || (same_tenant && owner)")
      File.write(source_path, mutant)
      negative = prove_repaired_policy_source(source_path: source_path, fixture_path: fixture_path)
      assert_equal "NOT_PROVED", negative.fetch("status")
      refute negative.fetch("lean_checked")
      assert_equal Digest::SHA256.hexdigest(File.binread(source_path)), negative.fetch("source_sha256")
      assert negative.dig("admin_first_mutation", "is_repaired_source")
    end
  end

  def test_rejects_source_outside_the_structural_bridge
    Dir.mktmpdir("t40-source-proof") do |dir|
      source_path = File.join(dir, "document_policy.rb")
      fixture_path = File.join(ROOT, "test", "fixtures", "document_policy_conformance.json")
      File.write(source_path, SOURCE.sub("owner = actor.id == document.owner_id", "owner = true"))
      proof = prove_repaired_policy_source(source_path: source_path, fixture_path: fixture_path)
      assert_equal "NOT_PROVED", proof.fetch("status")
      assert_match(/field bindings/, proof.fetch("reason"))
      assert_equal "NOT_PROVIDED", proof.fetch("external_approval")
    end
  end
end
