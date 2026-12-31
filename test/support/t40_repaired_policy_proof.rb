# frozen_string_literal: true

require "json"
require "digest"
require "openssl"
require "prism"
require_relative "../../lib/rubyvow/verification/lean"

# A deliberately narrow, source-bound bridge from the repaired Ruby policy to
# an unbounded Lean theorem over integer identities and the admin Boolean. This
# proves the accepted method model, not arbitrary Ruby or Rails behavior.
module T40RepairedPolicyProof
  CONTRACT = "same_tenant && (admin || owner)".freeze
  BOOL_NAMES = %w[same_tenant admin owner].freeze

  # This intake exists only in the T40 test harness. Its ephemeral key and
  # scope cannot authorize a production contract or a release.
  def issue_test_only_contract_approval(source_path:, fixture_path:)
    source_digest = Digest::SHA256.file(source_path).hexdigest
    fixture_digest = Digest::SHA256.file(fixture_path).hexdigest
    key = OpenSSL::PKey.generate_key("ED25519")
    payload = {
      "schema" => 1,
      "status" => "APPROVED",
      "approval_id" => "t40-test-only-#{source_digest[0, 12]}",
      "scope" => "t40_test_only_contract_fixture",
      "production_approval" => false,
      "source_sha256" => source_digest,
      "fixture_sha256" => fixture_digest
    }
    signature = key.sign(nil, JSON.generate(payload.sort.to_h))
    approval = payload.merge("signature" => [signature].pack("m0"))
    public_key = OpenSSL::PKey.read(key.public_to_pem)
    verified = verify_test_only_contract_approval(approval, public_key,
      source_sha256: source_digest, fixture_sha256: fixture_digest)
    {
      "status" => verified ? "TEST_ONLY_APPROVED" : "REJECTED",
      "scope" => payload.fetch("scope"), "production_approval" => false,
      "source_sha256" => source_digest, "fixture_sha256" => fixture_digest,
      "negative_controls" => {
        "changed_source" => !verify_test_only_contract_approval(approval, public_key,
          source_sha256: "0" * 64, fixture_sha256: fixture_digest),
        "changed_fixture" => !verify_test_only_contract_approval(approval, public_key,
          source_sha256: source_digest, fixture_sha256: "0" * 64),
        "changed_signature" => !verify_test_only_contract_approval(approval.merge("signature" => ["x" * 64].pack("m0")), public_key,
          source_sha256: source_digest, fixture_sha256: fixture_digest),
        "production_scope" => !verify_test_only_contract_approval(approval.merge("scope" => "release_source"), public_key,
          source_sha256: source_digest, fixture_sha256: fixture_digest)
      }
    }
  end

  def verify_test_only_contract_approval(approval, public_key, source_sha256:, fixture_sha256:)
    return false unless approval.is_a?(Hash) && public_key.oid == "ED25519"
    return false unless approval["schema"] == 1 && approval["status"] == "APPROVED"
    return false unless approval["scope"] == "t40_test_only_contract_fixture" && approval["production_approval"] == false
    return false unless approval["source_sha256"] == source_sha256 && approval["fixture_sha256"] == fixture_sha256
    signature = approval.fetch("signature").unpack1("m0")
    signed = approval.reject { |name, _| name == "signature" }
    public_key.verify(nil, signature, JSON.generate(signed.sort.to_h))
  rescue KeyError, ArgumentError, OpenSSL::PKey::PKeyError
    false
  end

  def prove_repaired_policy_source(source_path:, fixture_path:)
    source = File.binread(source_path).force_encoding(Encoding::UTF_8)
    digest = Digest::SHA256.hexdigest(source.b)
    fixture = JSON.parse(File.read(fixture_path, encoding: "UTF-8"))
    rows = fixture.fetch("truth_table")
    raise ArgumentError, "fixture is not the fixed eight-row Boolean domain" unless valid_rows?(rows)

    parsed = Prism.parse(source)
    raise ArgumentError, "Ruby source has parser errors" unless parsed.success?
    method = policy_method(parsed.value)
    raise ArgumentError, "source does not match the supported policy shape" unless method

    assignments = method.body.body[0, 3]
    expected = {
      "same_tenant" => "actor.tenant_id==document.tenant_id",
      "admin" => "actor.admin",
      "owner" => "actor.id==document.owner_id"
    }
    actual = assignments.to_h do |node|
      raise ArgumentError, "unsupported assignment in policy method" unless node.is_a?(Prism::LocalVariableWriteNode)
      [node.name.to_s, normalized_source(source, node.value.location)]
    end
    raise ArgumentError, "policy field bindings differ from the accepted bridge" unless actual == expected

    expression_node = method.body.body.fetch(3)
    abstract_expression = compile_bool(expression_node)
    expression = compile_policy_expression(expression_node)
    lean = <<~LEAN
      -- Repaired Ruby source SHA256: #{digest}
      -- Integer identity fields are unbounded; only the admin field is Bool.
      def frozenPolicy (actor_tenant document_tenant : Int) (admin : Bool)
          (actor_id document_owner : Int) : Bool :=
        (actor_tenant == document_tenant) && (admin || (actor_id == document_owner))
      def repairedPolicy (actor_tenant document_tenant : Int) (admin : Bool)
          (actor_id document_owner : Int) : Bool := #{expression}
      theorem repairedPolicy_postcondition :
          forall (actor_tenant document_tenant : Int) (admin : Bool)
            (actor_id document_owner : Int),
            repairedPolicy actor_tenant document_tenant admin actor_id document_owner =
              frozenPolicy actor_tenant document_tenant admin actor_id document_owner := by
        intro actor_tenant document_tenant admin actor_id document_owner
        cases htenant : (actor_tenant == document_tenant) <;>
          cases hadmin : admin <;>
          cases howner : (actor_id == document_owner) <;>
          simp [repairedPolicy, frozenPolicy, htenant, hadmin, howner]
    LEAN
    checked = RubyVow::Verification::Lean.new.check(lean)
    proof_valid = checked.fetch(:valid)
    mutation_lean = <<~LEAN
      def frozenPolicy (actor_tenant document_tenant : Int) (admin : Bool)
          (actor_id document_owner : Int) : Bool :=
        (actor_tenant == document_tenant) && (admin || (actor_id == document_owner))
      def adminFirstMutation (actor_tenant document_tenant : Int) (admin : Bool)
          (actor_id document_owner : Int) : Bool :=
        admin || ((actor_tenant == document_tenant) && (actor_id == document_owner))
      theorem adminFirst_mutation_violates_postcondition :
          adminFirstMutation 0 1 true 2 3 != frozenPolicy 0 1 true 2 3 := by
        decide
    LEAN
    mutation_checked = RubyVow::Verification::Lean.new.check(mutation_lean)
    is_admin_first_source = abstract_expression.gsub(/[()\s]/, "") == "admin||same_tenant&&owner"
    {
      "status" => proof_valid ? "PROVED" : "NOT_PROVED",
      "source_sha256" => digest,
      "source_binding" => "Prism AST, exact receiver-field assignments, and compiled final Bool expression",
      "postcondition" => "forall actor_tenant document_tenant actor_id document_owner : Int, admin : Bool, repairedPolicy = (actor_tenant == document_tenant) && (admin || (actor_id == document_owner))",
      "domain_rows" => rows.length,
      "proof_domain" => "unbounded Int tenant/owner ids and Bool admin; source AST compiled after exact field-binding checks",
      "lean_checked" => proof_valid,
      "universal_theorem_checked" => proof_valid,
      "lean_output" => checked.fetch(:output).to_s.lines.last(12).join.strip,
      "admin_first_mutation" => { "lean_refutation_checked" => mutation_checked.fetch(:valid),
        "is_repaired_source" => is_admin_first_source,
        "witness" => { "same_tenant" => false, "admin" => true, "owner" => false } },
      "scope" => "universal arithmetic identity and Boolean policy semantics for the accepted method model; no Rails authorization lifecycle or external approval",
      "external_approval" => "NOT_PROVIDED"
    }
  rescue JSON::ParserError, KeyError, ArgumentError => e
    { "status" => "NOT_PROVED", "reason" => e.message, "source_sha256" => digest,
      "external_approval" => "NOT_PROVIDED" }
  end

  private

  def valid_rows?(rows)
    rows.length == 8 && rows.map { |row| BOOL_NAMES.map { |name| row.fetch(name) } }.uniq.length == 8 &&
      rows.all? { |row| row.fetch("allowed") == (row.fetch("same_tenant") && (row.fetch("admin") || row.fetch("owner"))) }
  rescue KeyError
    false
  end

  def policy_method(program)
    classes = program.statements.body.select { |node| node.is_a?(Prism::ClassNode) }
    return unless classes.length == 1 && classes.first.name == :DocumentPolicy
    methods = classes.first.body.body.select do |node|
      node.is_a?(Prism::DefNode) && node.name == :allowed? && node.receiver.is_a?(Prism::SelfNode)
    end
    return unless methods.length == 1
    method = methods.first
    return unless method.parameters&.requireds&.map { |p| p.name.to_s } == %w[actor document]
    return unless method.body.is_a?(Prism::StatementsNode) && method.body.body.length == 4
    method
  end

  def normalized_source(source, location)
    source.byteslice(location.start_offset...location.end_offset).gsub(/\s+/, "")
  end

  def compile_bool(node)
    return compile_bool(node.body.body.fetch(0)) if node.is_a?(Prism::ParenthesesNode)
    return compile_bool(node.body.fetch(0)) if node.is_a?(Prism::StatementsNode)
    return node.name.to_s if node.is_a?(Prism::LocalVariableReadNode) && BOOL_NAMES.include?(node.name.to_s)
    return "(#{compile_bool(node.left)} && #{compile_bool(node.right)})" if node.is_a?(Prism::AndNode)
    return "(#{compile_bool(node.left)} || #{compile_bool(node.right)})" if node.is_a?(Prism::OrNode)
    raise ArgumentError, "unsupported policy expression node #{node.class}"
  end

  def compile_policy_expression(node)
    compile_bool(node)
      .gsub(/\bsame_tenant\b/, "(actor_tenant == document_tenant)")
      .gsub(/\bowner\b/, "(actor_id == document_owner)")
  end
end
