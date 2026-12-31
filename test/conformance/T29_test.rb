# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require_relative "../../lib/rubyvow/analysis/ownership"
require_relative "../../lib/rubyvow/analysis/source_ownership"
require_relative "../../lib/rubyvow/frontend/source"
require_relative "../../lib/rubyvow/core"

class T29OwnershipLoanIRTest < Minitest::Test
  A = RubyVow::Analysis::Ownership

  def test_shared_read_and_reborrow_after_exceptional_scope_exit
    shared = A.analyze("events" => [
      { "op" => "construct", "name" => "document", "value" => { "profile" => { "score" => 3 } } },
      { "op" => "borrow_scope", "from" => "document", "mode" => "shared", "loan" => "read-1", "as" => "view",
        "events" => [{ "op" => "read", "name" => "view" }] },
      { "op" => "borrow_scope", "from" => "document", "mode" => "shared", "loan" => "read-2", "as" => "view2",
        "events" => [{ "op" => "read", "name" => "view2" }] },
      { "op" => "drop", "name" => "document" }
    ])
    assert_equal "TESTED", shared.fetch("status")

    exceptional = A.analyze("events" => [
      { "op" => "construct", "name" => "document", "value" => { "profile" => { "score" => 3 } } },
      { "op" => "borrow_scope", "from" => "document", "mode" => "shared", "loan" => "read", "as" => "view",
        "events" => [{ "op" => "read", "name" => "view" }, { "op" => "raise" }] },
      { "op" => "borrow_scope", "from" => "document", "mode" => "shared", "loan" => "read-again", "as" => "again",
        "events" => [{ "op" => "read", "name" => "again" }] },
      { "op" => "drop", "name" => "document" }
    ])
    assert_equal "TESTED", exceptional.fetch("status")
    assert exceptional.fetch("obligations").any? { |item| item["id"] == "exception:read" }
  end

  def test_move_invalidates_source_and_deep_copy_owns_disjoint_nested_graph
    moved = A.analyze("events" => [
      { "op" => "construct", "name" => "source", "value" => { "profile" => { "score" => 3 } } },
      { "op" => "move", "from" => "source", "to" => "destination" },
      { "op" => "read", "name" => "source" },
      { "op" => "drop", "name" => "destination" }
    ])
    assert_equal "REFUTED", moved.fetch("status")
    assert_includes moved.fetch("errors").map { |item| item.fetch("code") }, "USE_AFTER_MOVE_OR_SCOPE"

    copied = A.analyze("events" => [
      { "op" => "construct", "name" => "original", "value" => { "profile" => { "score" => 3 } } },
      { "op" => "deep_copy", "from" => "original", "to" => "copy" },
      { "op" => "write", "name" => "copy" },
      { "op" => "drop", "name" => "original" },
      { "op" => "drop", "name" => "copy" }
    ])
    assert_equal "TESTED", copied.fetch("status")
    assert_includes copied.fetch("obligations").map { |item| item.fetch("id") }, "deep_copy:copy"
  end

  def test_nested_alias_and_double_borrow_conflicts_are_refuted
    nested = A.analyze("events" => [
      { "op" => "construct", "name" => "root", "value" => { "child" => { "value" => 1 } } },
      { "op" => "borrow", "from" => "root", "mode" => "mutable", "loan" => "mut-root", "as" => "mut" },
      { "op" => "alias", "from" => "mut", "path" => ["child"], "name" => "child-view" },
      { "op" => "alias", "from" => "child-view", "path" => [], "name" => "nested-alias" },
      { "op" => "borrow", "from" => "nested-alias", "mode" => "shared", "loan" => "shared-child", "as" => "reader" }
    ])
    assert_equal "REFUTED", nested.fetch("status")
    assert_includes nested.fetch("errors").map { |item| item.fetch("code") }, "LOAN_CONFLICT"

    double = A.analyze("events" => [
      { "op" => "construct", "name" => "x", "value" => { "count" => 1 } },
      { "op" => "borrow", "from" => "x", "mode" => "mutable", "loan" => "m1", "as" => "w1" },
      { "op" => "borrow", "from" => "x", "mode" => "mutable", "loan" => "m2", "as" => "w2" }
    ])
    assert_equal "REFUTED", double.fetch("status")
  end

  def test_closure_and_uncontracted_external_alias_are_rejected
    escaped = A.analyze("events" => [
      { "op" => "construct", "name" => "state", "value" => { "count" => 1 } },
      { "op" => "borrow", "from" => "state", "mode" => "shared", "loan" => "read", "as" => "view" },
      { "op" => "capture", "name" => "view" }
    ])
    assert_equal "REFUTED", escaped.fetch("status")
    assert_includes escaped.fetch("errors").map { |item| item.fetch("code") }, "CLOSURE_ESCAPE"

    external = A.analyze("events" => [
      { "op" => "construct", "name" => "state", "value" => { "count" => 1 } },
      { "op" => "external_alias", "name" => "state", "trusted" => false }
    ])
    assert_equal "UNKNOWN", external.fetch("status")
    assert_includes external.fetch("errors").map { |item| item.fetch("code") }, "UNTRUSTED_EXTERNAL_ALIAS"
  end
end

class T29SourceOwnershipTest < Minitest::Test
  S = RubyVow::Analysis::SourceOwnership

  def analyze_body(body)
    body_lines = body.lines.map { |line| "  #{line}" }.join
    source = "# rubyvow: 1.2\nverified def ownership_probe(flag: Bool) -> Integer\n  ensures result == 1\n#{body_lines}  1\nend\n"
    parsed = RubyVow::Frontend::Source.new('ownership_probe.rbv', source).parse
    method = parsed.methods.fetch(0)
    S.analyze(method: method, source: source, path: 'ownership_probe.rbv')
  end

  def analyze_source(source, target:)
    parsed = RubyVow::Frontend::Source.new('ownership_probe.rbv', source).parse
    method = parsed.methods.find { |item| item[:target] == target }
    raise "parsed ownership target missing: #{target}; errors=#{parsed.errors.inspect}" unless method
    S.analyze(method: method, source: source, path: 'ownership_probe.rbv')
  end

  def test_source_derived_nested_graph_and_branch_paths
    result = analyze_body(<<~BODY)
      root = { child: [{ score: 1 }] }
      if flag
        borrow root do |view|
          view[:child]
        end
      else
        borrow mut root do |writer|
          writer[:child] = []
        end
      end
      drop(root)
    BODY
    assert_equal 'TESTED', result.fetch('status')
    assert_equal 2, result.fetch('path_count')
    assert_equal true, result.fetch('source_derived')
    assert_equal Digest::SHA256.hexdigest(source_for(<<~BODY)), result.fetch('source_digest')
      root = { child: [{ score: 1 }] }
      if flag
        borrow root do |view|
          view[:child]
        end
      else
        borrow mut root do |writer|
          writer[:child] = []
        end
      end
      drop(root)
    BODY
  end

  def test_branch_join_rejects_binding_moved_on_one_path
    result = analyze_body(<<~BODY)
      root = { child: { score: 1 } }
      if flag
        moved = root
      else
        moved = { child: { score: 2 } }
      end
      drop(moved)
      drop(root)
    BODY
    assert_equal 'REFUTED', result.fetch('status')
    assert_includes result.fetch('errors').map { |item| item.fetch('code') }, 'USE_AFTER_MOVE_OR_SCOPE'
  end

  def test_exceptional_borrow_ends_loan_before_later_borrow
    result = analyze_body(<<~BODY)
      root = { child: { score: 1 } }
      borrow root do |first|
        raise "stop"
      end
      borrow root do |second|
        second[:child]
      end
      drop(root)
    BODY
    assert_equal 'TESTED', result.fetch('status')
    assert result.fetch('obligations').any? { |item| item.fetch('id').start_with?('exception:') }
  end

  def test_nested_alias_and_shared_mutation_are_refuted
    nested = analyze_body(<<~BODY)
      root = { child: { score: 1 } }
      borrow mut root do |writer|
        child = writer[:child]
        borrow root do |reader|
          reader[:child]
        end
      end
      drop(root)
    BODY
    assert_equal 'REFUTED', nested.fetch('status')
    assert_includes nested.fetch('errors').map { |item| item.fetch('code') }, 'LOAN_CONFLICT'

    mutation = analyze_body(<<~BODY)
      root = { score: 1 }
      borrow root do |reader|
        reader[:score] = 2
      end
      drop(root)
    BODY
    assert_equal 'REFUTED', mutation.fetch('status')
    assert_includes mutation.fetch('errors').map { |item| item.fetch('code') }, 'LOAN_CONFLICT'
  end

  def test_returning_or_capturing_a_loan_view_is_refuted
    returned = analyze_body("root = { score: 1 }\nborrow root do |view|\n  view\nend\ndrop(root)\n")
    assert_equal 'REFUTED', returned.fetch('status')
    assert_includes returned.fetch('errors').map { |item| item.fetch('code') }, 'CLOSURE_ESCAPE'

    captured = analyze_body("root = { score: 1 }\nborrow root do |view|\n  lambda { view }\nend\ndrop(root)\n")
    assert_equal 'REFUTED', captured.fetch('status')
    assert_includes captured.fetch('errors').map { |item| item.fetch('code') }, 'CLOSURE_ESCAPE'
  end

  def test_uncontracted_dynamic_alias_and_older_dialect_remain_unknown
    dynamic = analyze_body("root = { score: 1 }\nborrow root do |view|\n  unknown_sink(view)\nend\ndrop(root)\n")
    assert_equal 'UNKNOWN', dynamic.fetch('status')
    assert_equal 'OWNERSHIP_UNSUPPORTED_SOURCE', dynamic.dig('errors', 0, 'code')

    source = "# rubyvow: 1.1\nverified def ownership_probe(flag: Bool) -> Integer\n  ensures result == 1\n  root = { score: 1 }\n  drop(root)\n  1\nend\n"
    method = RubyVow::Frontend::Source.new('ownership_probe.rbv', source).parse.methods.fetch(0)
    older = S.analyze(method: method, source: source, path: 'ownership_probe.rbv')
    assert_equal 'UNKNOWN', older.fetch('status')
    assert_equal 'OWNERSHIP_DIALECT', older.dig('errors', 0, 'code')
  end

  def test_frontend_preserves_owned_and_readonly_type_modifiers
    source = <<~RBV
      # rubyvow: 1.2
      verified def transfer(value: owned Array[Hash[Symbol, Integer]], view: readonly Array[Integer]) -> Integer
        ensures result == 1
        1
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('ownership_types.rbv', source).parse
    assert_empty parsed.errors
    assert_equal [
      { name: 'value', type: 'Array[Hash[Symbol, Integer]]', ownership: 'owned' },
      { name: 'view', type: 'Array[Integer]', ownership: 'readonly' }
    ], parsed.methods.fetch(0).fetch(:params)
  end

  def test_owned_readonly_and_immutable_parameters_bind_source_authority
    owned = <<~RBV
      # rubyvow: 1.2
      verified def release(value: owned Array[Hash[Symbol, Integer]]) -> Integer
        ensures result == 1
        drop(value)
        1
      end
    RBV
    owned_result = analyze_source(owned, target: '#release')
    assert_equal 'TESTED', owned_result.fetch('status')
    assert_equal [{ 'parameter' => 'value', 'ownership' => 'owned' }], owned_result.fetch('assumptions')
    assert_equal false, owned_result.fetch('complete')

    readonly = <<~RBV
      # rubyvow: 1.2
      verified def inspect(value: readonly Hash[Symbol, Integer]) -> Integer
        ensures result == 1
        value[:score] = 2
        1
      end
    RBV
    readonly_result = analyze_source(readonly, target: '#inspect')
    assert_equal 'REFUTED', readonly_result.fetch('status')
    assert_includes readonly_result.fetch('errors').map { |item| item.fetch('code') }, 'WRITE_WITHOUT_OWNERSHIP'

    immutable = readonly.sub('readonly Hash', 'immutable Hash')
    immutable_result = analyze_source(immutable, target: '#inspect')
    assert_equal 'REFUTED', immutable_result.fetch('status')
    assert_includes immutable_result.fetch('errors').map { |item| item.fetch('code') }, 'IMMUTABLE_WRITE'

    nested_immutable = <<~RBV
      # rubyvow: 1.2
      verified class Node
        @score: Integer
      end
      verified def mutate(value: immutable Node) -> Integer
        ensures result == 1
        borrow mut value do |writer|
          writer[:score] = 2
        end
        1
      end
    RBV
    nested_result = analyze_source(nested_immutable, target: '#mutate')
    assert_equal 'REFUTED', nested_result.fetch('status')
    assert_includes nested_result.fetch('errors').map { |item| item.fetch('code') }, 'READONLY_MUTABLE_BORROW'
  end

  def test_move_argument_and_deep_copy_are_source_derived
    source = <<~RBV
      # rubyvow: 1.2
      verified def consume(value: owned Array[Integer]) -> Integer
        ensures result == 1
        drop(value)
        1
      end
      verified def caller() -> Integer
        ensures result == 1
        root = [1]
        consume(value: move root)
        1
      end
    RBV
    moved = analyze_source(source, target: '#caller')
    assert_equal 'TESTED', moved.fetch('status')
    assert_includes moved.fetch('obligations').map { |item| item.fetch('id') }, 'move_out:root'

    used_after_move = source.sub('consume(value: move root)', "consume(value: move root)\n        drop(root)")
    moved_then_used = analyze_source(used_after_move, target: '#caller')
    assert_equal 'REFUTED', moved_then_used.fetch('status')
    assert_includes moved_then_used.fetch('errors').map { |item| item.fetch('code') }, 'USE_AFTER_MOVE_OR_SCOPE'

    external = <<~RBV
      # rubyvow: 1.2
      verified def caller() -> Integer
        ensures result == 1
        root = [1]
        external_sink(value: move root)
        1
      end
    RBV
    untrusted = analyze_source(external, target: '#caller')
    assert_equal 'UNKNOWN', untrusted.fetch('status')

    copied = analyze_body(<<~BODY)
      root = { child: [{ score: 1 }] }
      replica = deep_copy(root)
      replica[:score] = 2
      drop(root)
      drop(replica)
    BODY
    assert_equal 'TESTED', copied.fetch('status')
    assert_includes copied.fetch('obligations').map { |item| item.fetch('id') }, 'deep_copy:replica'
  end

  def test_nested_verified_class_literals_become_reference_graphs
    source = <<~RBV
      # rubyvow: 1.2
      verified class Leaf
        @score: Integer
      end
      verified class Branch
        @leaf: Leaf
        @tags: Array[Integer]
      end
      verified def build() -> Integer
        ensures result == 1
        root = Branch.new(leaf: Leaf.new(score: 1), tags: [1])
        borrow mut root do |writer|
          leaf = writer[:leaf]
          leaf[:score] = 2
        end
        drop(root)
        1
      end
    RBV
    result = analyze_source(source, target: '#build')
    assert_equal 'TESTED', result.fetch('status')
    assert result.fetch('obligations').any? { |item| item.fetch('id') == 'construct:root' }
    assert result.fetch('obligations').any? { |item| item.fetch('id') == 'write:leaf' }
  end

  def test_unknown_or_refuted_ownership_cannot_be_silently_promoted
    assert_equal 'REFUTED', RubyVow::Core.apply_source_ownership_status('SMT_VALID', [{ status: 'REFUTED' }])
    assert_equal 'CONDITIONAL', RubyVow::Core.apply_source_ownership_status('PROVED', [{ status: 'UNKNOWN' }])
    assert_equal 'CONDITIONAL', RubyVow::Core.apply_source_ownership_status('SMT_VALID', [{ status: 'TESTED' }])
  end

  private

  def source_for(body)
    "# rubyvow: 1.2\nverified def ownership_probe(flag: Bool) -> Integer\n  ensures result == 1\n#{body.lines.map { |line| "  #{line}" }.join}  1\nend\n"
  end
end
