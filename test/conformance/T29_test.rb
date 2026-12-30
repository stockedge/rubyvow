# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/analysis/ownership"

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
