# frozen_string_literal: true

require "minitest/autorun"
require_relative "../../lib/rubyvow/analysis/ownership"
require_relative "../../lib/rubyvow/analysis/source_ownership"
require_relative "../../lib/rubyvow/frontend/source"

class T29ExceptionUnwindingRegressionTest < Minitest::Test
  Ownership = RubyVow::Analysis::Ownership
  SourceOwnership = RubyVow::Analysis::SourceOwnership

  def test_exceptional_borrow_exit_unwinds_loan_without_running_unreachable_reborrow
    report = Ownership.analyze("events" => [
      { "op" => "construct", "name" => "document", "value" => { "profile" => { "score" => 3 } } },
      { "op" => "borrow_scope", "from" => "document", "mode" => "shared", "loan" => "read", "as" => "view",
        "events" => [{ "op" => "read", "name" => "view" }, { "op" => "raise" }] },
      { "op" => "borrow_scope", "from" => "document", "mode" => "shared", "loan" => "read-again", "as" => "again",
        "events" => [{ "op" => "read", "name" => "again" }] },
      { "op" => "drop", "name" => "document" }
    ])

    assert_equal "TESTED", report.fetch("status")
    ids = report.fetch("obligations").map { |item| item.fetch("id") }
    assert_includes ids, "exception:read"
    assert_includes ids, "end_borrow:read"
    assert_includes ids, "exception_scope_exit:document"
    refute_includes ids, "borrow:read-again"
    refute_includes ids, "drop:document"
  end

  def test_source_exceptional_borrow_exit_does_not_count_later_borrow_or_drop
    source = <<~RBV
      # rubyvow: 1.2
      verified def inspect() -> Integer
        ensures result == 1
        root = { child: { score: 1 } }
        borrow root do |first|
          raise "stop"
        end
        borrow root do |second|
          second[:child]
        end
        drop(root)
        1
      end
    RBV
    method = RubyVow::Frontend::Source.new("ownership_probe.rbv", source).parse.methods.fetch(0)
    report = SourceOwnership.analyze(method: method, source: source, path: "ownership_probe.rbv")

    assert_equal "TESTED", report.fetch("status")
    ids = report.fetch("obligations").map { |item| item.fetch("id") }
    assert ids.any? { |id| id.start_with?("exception:") }
    assert_includes ids, "exception_scope_exit:root"
    assert_equal 1, ids.count { |id| id.start_with?("borrow:") }
    refute_includes ids, "drop:root"
  end

  def test_caught_exception_still_requires_normal_owner_disposition
    report = Ownership.analyze("events" => [
      { "op" => "construct", "name" => "document", "value" => { "score" => 3 } },
      { "op" => "rescue_scope", "events" => [{ "op" => "raise" }], "rescue_events" => [] }
    ])

    assert_equal "UNKNOWN", report.fetch("status")
    assert_includes report.fetch("errors").map { |item| item.fetch("code") }, "OWNED_VALUE_LEAK"
    refute report.fetch("obligations").any? { |item| item.fetch("id").start_with?("exception_scope_exit:") }
  end
end
