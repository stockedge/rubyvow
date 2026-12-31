# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "stringio"
require "digest"
require_relative "../../lib/rubyvow/cli"

class T16SpecDiffTest < Minitest::Test
  def test_no_contract_target_cannot_be_reported_unchanged
    Dir.mktmpdir("rubyvow-t16-empty") do |dir|
      old_path = File.join(dir, "old.rbv")
      new_path = File.join(dir, "new.rbv")
      File.write(old_path, "class Empty; end\n")
      File.write(new_path, "class Empty; end\n")
      out = StringIO.new
      previous = $stdout
      $stdout = out
      code = RubyVow::CLI.run(["spec-diff", old_path, new_path, "--format", "json"])
      assert_equal 3, code
      assert_equal "UNSUPPORTED", JSON.parse(out.string).fetch("status")
    ensure
      $stdout = previous
    end
  end

  def test_precondition_change_is_not_ignored
    Dir.mktmpdir("rubyvow-t16-precondition") do |dir|
      old_path = File.join(dir, "old.rbv")
      new_path = File.join(dir, "new.rbv")
      File.write(old_path, source("result == x", requires: "x > 0"))
      File.write(new_path, source("result == x", requires: "x >= 0"))
      out = StringIO.new
      previous = $stdout
      $stdout = out
      code = RubyVow::CLI.run(["spec-diff", old_path, new_path, "--format", "json"])
      report = JSON.parse(out.string)
      assert_equal 3, code
      assert_equal "UNAPPROVED_CHANGE", report.fetch("status")
      assert_equal "x > 0", report.fetch("changes").first.fetch("old_claim")
      assert_equal "x >= 0", report.fetch("changes").first.fetch("new_claim")
    ensure
      $stdout = previous
    end
  end

  def test_tautology_weakening_is_reported_and_does_not_change_approval_lock
    Dir.mktmpdir("rubyvow-t16") do |dir|
      old_path = File.join(dir, "old.rbv")
      new_path = File.join(dir, "new.rbv")
      lock_path = File.join(dir, "approval.lock.json")
      File.write(lock_path, JSON.generate({ schema: 1, approvals: [] }))
      lock_before = Digest::SHA256.file(lock_path).hexdigest
      File.write(old_path, source("result == x"))
      File.write(new_path, source("result == result"))
      out = StringIO.new
      previous = $stdout
      $stdout = out
      code = RubyVow::CLI.run(["spec-diff", old_path, new_path, "--approval-lock", lock_path, "--format", "json"])
      report = JSON.parse(out.string)
      assert_equal 3, code
      assert_equal "UNAPPROVED_CHANGE", report.fetch("status")
      assert_equal ["APPROVAL_REQUIRED"], report.fetch("reason_codes")
      assert_equal "result == x", report.fetch("changes").first.fetch("old_claim")
      assert_equal "result == result", report.fetch("changes").first.fetch("new_claim")
      assert_equal lock_before, Digest::SHA256.file(lock_path).hexdigest
      assert_empty JSON.parse(File.read(lock_path)).fetch("approvals")
    ensure
      $stdout = previous
    end
  end

  def test_precondition_strengthening_is_reported_without_mutating_lock
    assert_contract_change(source('result == x', requires: 'x >= 0'), source('result == x', requires: 'x > 0'), 'x >= 0', 'x > 0')
  end

  def test_guarantee_weakening_and_return_reversal_are_contract_changes
    assert_contract_change(source('result == x'), source('result >= x'), 'result == x', 'result >= x')
    assert_contract_change(source('result == x'), source('result == -x'), 'result == x', 'result == -x')
  end

  def test_spec_diff_ignores_body_only_changes_for_equiv_to_check
    Dir.mktmpdir('rubyvow-t16-body') do |dir|
      old_path = File.join(dir, 'old.rbv')
      new_path = File.join(dir, 'new.rbv')
      old_source = source('result == x')
      new_source = old_source.sub(/^(\s*)x$/, '\\1-x')
      refute_equal old_source, new_source
      File.write(old_path, old_source)
      File.write(new_path, new_source)
      require_relative '../../lib/rubyvow/spec_diff'
      report = RubyVow::SpecDiff.compare(old_path, new_path, approval_path: File.join(dir, 'approval.lock.json'))
      assert_equal 'UNCHANGED', report[:status]
      assert_empty report[:changes]
      refute_equal report[:old_digest], report[:new_digest]
    end
  end

  private

  def source(claim, requires: nil)
    requirement = requires ? "          requires #{requires}\n" : ""
    <<~RUBY
      # rubyvow: 1
      class Example
        verified def self.value(x: Integer) -> Integer
          pure
      #{requirement.rstrip}
          ensures #{claim}
          x
        end
      end
    RUBY
  end

  def assert_contract_change(old_source, new_source, old_claim, new_claim)
    Dir.mktmpdir('rubyvow-t16-change') do |dir|
      old_path = File.join(dir, 'old.rbv')
      new_path = File.join(dir, 'new.rbv')
      lock_path = File.join(dir, 'approval.lock.json')
      File.write(lock_path, JSON.generate({ schema: 1, approvals: [] }))
      lock_before = Digest::SHA256.file(lock_path).hexdigest
      File.write(old_path, old_source)
      File.write(new_path, new_source)
      require_relative '../../lib/rubyvow/spec_diff'
      report = RubyVow::SpecDiff.compare(old_path, new_path, approval_path: lock_path)
      assert_equal 'UNAPPROVED_CHANGE', report[:status]
      assert_equal [old_claim, new_claim], [report.dig(:changes, 0, 'old_claim'), report.dig(:changes, 0, 'new_claim')]
      assert_equal lock_before, Digest::SHA256.file(lock_path).hexdigest
    end
  end
end
