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
      assert_equal "input_domain_widened", report.fetch("changes").first.fetch("classification")
      refute report.fetch("changes").first.fetch("review_required")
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
      assert_equal "guarantee_weakened", report.fetch("changes").first.fetch("classification")
      assert_equal lock_before, Digest::SHA256.file(lock_path).hexdigest
      assert_empty JSON.parse(File.read(lock_path)).fetch("approvals")
    ensure
      $stdout = previous
    end
  end

  def test_precondition_strengthening_is_reported_without_mutating_lock
    change = assert_contract_change(source('result == x', requires: 'x >= 0'), source('result == x', requires: 'x > 0'), 'x >= 0', 'x > 0')
    assert_equal 'input_domain_narrowed', change.fetch('classification')
  end

  def test_effect_row_changes_are_part_of_the_specification_diff
    need_change = assert_contract_change(source('result == x', extra: 'needs none', pure: false),
      source('result == x', extra: 'needs network', pure: false), 'none', 'network')
    assert_equal 'assumption_increase', need_change.fetch('classification')
    write_change = assert_contract_change(source('result == x', extra: 'writes none', pure: false),
      source('result == x', extra: 'writes database', pure: false), 'none', 'database')
    assert_equal 'effect_expansion', write_change.fetch('classification')
  end

  def test_input_domain_signature_changes_are_reported
    Dir.mktmpdir('rubyvow-t16-domain-signature') do |dir|
      old_path = File.join(dir, 'old.rbv')
      new_path = File.join(dir, 'new.rbv')
      File.write(old_path, source('result == x'))
      File.write(new_path, source('result == x', parameter_type: 'Bool'))
      report = RubyVow::SpecDiff.compare(old_path, new_path, approval_path: File.join(dir, 'approval.lock.json'))
      change = report.fetch(:changes).find { |row| row.fetch('id').end_with?(':input_domain') }
      assert_equal 'UNAPPROVED_CHANGE', report.fetch(:status)
      refute_nil change
      assert_includes change.fetch('old_claim'), 'Integer'
      assert_includes change.fetch('new_claim'), 'Bool'
      assert_equal 'input_domain_changed_requires_review', change.fetch('classification')
      assert_equal true, change.fetch('review_required')
    end
  end

  def test_exception_postcondition_type_changes_are_reported
    Dir.mktmpdir('rubyvow-t16-exception-post') do |dir|
      old_path = File.join(dir, 'old.rbv')
      new_path = File.join(dir, 'new.rbv')
      source = lambda do |exception|
        <<~RBV
          # rubyvow: 1
          class Example
            verified def self.value(x: Integer) -> Integer
              fails #{exception}
              ensures_on #{exception}, true
              x
            end
          end
        RBV
      end
      File.write(old_path, source.call('ArgumentError'))
      File.write(new_path, source.call('TypeError'))
      report = RubyVow::SpecDiff.compare(old_path, new_path, approval_path: File.join(dir, 'approval.lock.json'))
      assert_equal 'UNAPPROVED_CHANGE', report.fetch(:status)
      assert report.fetch(:changes).any? { |row| row.fetch('id').include?('ensures_on') }
    end
  end

  def test_unresolved_implication_is_explicit_and_requires_review
    Dir.mktmpdir('rubyvow-t16-unknown-implication') do |dir|
      old_path = File.join(dir, 'old.rbv')
      new_path = File.join(dir, 'new.rbv')
      File.write(old_path, source('result == x', requires: 'x == true', parameter_type: 'Bool'))
      File.write(new_path, source('result == x', requires: 'x != true', parameter_type: 'Bool'))
      report = RubyVow::SpecDiff.compare(old_path, new_path, approval_path: File.join(dir, 'approval.lock.json'))
      change = report.fetch(:changes).find { |row| row.fetch('kind') == 'requires' }
      assert_equal 'implication_unknown_requires_review', change.fetch('classification')
      assert_equal true, change.fetch('review_required')
      assert_includes report.fetch(:reason_codes), 'SPEC_CHANGE_REVIEW_REQUIRED'
    end
  end

  def test_sat_implication_direction_requires_an_independent_replay_witness
    z3_class = RubyVow::Verification::Z3
    original = z3_class.instance_method(:check_unsat)
    diff_singleton = RubyVow::SpecDiff.singleton_class
    original_model = RubyVow::SpecDiff.method(:implication_model)
    z3_class.define_method(:check_unsat) { |_script| { status: :sat, detail: "stubbed SAT" } }
    diff_singleton.define_method(:implication_model) do |_script, parameters|
      parameters.to_h { |name| [name, 0] }
    end
    context = { "parameters" => [["x", "Integer"]] }

    # x = 0 is a concrete witness to x >= 0 and not x > 0.
    assert_equal false, RubyVow::SpecDiff.implication("x >= 0", "x > 0", context)
    assert_equal false, RubyVow::SpecDiff.implication("true", "false", { "parameters" => [] })
    # Mutated SAT output for a true implication has no replayable witness.
    assert_equal :unknown, RubyVow::SpecDiff.implication("x > 0", "x >= 0", context)
  ensure
    z3_class.define_method(:check_unsat, original) if z3_class && original
    diff_singleton.define_method(:implication_model, original_model) if diff_singleton && original_model
  end

  def test_mode_changes_and_duplicate_inventory_targets_fail_closed_through_cli
    Dir.mktmpdir('rubyvow-t16-mode') do |dir|
      old_path = File.join(dir, 'old.rbv')
      new_path = File.join(dir, 'new.rbv')
      File.write(old_path, source('result == x'))
      File.write(new_path, source('result == x', mode: 'total'))
      out = StringIO.new
      previous = $stdout
      $stdout = out
      code = RubyVow::CLI.run(['spec-diff', old_path, new_path, '--format', 'json'])
      report = JSON.parse(out.string)
      assert_equal 3, code
      mode_change = report.fetch('changes').find { |row| row.fetch('kind') == 'mode' }
      assert_equal 'verification_mode_changed_requires_review', mode_change.fetch('classification')

      duplicate = File.join(dir, 'duplicate.rbv')
      File.write(duplicate, source('result == x') + source('result == x'))
      out.truncate(0)
      out.rewind
      code = RubyVow::CLI.run(['spec-diff', duplicate, duplicate, '--format', 'json'])
      assert_equal 2, code
      assert_equal 'ERROR', JSON.parse(out.string).fetch('status')
    ensure
      $stdout = previous
    end
  end

  def test_guarantee_weakening_and_return_reversal_are_contract_changes
    change = assert_contract_change(source('result == x'), source('result >= x'), 'result == x', 'result >= x')
    assert_equal 'guarantee_weakened', change.fetch('classification')
    assert_contract_change(source('result == x'), source('result == -x'), 'result == x', 'result == -x')
  end

  def test_duplicate_contract_ids_are_rejected_before_map_construction
    rows = [{ 'id' => 'A#f:ensures', 'claim' => 'true' }, { 'id' => 'A#f:ensures', 'claim' => 'false' }]
    error = assert_raises(ArgumentError) { RubyVow::SpecDiff.send(:unique_contract_map, rows) }
    assert_includes error.message, 'duplicate contract inventory ids'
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

  def source(claim, requires: nil, extra: nil, parameter_type: 'Integer', pure: true, mode: 'verified')
    requirement = requires ? "          requires #{requires}\n" : ""
    extra_clause = extra ? "          #{extra}\n" : ""
    pure_clause = pure ? "          pure\n" : ""
    <<~RUBY
      # rubyvow: 1
      class Example
        #{mode} def self.value(x: #{parameter_type}) -> Integer
      #{pure_clause.rstrip}
      #{requirement.rstrip}
      #{extra_clause.rstrip}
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
      report.dig(:changes, 0)
    end
  end
end
