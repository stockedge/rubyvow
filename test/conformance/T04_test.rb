# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "prism"
require_relative "../../lib/rubyvow/frontend/source"
require_relative "../../lib/rubyvow/verification/checker"
require_relative "../../lib/rubyvow/runtime/boundary"

class T04Test < Minitest::Test
  SOURCE = <<~RUBY
    # rubyvow: 1
    class AccountMath
      verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
        requires balance >= 0 && amount > 0 && amount <= balance
        ensures result == balance - amount
        balance - amount
      end
    end
  RUBY

  def setup
    @method = RubyVow::Frontend::Source.new("withdraw.rbv", SOURCE).parse.methods.fetch(0)
    @checker = RubyVow::Verification::Checker.new(@method, Digest::SHA256.hexdigest(SOURCE), "withdraw.rbv")
    @requires = @method[:clauses].select { |clause| clause[:kind] == "requires" }.map { |clause| clause[:text] }
    @ensures = @method[:clauses].select { |clause| clause[:kind] == "ensures" }.map { |clause| clause[:text] }
    @monitor = RubyVow::Runtime::BoundaryMonitor.new(
      name: @method[:target], parameters: @method[:params].to_h { |parameter| [parameter[:name], parameter[:type]] },
      requires: @requires, ensures: @ensures
    )
  end

  def test_concrete_call_obligations_reject_overdraw_and_zero_amount
    assert_equal "REFUTED", @checker.check_call(balance: 100, amount: 150).fetch(:status)
    assert_equal "REFUTED", @checker.call_obligation(balance: 100, amount: 0).fetch(:status)
    assert_equal "TESTED", @checker.check_call(balance: 100, amount: 30).fetch(:status)
  end

  def test_boundary_monitor_rejects_before_body_and_accepts_valid_calls
    executions = 0
    [ { balance: 100, amount: 150 }, { balance: 100, amount: 0 } ].each do |arguments|
      assert_raises(RubyVow::Runtime::PreconditionViolation) do
        @monitor.call(arguments) { |env| executions += 1; env.fetch("balance") - env.fetch("amount") }
      end
    end
    assert_equal 0, executions
    valid = @monitor.call(balance: 100, amount: 30) do |env|
      executions += 1
      env.fetch("balance") - env.fetch("amount")
    end
    assert_equal 70, valid
    assert_equal 1, executions
  end

  def test_boundary_monitor_checks_postcondition_and_parameter_types
    assert_raises(RubyVow::Runtime::PostconditionViolation) do
      @monitor.call(balance: 100, amount: 30) { |_env| 130 }
    end
    assert_raises(RubyVow::Runtime::PreconditionViolation) do
      @monitor.call(balance: 100, amount: "30") { flunk "body must not run" }
    end
  end
end
