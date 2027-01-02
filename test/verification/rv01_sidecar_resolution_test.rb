# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "stringio"
require "tmpdir"
require_relative "../../lib/rubyvow/frontend/source"
require_relative "../../lib/rubyvow/cli"

class RV01SidecarResolutionTest < Minitest::Test
  def parse_pair(implementation, sidecar)
    Dir.mktmpdir("rubyvow-rv01-sidecar") do |directory|
      implementation_path = File.join(directory, "candidate.rb")
      sidecar_path = File.join(directory, "candidate.rbvs")
      File.binwrite(implementation_path, implementation)
      File.binwrite(sidecar_path, sidecar)
      return RubyVow::Frontend::Source.new(sidecar_path, sidecar, source_path: implementation_path).parse
    end
  end

  def test_qualified_nested_targets_and_all_static_method_kinds_resolve_without_loading
    Dir.mktmpdir("rubyvow-rv01-sidecar-no-load") do |directory|
      sentinel = File.join(directory, "candidate-loaded")
      implementation = <<~RUBY
        File.write(#{sentinel.inspect}, "loaded")
        module Commerce
          class Accounts
            def self.singleton_value(value)
              value
            end
            def instance_value(value)
              value
            end
            class << self
              def eigen_value(value)
                value
              end
            end
          end
        end
        class ::Shared::Absolute
          def self.value(input)
            input
          end
        end
      RUBY
      sidecar = <<~RBVS
        spec Commerce::Accounts.singleton_value
          verified (value: Integer) -> Integer
        end
        spec Commerce::Accounts#instance_value
          verified (value: Integer) -> Integer
        end
        spec Commerce::Accounts.eigen_value
          verified (value: Integer) -> Integer
        end
        spec Shared::Absolute.value
          verified (input: Integer) -> Integer
        end
      RBVS
      implementation_path = File.join(directory, "candidate.rb")
      sidecar_path = File.join(directory, "candidate.rbvs")
      File.binwrite(implementation_path, implementation)
      File.binwrite(sidecar_path, sidecar)

      parsed = RubyVow::Frontend::Source.new(sidecar_path, sidecar, source_path: implementation_path).parse

      assert_empty parsed.errors
      assert_equal %w[Commerce::Accounts.singleton_value Commerce::Accounts#instance_value
        Commerce::Accounts.eigen_value Shared::Absolute.value].sort,
        parsed.methods.map { |method| method.fetch(:target) }.sort
      refute File.exist?(sentinel), "sidecar resolution executed the candidate implementation"
    end
  end

  def test_wrong_parameter_order_is_rejected
    parsed = parse_pair(<<~RUBY, <<~RBVS)
      class Account
        def self.transfer(amount:, balance:)
          balance - amount
        end
      end
    RUBY
      spec Account.transfer
        verified (balance: Integer, amount: Integer) -> Integer
      end
    RBVS

    assert_includes parsed.errors.map { |error| error.fetch(:code) }, "SIDECAR_PARAMETER_MISMATCH"
    assert_empty parsed.methods
  end

  def test_duplicate_implementation_matches_are_rejected
    parsed = parse_pair(<<~RUBY, <<~RBVS)
      class Account
        def self.value(input)
          input
        end
      end
      class Account
        def self.value(input)
          input + 1
        end
      end
    RUBY
      spec Account.value
        verified (input: Integer) -> Integer
      end
    RBVS

    assert_includes parsed.errors.map { |error| error.fetch(:code) }, "DUPLICATE_IMPLEMENTATION_TARGET"
    assert_empty parsed.methods
  end

  def test_missing_target_and_wrong_method_kind_are_distinguished
    missing = parse_pair("class Account; def self.other(input); input; end; end\n", <<~RBVS)
      spec Account.value
        verified (input: Integer) -> Integer
      end
    RBVS
    wrong_kind = parse_pair("class Account; def self.value(input); input; end; end\n", <<~RBVS)
      spec Account#value
        verified (input: Integer) -> Integer
      end
    RBVS

    assert_includes missing.errors.map { |error| error.fetch(:code) }, "TARGET_NOT_FOUND"
    assert_includes wrong_kind.errors.map { |error| error.fetch(:code) }, "TARGET_METHOD_KIND_MISMATCH"
  end

  def test_dynamic_definition_receivers_are_not_mistaken_for_lexical_instance_methods
    parsed = parse_pair(<<~RUBY, <<~RBVS)
      class Account
        def other.value(input)
          input
        end
        class << other
          def changed(input)
            input
          end
        end
      end
    RUBY
      spec Account#value
        verified (input: Integer) -> Integer
      end
      spec Account#changed
        verified (input: Integer) -> Integer
      end
    RBVS

    assert_equal 2, parsed.errors.count { |error| error.fetch(:code) == "DYNAMIC_METHOD_RECEIVER" }
    assert_empty parsed.methods
  end

  def test_conditionally_created_definition_cannot_be_selected_as_a_static_target
    parsed = parse_pair(<<~RUBY, <<~RBVS)
      class Account
        if ENV["ENABLE_VALUE"]
          def self.value(input)
            input
          end
        end
      end
    RUBY
      spec Account.value
        verified (input: Integer) -> Integer
      end
    RBVS

    assert_includes parsed.errors.map { |error| error.fetch(:code) }, "DYNAMIC_METHOD_DEFINITION"
    assert_empty parsed.methods
  end

  def test_malformed_or_unqualified_spec_target_is_rejected
    parsed = parse_pair("class Account; def self.value(input); input; end; end\n", <<~RBVS)
      spec value
        verified (input: Integer) -> Integer
      end
    RBVS

    assert_includes parsed.errors.map { |error| error.fetch(:code) }, "INVALID_SIDECAR_TARGET"
  end

  def test_inline_comment_and_sidecar_contracts_for_same_target_are_rejected
    implementation = <<~RUBY
      class Account
        # @vow verified (input: Integer) -> Integer
        # @ensures result == input
        def self.value(input:)
          input
        end
      end
    RUBY
    sidecar = <<~RBVS
      spec Account.value
        verified (input: Integer) -> Integer
        ensures result == input
      end
    RBVS
    parsed = parse_pair(implementation, sidecar)

    assert_includes parsed.errors.map { |error| error.fetch(:code) }, "DUPLICATE_CONTRACT_SOURCE"
    assert_equal ["Account.value"], parsed.methods.map { |method| method.fetch(:target) }
  end

  def test_cli_check_uses_the_sidecar_resolver_and_reports_parameter_order_error
    Dir.mktmpdir("rubyvow-rv01-sidecar-cli") do |directory|
      implementation_path = File.join(directory, "candidate.rb")
      sidecar_path = File.join(directory, "candidate.rbvs")
      File.binwrite(implementation_path, <<~RUBY)
        class Account
          def self.transfer(amount:, balance:)
            balance - amount
          end
        end
      RUBY
      File.binwrite(sidecar_path, <<~RBVS)
        spec Account.transfer
          verified (balance: Integer, amount: Integer) -> Integer
        end
      RBVS
      old_stdout = $stdout
      output = StringIO.new
      $stdout = output
      code = RubyVow::CLI.run(["check", sidecar_path, "--format", "json"])
      report = JSON.parse(output.string)

      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
      assert_includes report.fetch("reason_codes"), "SIDECAR_PARAMETER_MISMATCH"
    ensure
      $stdout = old_stdout
    end
  end
end
