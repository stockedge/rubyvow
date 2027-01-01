# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "stringio"
require_relative "../lib/rubyvow/cli"

class CLIIntegerEffectsTest < Minitest::Test
  def invoke(*args)
    output = StringIO.new
    previous = $stdout
    $stdout = output
    code = RubyVow::CLI.run([*args, "--format", "json"])
    [code, JSON.parse(output.string)]
  ensure
    $stdout = previous
  end

  def test_init_example_integer_arithmetic_is_reported_tested_and_incomplete
    Dir.mktmpdir do |directory|
      code, created = invoke("init", directory)
      assert_equal 0, code
      path = File.join(directory, created.fetch("files").fetch(0))

      code, report = invoke("effects", path)
      assert_equal 3, code
      assert_equal "TESTED", report.fetch("status")
      assert_equal false, report.fetch("complete")
      assert_empty report.fetch("unresolved_calls")
    end
  end

  def test_untyped_integer_arithmetic_remains_unresolved
    Dir.mktmpdir do |directory|
      path = File.join(directory, "untyped.rb")
      manifest = File.join(directory, "effects.json")
      File.write(path, "class Untyped; def self.sum(a, b); a + b; end; end\n")
      File.write(manifest, JSON.generate("target" => "Untyped.sum", "declared_effects" => {}, "external_effects" => {}))

      code, report = invoke("effects", path, "--manifest", manifest)
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      assert_equal "a.+", report.dig("unresolved_calls", 0, "call")
    end
  end

  def test_erased_line_map_binds_selected_method_after_an_earlier_method_shrinks
    Dir.mktmpdir do |directory|
      path = File.join(directory, "shifted.rbv")
      manifest = File.join(directory, "effects.json")
      File.write(path, <<~RUBY)
        # rubyvow: 1
        class Shifted
          verified def self.first(value: Integer) -> Integer
            pure
            ensures result == value
            value
          end

          verified def self.sum(a: Integer, b: Integer) -> Integer
            pure
            ensures result == a + b
            a + b
          end
        end
      RUBY
      File.write(manifest, JSON.generate("target" => "Shifted.sum", "external_effects" => {}))

      code, report = invoke("effects", path, "--manifest", manifest)
      assert_equal 3, code
      assert_equal "TESTED", report.fetch("status")
      assert_equal "Shifted.sum", report.fetch("target")
    end
  end

  def test_missing_erased_line_map_does_not_enable_integer_arithmetic
    Dir.mktmpdir do |directory|
      path = File.join(directory, "missing-map.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1
        class MissingMap
          verified def self.sum(a: Integer, b: Integer) -> Integer
            pure
            ensures result == a + b
            a + b
          end
        end
      RUBY
      erased = RubyVow::Build.erase(path, File.binread(path), "missing-map.rb").first

      original_erase = RubyVow::Build.method(:erase)
      RubyVow::Build.define_singleton_method(:erase) do |_source_path, _bytes, _output_path, **_options|
        [erased, [], []]
      end
      begin
        input = RubyVow::Analysis::EffectInputs.resolve(path, File.binread(path))
        assert_nil input.fetch(:typed_method)
        assert_nil input.fetch(:analyzed_definition_line)
        report = RubyVow::Analysis::SourceEffects.analyze(input.fetch(:source), target: input.fetch(:target),
          declared_effects: input.fetch(:declared_effects), external_effects: input.fetch(:external_effects),
          typed_method: input.fetch(:typed_method), analyzed_definition_line: input.fetch(:analyzed_definition_line))
        assert_equal "UNKNOWN", report.fetch("status")
      ensure
        RubyVow::Build.define_singleton_method(:erase, original_erase)
      end
    end
  end

  def test_explicit_sidecar_binds_implementation_line_when_contract_header_differs
    Dir.mktmpdir do |directory|
      implementation = File.join(directory, "sidecar.rb")
      sidecar = File.join(directory, "sidecar.rbvs")
      File.write(implementation, <<~RUBY)
        class SidecarMath
          def self.sum(a, b)
            a + b
          end
        end
      RUBY
      File.write(sidecar, <<~RUBY)
        # sidecar declarations precede the implementation's def line
        # and intentionally have their own header location.
        spec SidecarMath.sum
          verified (a: Integer, b: Integer) -> Integer
          pure
          ensures result == a + b
        end
      RUBY

      code, report = invoke("effects", sidecar)
      assert_equal 3, code
      assert_equal "TESTED", report.fetch("status")
      assert_equal "SidecarMath.sum", report.fetch("target")
    end
  end

  def test_comment_contract_and_sidecar_for_same_target_are_rejected
    Dir.mktmpdir do |directory|
      implementation = File.join(directory, "duplicate.rb")
      sidecar = File.join(directory, "duplicate.rbvs")
      File.write(implementation, <<~RUBY)
        class DuplicateContract
          # @vow verified () -> Integer
          # @pure
          # @ensures result == 1
          def self.call
            1
          end
        end
      RUBY
      File.write(sidecar, <<~RUBY)
        spec DuplicateContract.call
          verified () -> Integer
          pure
          ensures result == 1
        end
      RUBY

      code, report = invoke("effects", implementation)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
      assert_match(/both declare effects/, report.dig("errors", 0, "message"))
    end
  end

  def test_integer_operator_overload_prevents_pure_arithmetic_shortcut
    Dir.mktmpdir do |directory|
      path = File.join(directory, "overloaded.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1
        class Integer
          def +(other)
            external_write(other)
          end
        end
        class CustomMath
          verified def self.sum(a: Integer, b: Integer) -> Integer
            ensures result >= 0
            a + b
          end
        end
      RUBY

      code, report = invoke("effects", path)
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      assert_equal "a.+", report.dig("unresolved_calls", 0, "call")
      assert_empty report.fetch("analysis_assumptions")
    end
  end
end
