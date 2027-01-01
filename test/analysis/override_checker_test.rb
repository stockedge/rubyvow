# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/frontend/source'
require_relative '../../lib/rubyvow/analysis/override_checker'

class OverrideCheckerTest < Minitest::Test
  def test_resolves_module_relative_and_absolute_superclasses_transitively
    source = <<~RBV
      # rubyvow: 1.2
      module Outer
        class Base
          verified def self.fetch(value: Integer) -> Integer
            pure
            ensures result == value
            value
          end
        end
        class Middle < Base; end
        class Leaf < Middle
          verified def self.fetch(value: Integer) -> Integer
            pure
            ensures result == value
            value
          end
        end
      end
      class AbsoluteLeaf < ::Outer::Base
        verified def self.fetch(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
    RBV

    assert_empty errors_for(source)
  end

  def test_resolves_qualified_class_paths_and_reopened_classes
    source = <<~RBV
      # rubyvow: 1.2
      module Box
        class Base
          verified def read(value: Integer) -> Integer
            pure
            ensures result == value
            value
          end
        end
      end
      class Box::Child < Box::Base; end
      class Box::Child
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
    RBV

    assert_empty errors_for(source)
  end

  def test_relative_superclass_falls_back_to_outer_constant
    source = <<~RBV
      # rubyvow: 1.2
      class Base
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
      module Nested
        class Child < Base
          verified def read(value: Integer) -> Integer
            pure
            ensures result == value
            value
          end
        end
      end
    RBV

    assert_empty errors_for(source)
  end

  def test_nested_class_keeps_outer_class_namespace_for_superclass_lookup
    source = <<~RBV
      # rubyvow: 1.2
      class Outer
        class Base
          verified def read(value: Integer) -> Integer
            pure
            ensures result == value
            value
          end
        end
        class Middle
          class Leaf < Base
            verified def read(value: Integer) -> Integer
              pure
              ensures result == value
              value
            end
          end
        end
      end
    RBV

    assert_empty errors_for(source)
  end

  def test_instance_and_singleton_methods_are_resolved_separately
    source = <<~RBV
      # rubyvow: 1.2
      class Parent
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
        verified def self.read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
      class Child < Parent
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
    RBV

    assert_empty errors_for(source)
  end

  def test_untyped_shadow_of_typed_ancestor_is_rejected
    source = <<~RBV
      # rubyvow: 1.2
      class Parent
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
      class Child < Parent
        def read(value)
          value
        end
      end
    RBV

    assert_includes errors_for(source).map { |error| error[:code] }, 'OVERRIDE_TYPE_UNAVAILABLE'
  end

  def test_later_untyped_reopen_of_typed_ancestor_is_not_hidden
    source = <<~RBV
      # rubyvow: 1.2
      class Parent
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
      class Parent
        def read(value)
          value
        end
      end
      class Child < Parent
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
    RBV

    assert_includes errors_for(source).map { |error| error[:code] }, 'OVERRIDE_TYPE_UNAVAILABLE'
  end

  def test_ambiguous_dynamic_superclass_fails_closed_for_verified_method
    source = <<~RBV
      # rubyvow: 1.2
      class Child < superclass_for(Child)
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
    RBV

    assert_includes errors_for(source).map { |error| error[:code] }, 'OVERRIDE_INHERITANCE_AMBIGUOUS'
  end

  def test_checker_leaves_plain_ruby_endless_defs_alone
    source = <<~RUBY
      class Parent
        def read = 1
      end
      class Child < Parent
        def read = 2
      end
    RUBY

    assert_empty RubyVow::Analysis::OverrideChecker.check(source, [])
  end

  def test_unverified_external_subclass_remains_ordinary_ruby
    source = <<~RUBY
      class ApplicationChild < FrameworkBase
        def read = :local
      end
    RUBY

    assert_empty RubyVow::Analysis::OverrideChecker.check(source, [])
  end

  def test_comment_contracts_bind_to_definition_line_and_reject_bad_override
    source = <<~RUBY
      class Parent
        # @vow verified (value: Integer) -> Integer
        # @ensures result == value
        def read(value)
          value
        end
      end
      class Child < Parent
        # @vow verified (value: Integer) -> String
        # @ensures result != nil
        def read(value)
          value.to_s
        end
      end
    RUBY
    parsed = RubyVow::Frontend::Source.new('comment-override.rb', source).parse
    assert_empty parsed.errors, parsed.errors.inspect

    codes = RubyVow::Analysis::OverrideChecker.check(source, parsed.methods).map { |error| error[:code] }
    assert_includes codes, 'OVERRIDE_RETURN_NOT_COVARIANT'
  end

  def test_sidecar_contract_uses_the_implementation_source_for_inheritance
    Dir.mktmpdir('rubyvow-sidecar-override-') do |directory|
      implementation_path = File.join(directory, 'models.rb')
      sidecar_path = File.join(directory, 'models.rbvs')
      implementation = <<~RUBY
        class Parent
          def read(value)
            value
          end
        end
        class Child < Parent
          def read(value)
            value.to_s
          end
        end
      RUBY
      sidecar = <<~RBVS
        spec Parent#read
        verified (value: Integer) -> Integer
        pure
        ensures result == value
        end
        spec Child#read
        verified (value: Integer) -> String
        pure
        ensures result != nil
        end
      RBVS
      File.binwrite(implementation_path, implementation)
      File.binwrite(sidecar_path, sidecar)

      parsed = RubyVow::Frontend::Source.new(sidecar_path, sidecar, source_path: implementation_path).parse
      assert_empty parsed.errors, parsed.errors.inspect
      assert_equal implementation, parsed.implementation_source
      errors = RubyVow::Analysis::OverrideChecker.check(parsed.implementation_source, parsed.methods)

      assert_includes errors.map { |error| error[:code] }, 'OVERRIDE_RETURN_NOT_COVARIANT'
      assert_equal implementation.lines.rindex { |line| line.include?('def read(value)') } + 1,
        errors.find { |error| error[:code] == 'OVERRIDE_RETURN_NOT_COVARIANT' }[:line]
    end
  end

  def test_checker_sanitizes_supported_extended_header_markers
    verified_source = <<~RBV
      # rubyvow: 1.2
      class Parent
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
      class Child < Parent
        verified def read(value: Integer) -> Integer
          pure
          ensures result == value
          value
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('extended-headers.rbv', verified_source).parse
    assert_empty parsed.errors, parsed.errors.inspect

    %w[total typed checked].each do |marker|
      source = verified_source.gsub('verified def', "#{marker} def")
      assert_empty RubyVow::Analysis::OverrideChecker.check(source, parsed.methods), marker
    end
  end

  def test_closed_identity_bodies_supply_effect_evidence_for_narrower_failure_sets
    source = <<~RBV
      # rubyvow: 1.2
      exception Missing
      class Parent
        verified def read(value: Integer) -> Integer
          fails Missing
          ensures result == value
          value
        end
      end
      class Child < Parent
        verified def read(value: Integer) -> Integer
          ensures result == value
          value
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('closed-effects.rbv', source).parse
    assert_empty parsed.errors, parsed.errors.inspect
    assert_empty RubyVow::Analysis::OverrideChecker.check(source, parsed.methods)

    incompatible = source.sub("class Child < Parent\n  verified def read(value: Integer) -> Integer",
      "class Child < Parent\n  verified def read(value: Integer) -> String")
    parsed_bad = RubyVow::Frontend::Source.new('bad-effect-override.rbv', incompatible).parse
    assert_empty parsed_bad.errors, parsed_bad.errors.inspect
    codes = RubyVow::Analysis::OverrideChecker.check(incompatible, parsed_bad.methods).map { |error| error[:code] }
    assert_includes codes, 'OVERRIDE_RETURN_NOT_COVARIANT'
    refute_includes codes, 'OVERRIDE_EFFECTS_UNVERIFIABLE'
  end

  def test_unresolved_body_calls_do_not_gain_effect_evidence
    source = <<~RBV
      # rubyvow: 1.2
      exception Missing
      class Parent
        verified def read(value: Integer) -> Integer
          fails Missing
          ensures result == value
          calculate(value)
        end
      end
      class Child < Parent
        verified def read(value: Integer) -> Integer
          ensures result == value
          calculate(value)
        end
      end
    RBV
    parsed = RubyVow::Frontend::Source.new('open-effects.rbv', source).parse
    assert_empty parsed.errors, parsed.errors.inspect

    codes = RubyVow::Analysis::OverrideChecker.check(source, parsed.methods).map { |error| error[:code] }
    assert_includes codes, 'OVERRIDE_EFFECTS_UNVERIFIABLE'
  end

  private

  def errors_for(source)
    parsed = RubyVow::Frontend::Source.new('override-check.rbv', source).parse
    assert_empty parsed.errors, parsed.errors.inspect
    RubyVow::Analysis::OverrideChecker.check(source, parsed.methods)
  end
end
