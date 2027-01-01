# frozen_string_literal: true

require 'minitest/autorun'
require 'tmpdir'
require_relative '../../lib/rubyvow/build'

class RubyVowT02BuildDuplicatesTest < Minitest::Test
  def test_nested_constants_with_same_leaf_name_in_distinct_namespaces_are_allowed
    Dir.mktmpdir('rubyvow-t02-nested') do |root|
      left = File.join(root, 'left.rb')
      right = File.join(root, 'right.rb')
      File.write(left, "module T02Left\n  class Entry; end\nend\n")
      File.write(right, "module T02Right\n  class Entry; end\nend\n")

      report = RubyVow::Build.build(inputs: [left, right], output: File.join(root, 'out'))
      assert_equal 'BUILT', report.fetch(:status)
    end
  end

  def test_nested_and_absolute_declarations_of_same_constant_are_reported_with_lines
    Dir.mktmpdir('rubyvow-t02-absolute') do |root|
      left = File.join(root, 'nested.rb')
      right = File.join(root, 'absolute.rb')
      File.write(left, "module T02Shared\n  class Entry; end\nend\n")
      File.write(right, "class ::T02Shared::Entry; end\n")

      error = assert_raises(ArgumentError) do
        RubyVow::Build.build(inputs: [left, right], output: File.join(root, 'out'))
      end
      assert_match(/T02Shared::Entry/, error.message)
      assert_match(/nested\.rb:2/, error.message)
      assert_match(/absolute\.rb:1/, error.message)
    end
  end

  def test_constant_assignments_are_included_in_duplicate_detection
    Dir.mktmpdir('rubyvow-t02-assignments') do |root|
      left = File.join(root, 'left.rb')
      right = File.join(root, 'right.rb')
      File.write(left, "module T02Assignments\n  VALUE = 1\nend\n")
      File.write(right, "T02Assignments::VALUE = 2\n")

      error = assert_raises(ArgumentError) do
        RubyVow::Build.build(inputs: [left, right], output: File.join(root, 'out'))
      end
      assert_match(/T02Assignments::VALUE/, error.message)
      assert_match(/left\.rb:2/, error.message)
      assert_match(/right\.rb:1/, error.message)
    end
  end

  def test_dynamic_qualified_constant_does_not_collide_with_literal_constant
    Dir.mktmpdir('rubyvow-t02-dynamic-path') do |root|
      literal = File.join(root, 'literal.rb')
      dynamic = File.join(root, 'dynamic.rb')
      File.write(literal, "Entry = 1\n")
      File.write(dynamic, "factory()::Entry = 2\n")

      report = RubyVow::Build.build(inputs: [literal, dynamic], output: File.join(root, 'out'))
      assert_equal 'BUILT', report.fetch(:status)
    end
  end
end
