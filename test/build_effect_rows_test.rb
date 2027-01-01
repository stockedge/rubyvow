# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require_relative "../lib/rubyvow/build"

class RubyVowBuildEffectRowsTest < Minitest::Test
  def test_build_erases_static_effect_rows_and_preserves_runtime_operations
    Dir.mktmpdir("rubyvow-build-effect-rows") do |root|
      input = File.join(root, "effects.rbv")
      output = File.join(root, "out")
      source = <<~'RBV'
        # rubyvow: 1
        class EffectRowsSample
          verified def self.call() -> Integer
            needs none
            reads wall_time, users # declared resources
            writes Database::records
            fails RecordMissing
            Clock.now
          end
          def self.runtime
            reads(:runtime_resource)
            writes = :ordinary_local
            fails(RuntimeError)
            fails Whatever
            obj.reads
            [reads(:again), writes]
          end
        end
      RBV
      File.write(input, source)

      RubyVow::Build.build(inputs: [input], output: output)
      generated = File.read(File.join(output, "effects.rb"))
      assert_equal <<~'RUBY', generated
        class EffectRowsSample
          def self.call()
            Clock.now
          end
          def self.runtime
            reads(:runtime_resource)
            writes = :ordinary_local
            fails(RuntimeError)
            fails Whatever
            obj.reads
            [reads(:again), writes]
          end
        end
      RUBY
      map = JSON.parse(File.read(File.join(output, "rubyvow-map.json")))
      assert_equal [2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], map.dig("files", 0, "line_map").map { |entry| entry.fetch("source_line") }
    end
  end

  def test_build_erases_yields_row_and_keeps_yield_body
    Dir.mktmpdir('rubyvow-build-yields') do |root|
      input = File.join(root, 'blocks.rbv')
      output = File.join(root, 'out')
      File.write(input, <<~'RBV')
        # rubyvow: 1.2
        class BlockRows
          verified def self.call() -> Integer
            yields at_most_once
            ensures result == 1
            if true
              yield 1
            else
              yield 2
            end
            1
          end
        end
      RBV
      RubyVow::Build.build(inputs: [input], output: output)
      generated = File.read(File.join(output, 'blocks.rb'))
      refute_includes generated, 'yields at_most_once'
      assert_includes generated, 'yield 1'
      assert_includes generated, 'yield 2'
    end
  end

  def test_build_rejects_malformed_effect_rows_before_creating_output
    ["reads", "writes none, users", "fails users,", "needs Database + Clock"].each do |row|
      Dir.mktmpdir("rubyvow-build-malformed-effect") do |root|
        input = File.join(root, "bad.rbv")
        output = File.join(root, "out")
        File.write(input, "# rubyvow: 1\nclass BadEffectRow\n  verified def self.call() -> Integer\n    #{row}\n    1\n  end\nend\n")

        error = assert_raises(ArgumentError, row) { RubyVow::Build.build(inputs: [input], output: output) }
        assert_match(/malformed/, error.message, row)
        refute File.exist?(output)
      end
    end
  end

  def test_build_erases_nondeterministic_clause_and_preserves_ruby_identifier_and_literal
    Dir.mktmpdir("rubyvow-build-nondeterministic") do |root|
      input = File.join(root, "effects.rbv")
      output = File.join(root, "out")
      File.write(input, <<~'RBV')
        # rubyvow: 1.2
        class EffectRowsSample
          verified def self.call() -> String
            nondeterministic # declared upper bound
            "nondeterministic"
          end
          verified def self.assignment() -> Bool
            ensures result == false
            nondeterministic   = false
            nondeterministic
          end
          verified def self.or_assignment() -> Bool
            ensures result == false
            nondeterministic ||= false
            nondeterministic
          end
          def self.runtime
            nondeterministic = "nondeterministic"
            nondeterministic
          end
        end
      RBV
      RubyVow::Build.build(inputs: [input], output: output)
      assert_equal <<~'RUBY', File.read(File.join(output, "effects.rb"))
        class EffectRowsSample
          def self.call()
            "nondeterministic"
          end
          def self.assignment()
            nondeterministic   = false
            nondeterministic
          end
          def self.or_assignment()
            nondeterministic ||= false
            nondeterministic
          end
          def self.runtime
            nondeterministic = "nondeterministic"
            nondeterministic
          end
        end
      RUBY
    end
  end

  def test_build_rejects_arguments_to_nondeterministic_clause
    Dir.mktmpdir("rubyvow-build-nondeterministic-invalid") do |root|
      input = File.join(root, "bad.rbv")
      output = File.join(root, "out")
      File.write(input, "# rubyvow: 1.2\nclass Bad\n  verified def self.call() -> Integer\n    nondeterministic true\n    1\n  end\nend\n")
      error = assert_raises(ArgumentError) { RubyVow::Build.build(inputs: [input], output: output) }
      assert_match(/malformed nondeterministic/, error.message)
      refute File.exist?(output)
    end
  end
end
