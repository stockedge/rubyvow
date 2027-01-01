# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "tmpdir"
require "stringio"
require_relative "../lib/rubyvow/cli"

class CLISourceEffectsTest < Minitest::Test
  def invoke(path, *options)
    output = StringIO.new
    previous = $stdout
    $stdout = output
    code = RubyVow::CLI.run(["effects", path, "--format", "json", *options])
    [code, JSON.parse(output.string)]
  ensure
    $stdout = previous
  end

  def test_rbv_declared_bound_is_used_and_manifest_cannot_widen_it
    Dir.mktmpdir do |dir|
      path = File.join(dir, "writer.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1
        class Writer
          verified def self.call() -> String
            writes users
            ensures result == 1
            1
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code
      assert_equal ["users"], report.dig("declared_effects", "writes")
      manifest = File.join(dir, "effects.json")
      File.write(manifest, JSON.generate("target" => "Writer.call", "declared_effects" => { "writes" => ["users", "audit"] }, "external_effects" => {}))
      code, report = invoke(path, "--manifest", manifest)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
    end
  end

  def test_ruby_sidecar_supplies_effect_rows
    Dir.mktmpdir do |dir|
      path = File.join(dir, "writer.rb")
      File.write(path, "class Writer\n  def self.call\n    1\n  end\nend\n")
      File.write(File.join(dir, "writer.rbvs"), <<~RUBY)
        # rubyvow: 1
        spec Writer.call
          verified () -> Integer
          writes users
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code
      assert_equal ["users"], report.dig("declared_effects", "writes")
      assert report.dig("binding_digests", "sidecar")
    end
  end

  def test_yield_count_violation_refutes_even_when_effect_analysis_is_incomplete
    Dir.mktmpdir do |dir|
      path = File.join(dir, "iterator.rb")
      File.write(path, <<~RUBY)
        class Iterator
          # @vow verified () -> Integer
          # @yields once
          def self.call
            yield 1
            yield 2
            2
          end
        end
      RUBY

      code, report = invoke(path)
      assert_equal 1, code
      assert_equal "REFUTED", report.dig("yield_counts", "status")
      assert_equal "REFUTED", report.fetch("status")
    end
  end

  def test_rbv_unchecked_result_and_effects_make_effects_cli_unknown
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unchecked.rbv")
      File.write(path, <<~'RUBY')
        # rubyvow: 2.0
        class UncheckedCLI
          verified def self.call() -> Integer
            writes none
            ensures result == 1
            unchecked do
              External.write
              1
            end
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      assert report.fetch("unresolved_calls").any? { |call| call["reason"] == "unchecked block result and effects are unknown" }
    end
  end

  def test_rbv_unchecked_effect_propagates_through_an_internal_caller
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unchecked_caller.rbv")
      File.write(path, <<~'RUBY')
        # rubyvow: 2.0
        class UncheckedCaller
          verified def self.call() -> Integer
            writes none
            ensures result == 1
            inner
          end
          def self.inner
            unchecked do
              External.write
              1
            end
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
      assert report.fetch("unresolved_calls").any? { |call| call["reason"] == "unchecked block result and effects are unknown" }
    end
  end

  def test_rbv_and_rbvs_yield_rows_reach_the_effects_report
    Dir.mktmpdir do |dir|
      rbv = File.join(dir, "iterator.rbv")
      File.write(rbv, <<~RUBY)
        # rubyvow: 1.2
        class Iterator
          verified def self.call() -> Integer
            yields once
            ensures result == 2
            yield 1
            yield 2
            2
          end
        end
      RUBY
      code, report = invoke(rbv)
      assert_equal 1, code
      assert_equal "REFUTED", report.dig("yield_counts", "status")

      rb = File.join(dir, "sidecar_iterator.rb")
      File.write(rb, "class Iterator\n  def self.call\n    yield 1\n    yield 2\n    2\n  end\nend\n")
      File.write(File.join(dir, "sidecar_iterator.rbvs"), <<~RUBY)
        # rubyvow: 1.2
        spec Iterator.call
          verified () -> Integer
          yields once
          ensures result == 2
        end
      RUBY
      code, report = invoke(rb)
      assert_equal 1, code
      assert_equal "REFUTED", report.dig("yield_counts", "status")
      assert report.dig("binding_digests", "sidecar")
    end
  end

  def test_manifest_may_supply_external_contracts_without_repeating_source_bound
    Dir.mktmpdir do |dir|
      path = File.join(dir, "writer.rb")
      File.write(path, <<~RUBY)
        class Writer
          # @vow verified () -> Integer
          # @writes none
          # @ensures result == 1
          def self.call
            1
          end
        end
      RUBY
      manifest = File.join(dir, "effects.json")
      File.write(manifest, JSON.generate("target" => "Writer.call", "external_effects" => {}))
      code, report = invoke(path, "--manifest", manifest)
      assert_equal 3, code, report.inspect
      assert_equal "TESTED", report.fetch("status")
      assert_equal [], report.dig("declared_effects", "writes")
    end
  end

  def test_adjacent_and_explicit_sidecar_conflicts_are_rejected
    Dir.mktmpdir do |dir|
      path = File.join(dir, "writer.rb")
      sidecar = File.join(dir, "writer.rbvs")
      File.write(path, <<~RUBY)
        class Writer
          # @vow verified () -> Integer
          # @writes users
          # @ensures result == 1
          def self.call
            1
          end
        end
      RUBY
      File.write(sidecar, <<~RUBY)
        # rubyvow: 1
        spec Writer.call
          verified () -> Integer
          writes audit
        end
      RUBY
      [path, sidecar].each do |input_path|
        code, report = invoke(input_path)
        assert_equal 2, code
        assert_equal "ERROR", report.fetch("status")
      end
    end
  end

  def test_explicit_empty_sidecar_is_rejected_even_with_external_manifest
    Dir.mktmpdir do |dir|
      path = File.join(dir, "writer.rb")
      sidecar = File.join(dir, "writer.rbvs")
      manifest = File.join(dir, "effects.json")
      File.write(path, "class Writer\n  def self.call\n    1\n  end\nend\n")
      File.write(sidecar, "# rubyvow: 1\n")
      File.write(manifest, JSON.generate("target" => "Writer.call", "external_effects" => {}))
      code, report = invoke(sidecar, "--manifest", manifest)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
    end
  end

  def test_comment_contract_bounds_private_call_effects
    Dir.mktmpdir do |dir|
      path = File.join(dir, "writer.rb")
      File.write(path, <<~RUBY)
        class Writer
          # @vow verified () -> Integer
          # @writes users
          # @ensures result == 1
          def self.call
            Repo.write() || 1
          end
        end
      RUBY
      manifest = File.join(dir, "effects.json")
      File.write(manifest, JSON.generate(
        "target" => "Writer.call",
        "declared_effects" => { "writes" => ["users"] },
        "external_effects" => { "Repo.write" => { "writes" => ["audit"] } }
      ))
      code, report = invoke(path, "--manifest", manifest)
      assert_equal 1, code
      assert_equal ["users"], report.dig("declared_effects", "writes")
      assert_equal ["audit"], report.dig("observed_effects", "writes")
      assert_equal ["writes:audit"], report.fetch("excess_effects")
    end
  end

  def test_comment_contract_unresolved_call_is_not_promoted
    Dir.mktmpdir do |dir|
      path = File.join(dir, "writer.rb")
      File.write(path, <<~RUBY)
        class Writer
          # @vow verified () -> Integer
          # @writes none
          # @ensures result == 1
          def self.call
            Dynamic.send(:write) || 1
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code
      assert_equal "UNKNOWN", report.fetch("status")
    end
  end

  def test_rbv_clause_bounds_wall_clock_read_and_marks_nondeterminism
    Dir.mktmpdir do |dir|
      path = File.join(dir, "clock.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1.2
        class Clock
          verified def self.call() -> Integer
            reads wall_time
            nondeterministic
            ensures result != nil
            Time.now
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code, report.inspect
      assert_equal "TESTED", report.fetch("status")
      assert_equal true, report.dig("declared_effects", "nondeterministic")
      assert_includes report.dig("observed_effects", "reads"), "wall_time"
    end
  end

  def test_ruby_comment_contract_carries_nondeterministic_flag
    Dir.mktmpdir do |dir|
      path = File.join(dir, "clock.rb")
      File.write(path, <<~RUBY)
        class Clock
          # @vow verified () -> String
          # @reads wall_time
          # @nondeterministic
          # @ensures result != nil
          def self.call
            Time.now
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code, report.inspect
      assert_equal true, report.dig("declared_effects", "nondeterministic")
      assert_includes report.dig("observed_effects", "reads"), "wall_time"
    end
  end

  def test_rbvs_sidecar_carries_nondeterministic_flag
    Dir.mktmpdir do |dir|
      path = File.join(dir, "clock.rb")
      File.write(path, "class Clock\n  def self.call\n    Time.now\n  end\nend\n")
      File.write(File.join(dir, "clock.rbvs"), <<~RUBY)
        # rubyvow: 1.2
        spec Clock.call
          verified () -> String
          reads wall_time
          nondeterministic
        end
      RUBY
      code, report = invoke(path)
      assert_equal 3, code, report.inspect
      assert_equal true, report.dig("declared_effects", "nondeterministic")
      assert_includes report.dig("observed_effects", "reads"), "wall_time"
    end
  end

  def test_random_reads_require_explicit_bound_even_when_nondeterministic
    Dir.mktmpdir do |dir|
      path = File.join(dir, "dice.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1.2
        class Dice
          verified def self.call() -> Integer
            reads none
            nondeterministic
            ensures result >= 0
            rand
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 1, code
      assert_equal "REFUTED", report.fetch("status")
      assert_includes report.fetch("excess_effects"), "reads:random"
    end
  end

  def test_manifest_nondeterministic_is_part_of_declared_effects
    Dir.mktmpdir do |dir|
      path = File.join(dir, "clock.rb")
      File.write(path, "class Clock\n  def self.call\n    Time.now\n  end\nend\n")
      manifest = File.join(dir, "effects.json")
      File.write(manifest, JSON.generate("target" => "Clock.call", "declared_effects" => { "reads" => ["wall_time"], "nondeterministic" => true },
        "external_effects" => {}))
      code, report = invoke(path, "--manifest", manifest)
      assert_equal 3, code
      assert_equal true, report.dig("declared_effects", "nondeterministic")
      File.write(manifest, JSON.generate("target" => "Clock.call", "declared_effects" => { "reads" => ["wall_time"] },
        "nondeterministic" => true, "external_effects" => {}))
      code, report = invoke(path, "--manifest", manifest)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
    end
  end

  def test_manifest_cannot_add_nondeterminism_missing_from_source_declaration
    Dir.mktmpdir do |dir|
      path = File.join(dir, "clock.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1.2
        class Clock
          verified def self.call() -> String
            reads wall_time
            ensures result != nil
            Time.now
          end
        end
      RUBY
      manifest = File.join(dir, "effects.json")
      File.write(manifest, JSON.generate("target" => "Clock.call",
        "declared_effects" => { "reads" => ["wall_time"], "nondeterministic" => true }, "external_effects" => {}))
      code, report = invoke(path, "--manifest", manifest)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
      assert_match(/conflicts with source declaration/, report.dig("errors", 0, "message"))
    end
  end

  def test_pure_and_nondeterministic_conflict_is_input_error
    Dir.mktmpdir do |dir|
      path = File.join(dir, "clock.rbv")
      File.write(path, <<~RUBY)
        # rubyvow: 1.2
        class Clock
          verified def self.call() -> String
            pure
            nondeterministic
            ensures result != nil
            Time.now
          end
        end
      RUBY
      code, report = invoke(path)
      assert_equal 2, code
      assert_equal "ERROR", report.fetch("status")
      assert_match(/CONTRADICTORY_PURE_EFFECT/, report.dig("errors", 0, "message"))
    end
  end
end
