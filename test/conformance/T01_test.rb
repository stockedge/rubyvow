# frozen_string_literal: true

require 'minitest/autorun'
require 'json'
require 'set'
require 'tmpdir'
require 'digest'
require 'open3'
require 'rbconfig'
require_relative '../../lib/rubyvow/ir/expression'

class RubyVowT01PassThroughTest < Minitest::Test
  def test_ordinary_ruby_behavior_and_file_are_unchanged_after_loading_gem
    Dir.mktmpdir('rubyvow-t01') do |dir|
      source_path = File.join(dir, 'ordinary.rb')
      source = File.binread(File.expand_path('fixtures/T01_ordinary.rb', __dir__))
      File.binwrite(source_path, source)
      before_digest = Digest::SHA256.file(source_path).hexdigest
      baseline_path = File.join(dir, 'baseline.side')
      loaded_path = File.join(dir, 'loaded.side')
      baseline = run_fixture(source_path, baseline_path, with_gem: false)
      loaded = run_fixture(source_path, loaded_path, with_gem: true)
      assert_equal before_digest, Digest::SHA256.file(source_path).hexdigest, 'gem loading must not edit user source'
      assert_equal source, File.binread(source_path), 'the exact source bytes must remain unchanged'
      assert_equal baseline.fetch(:stdout), loaded.fetch(:stdout), 'stdout and caught exception must match'
      assert_equal baseline.fetch(:stderr), loaded.fetch(:stderr)
      assert_equal baseline.fetch(:status), loaded.fetch(:status)
      assert_equal File.binread(baseline_path), File.binread(loaded_path), 'observed side effects must match'
      assert_equal 0, baseline.fetch(:status).exitstatus
      assert_equal "7:needs:8:2:RuntimeError\n", baseline.fetch(:stdout), 'ordinary needs method call and rescued exception remain observable'
      assert_equal "7:needs:8:64", File.binread(baseline_path), 'ordinary needs call has the expected side effect'
    end
  end

  private

  def run_fixture(source_path, side_path, with_gem:)
    env = { 'RUBYVOW_T01_SIDE_EFFECT' => side_path }
    argv = [RbConfig.ruby]
    argv.concat(['-I', File.expand_path('../../lib', __dir__), '-r', 'rubyvow']) if with_gem
    argv << source_path
    stdout, stderr, status = Open3.capture3(env, *argv)
    { stdout: stdout, stderr: stderr, status: status }
  end
end

class T01StructuralDifferentialTest < Minitest::Test
  SEEDS = [0x52_56_31, 0x52_56_32, 0x52_56_33].freeze
  TARGET = 1_000

  def test_fixed_seed_expressions_match_independent_cruby
    SEEDS.each do |seed|
      rng = Random.new(seed)
      generated = Set.new
      counts = { seed: seed, attempts: 0, distinct: 0, duplicates: 0, discarded: 0,
                 nonexecutable: 0, normal_matches: 0, exception_matches: 0, mismatches: 0 }
      while generated.length < TARGET
        counts[:attempts] += 1
        source = expression(rng, 3)
        if generated.include?(source)
          counts[:duplicates] += 1
          next
        end
        generated << source
        compare(source, rng, counts)
      end
      counts[:distinct] = generated.length
      ['1 / 0', 'a = 3', 'a.unknown_call', '/regex/'].each do |unsupported|
        begin
          RubyVow::IR::Expression.new(unsupported)
        rescue RubyVow::IR::ParseError
          counts[:nonexecutable] += 1
          counts[:discarded] += 1
        end
      end
      puts "T01_DIFF #{JSON.generate(counts)}"
      assert_operator counts[:distinct], :>=, TARGET
      assert_operator counts[:duplicates], :>=, 0
      assert_equal 4, counts[:nonexecutable]
      assert_operator counts[:discarded], :>=, counts[:nonexecutable]
      assert_operator counts[:normal_matches] + counts[:exception_matches], :>=, TARGET
      assert_operator counts[:normal_matches], :>=, 100
      assert_operator counts[:exception_matches], :>=, 100
      assert_equal 0, counts[:mismatches]
    end
  end

  private

  def expression(rng, depth)
    atoms = ['a', 'b', rng.rand(-9..9).to_s, 'true', 'false', 'nil']
    return atoms.sample(random: rng) if depth.zero? || rng.rand < 0.24

    case rng.rand(5)
    when 0
      "(-#{expression(rng, depth - 1)})"
    when 1
      "(!#{expression(rng, depth - 1)})"
    else
      op = %w[+ - * == != < <= > >= && ||].sample(random: rng)
      "(#{expression(rng, depth - 1)} #{op} #{expression(rng, depth - 1)})"
    end
  end

  def compare(source, rng, counts)
    env = { 'a' => rng.rand(-7..7), 'b' => rng.rand(-7..7) }
    ir = RubyVow::IR::Expression.new(source)
    ir_result = capture { ir.evaluate(env) }
    a, b = env.values_at('a', 'b')
    cruby_result = capture { eval(source, binding, "T01/#{counts[:seed]}", 1) }
    if ir_result.first == cruby_result.first && ir_result.first == :value && ir_result.last == cruby_result.last
      counts[:normal_matches] += 1
    elsif ir_result == cruby_result && ir_result.first == :exception
      counts[:exception_matches] += 1
    else
      counts[:mismatches] += 1
      flunk "seed=#{counts[:seed]} source=#{source.inspect} env=#{env.inspect} ir=#{ir_result.inspect} cruby=#{cruby_result.inspect}"
    end
  rescue RubyVow::IR::ParseError
    counts[:nonexecutable] += 1
    counts[:discarded] += 1
  end

  def capture
    [:value, yield]
  rescue StandardError => error
    [:exception, error.class.name]
  end
end
