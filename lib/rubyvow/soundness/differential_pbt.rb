# frozen_string_literal: true

require 'digest'
require 'json'
require 'open3'
require 'prism'
require 'rbconfig'
require_relative '../ir/expression'

module RubyVow
  module Soundness
    # Finite test harness comparing a generated source expression in CRuby
    # against a separately parsed/evaluated RubyVow IR candidate.
    module DifferentialPBT
      VERSION = '1'.freeze
      RUBY_RUNNER = <<~'RUBY'.freeze
        require 'json'
        rows = JSON.parse(STDIN.read)
        rows.each do |row|
          begin
            x = row.fetch('x')
            y = row.fetch('y')
            value = eval(row.fetch('source_expression'), binding, '(generated differential case)', 1)
            puts JSON.generate({ 'ok' => true, 'value' => value })
          rescue StandardError => error
            puts JSON.generate({ 'ok' => false, 'error' => error.class.name })
          end
        end
      RUBY

      module_function

      def run(seed:, runs: 1_000)
        raise ArgumentError, 'seed must be an integer' unless seed.is_a?(Integer)
        raise ArgumentError, 'runs must be an integer from 1 to 100000' unless runs.is_a?(Integer) && runs.between?(1, 100_000)
        random = Random.new(seed)
        samples = Array.new(runs) do
          source_expression = emit(generate_boolean(random, 3))
          { 'source_expression' => source_expression, 'candidate_expression' => source_expression,
            'x' => random.rand(-1_000_000..1_000_000), 'y' => random.rand(-1_000_000..1_000_000) }
        end
        2.times do |batch|
          runs.times do |index|
            expression = case (index + batch * runs) % 4
                         when 0 then '(true && (nil + y))'
                         when 1 then '(false || (nil + y))'
                         when 2 then '(false && (nil + y))'
                         else '(true || (nil + y))'
                         end
            samples << { 'source_expression' => expression, 'candidate_expression' => expression,
              'x' => 0, 'y' => random.rand(-1_000_000..1_000_000) }
          end
        end
        report = compare_samples(seed: seed, samples: samples)
        report['mode'] = 'seeded'
        report['seeded_runs'] = runs
        report['evidence_digest'] = evidence_digest(report.reject { |key, _| key == 'evidence_digest' })
        report
      end

      def compare_samples(seed:, samples:)
        raise ArgumentError, 'samples must be a nonempty array' unless samples.is_a?(Array) && !samples.empty?
        normalized = samples.map { |item| normalize_sample(item) }
        source_results = execute_cruby(normalized)
        candidate_results = normalized.map do |item|
          value = IR::Expression.new(item.fetch('candidate_expression')).evaluate('x' => item.fetch('x'), 'y' => item.fetch('y'))
          { 'ok' => true, 'value' => value }
        rescue StandardError => error
          { 'ok' => false, 'error' => error.class.name }
        end
        generated = normalized.length
        duplicate_count = generated - normalized.map { |item| Digest::SHA256.hexdigest(JSON.generate(item)) }.uniq.length
        cases = normalized.each_with_index.map do |item, index|
          native = source_results.fetch(index)
          candidate = candidate_results.fetch(index)
          executable = [true, false].include?(native['ok']) && [true, false].include?(candidate['ok'])
          matches = executable && outcomes_equal?(native, candidate)
          { 'sample' => item, 'cruby' => native, 'candidate' => candidate,
            'executable' => executable,
            'matches' => !!matches,
            'mismatch' => executable && !matches,
            'false_success' => executable && native['ok'] == true && candidate['ok'] == true &&
              native['value'] == false && candidate['value'] == true }
        end
        mismatch = cases.find { |item| item.fetch('false_success') } || cases.find { |item| item.fetch('mismatch') }
        shrunk = mismatch && shrink_case(mismatch.fetch('sample'))
        false_success = mismatch && shrunk && shrunk.dig('cruby', 'ok') == true &&
          shrunk.dig('candidate', 'ok') == true && shrunk.dig('cruby', 'value') == false &&
          shrunk.dig('candidate', 'value') == true
        report = {
          'schema' => 1, 'runner' => 'rubyvow_cruby_ir_differential', 'runner_version' => VERSION,
          'mode' => 'explicit_cases',
          'status' => mismatch ? (false_success ? 'FALSE_SUCCESS_FOUND' : 'DIFFERENTIAL_MISMATCH') : 'MATCHED',
          'assurance' => 'finite_cruby_differential_test', 'complete' => false,
          'seed' => seed, 'cruby_executable' => RbConfig.ruby,
          'cruby_version' => RbConfig::CONFIG.fetch('ruby_version'),
          'search_limit' => generated, 'generated' => generated,
          'executed' => cases.count { |item| item.fetch('executable') }, 'duplicates' => duplicate_count,
          'discarded' => 0, 'unexecutable' => cases.count { |item| !item.fetch('executable') },
          'normal_matches' => cases.count { |item| item.dig('cruby', 'ok') == true && item.fetch('matches') },
          'exception_matches' => cases.count { |item| item.dig('cruby', 'ok') == false && item.fetch('matches') },
          'exception_class_matches' => cases.select { |item| item.dig('cruby', 'ok') == false && item.fetch('matches') }
            .group_by { |item| item.dig('cruby', 'error') }.transform_values(&:length).sort.to_h,
          'exception_class_mismatches' => cases.select { |item| item.fetch('mismatch') && item.dig('cruby', 'ok') == false }
            .map { |item| { 'source_class' => item.dig('cruby', 'error'), 'candidate_class' => item.dig('candidate', 'error') } },
          'short_circuit_skipped_exception_matches' => cases.count do |item|
            item.fetch('matches') && item.dig('cruby', 'ok') == true && item.dig('sample', 'source_expression').include?('nil + y')
          end,
          'mismatch_count' => cases.count { |item| item.fetch('mismatch') },
          'false_success_count' => cases.count { |item| item.fetch('false_success') },
          'false_success' => false_success ? {
            'source_expression' => shrunk.dig('sample', 'source_expression'),
            'candidate_expression' => shrunk.dig('sample', 'candidate_expression'),
            'original_input' => { 'x' => mismatch.dig('sample', 'x'), 'y' => mismatch.dig('sample', 'y') },
            'input' => { 'x' => shrunk.dig('sample', 'x'), 'y' => shrunk.dig('sample', 'y') },
            'cruby_value' => shrunk.dig('cruby', 'value'), 'candidate_value' => shrunk.dig('candidate', 'value'),
            'shrink_steps' => shrunk.fetch('shrink_steps'), 'reproduced' => true
          } : nil,
          'first_mismatch' => mismatch && mismatch,
          'samples' => normalized,
          'reason_codes' => mismatch ? [false_success ? 'DIFFERENTIAL_FALSE_SUCCESS' : 'DIFFERENTIAL_MISMATCH'] : ['FINITE_SAMPLES_MATCHED']
        }
        report['evidence_digest'] = evidence_digest(report)
        report
      end

      def replay(report)
        raise ArgumentError, 'differential report must be an object' unless report.is_a?(Hash)
        raise ArgumentError, 'unsupported differential report schema' unless report['schema'] == 1 && report['runner'] == 'rubyvow_cruby_ir_differential' && report['runner_version'] == VERSION
        raise ArgumentError, 'finite differential evidence cannot be complete' unless report['complete'] == false
        raise ArgumentError, 'differential evidence digest mismatch' unless report['evidence_digest'] == evidence_digest(report.reject { |key, _| key == 'evidence_digest' })
        expected = case report['mode']
                   when 'seeded'
                     run(seed: report.fetch('seed'), runs: report.fetch('seeded_runs'))
                   when 'explicit_cases'
                     compare_samples(seed: report.fetch('seed'), samples: report.fetch('samples'))
                   else
                     raise ArgumentError, 'unsupported differential report mode'
                   end
        raise ArgumentError, 'differential replay differs from recorded counts or status' unless
          expected['evidence_digest'] == report['evidence_digest']
        if expected['false_success']
          return { 'status' => 'FALSE_SUCCESS_REPLAYED', 'reproduced' => true,
            'assurance' => 'finite_cruby_differential_replay', 'complete' => false,
            'input' => expected.dig('false_success', 'input'), 'reason_codes' => ['DIFFERENTIAL_FALSE_SUCCESS_REPLAYED'] }
        end
        { 'status' => 'MATCHED_REPLAYED', 'reproduced' => true, 'assurance' => 'finite_cruby_differential_replay',
          'complete' => false, 'reason_codes' => ['DIFFERENTIAL_RUN_REPLAYED'] }
      end

      def generate_boolean(random, depth)
        return { :bool => random.rand(2).zero? } if depth <= 0 || random.rand(4).zero?
        case random.rand(4)
        when 0
          { :not => generate_boolean(random, depth - 1) }
        when 1
          { :binary => [%w[&& ||].sample(random: random), generate_boolean(random, depth - 1), generate_boolean(random, depth - 1)] }
        else
          { :binary => [%w[== != < <= > >=].sample(random: random), generate_integer(random, depth - 1), generate_integer(random, depth - 1)] }
        end
      end

      def generate_integer(random, depth)
        return { :leaf => [%w[x y].sample(random: random), random.rand(-30..30)].sample(random: random) } if depth <= 0 || random.rand(4).zero?
        case random.rand(3)
        when 0 then { :neg => generate_integer(random, depth - 1) }
        else { :binary => [%w[+ - *].sample(random: random), generate_integer(random, depth - 1), generate_integer(random, depth - 1)] }
        end
      end

      def emit(node)
        if node.key?(:bool)
          node.fetch(:bool) ? 'true' : 'false'
        elsif node.key?(:leaf)
          node.fetch(:leaf).to_s
        elsif node.key?(:not)
          "(!#{emit(node.fetch(:not))})"
        elsif node.key?(:neg)
          "(-#{emit(node.fetch(:neg))})"
        else
          operator, left, right = node.fetch(:binary)
          "(#{emit(left)} #{operator} #{emit(right)})"
        end
      end

      def normalize_sample(sample)
        raise ArgumentError, 'sample must be an object' unless sample.is_a?(Hash)
        raw_keys = sample.keys.map(&:to_s)
        raise ArgumentError, 'sample has duplicate normalized fields' unless raw_keys.uniq.length == sample.length
        item = sample.transform_keys(&:to_s)
        raise ArgumentError, 'sample has unexpected fields' unless item.keys.sort == %w[candidate_expression source_expression x y]
        %w[source_expression candidate_expression].each do |field|
          raise ArgumentError, "#{field} must be a string" unless item[field].is_a?(String)
          item[field] = safe_expression(item[field])
        end
        %w[x y].each do |field|
          value = item[field]
          valid = value.is_a?(Integer) || value == true || value == false || value.nil? ||
            (value.is_a?(String) && value.bytesize <= 64)
          raise ArgumentError, "#{field} has an unsupported runtime value" unless valid
        end
        item
      end

      def safe_expression(source)
        parsed_ir = IR::Expression.new(source)
        canonical = emit_safe_ir(parsed_ir.tree)
        parsed_ruby = Prism.parse(canonical)
        unless parsed_ruby.success? && parsed_ruby.value.statements&.body&.length == 1
          raise ArgumentError, 'generated expression is outside the CRuby closed grammar'
        end
        canonical
      rescue IR::ParseError => error
        raise ArgumentError, "expression is outside the RubyVow grammar: #{error.message}"
      end

      def emit_safe_ir(node)
        case node[0]
        when :integer then Integer(node[1]).to_s
        when :nil then 'nil'
        when :var
          name = node[1].to_s
          raise ArgumentError, "variable outside differential environment: #{name}" unless %w[x y true false].include?(name)
          name
        when :unary
          operator = node[1].to_s
          raise ArgumentError, 'unsupported differential unary operator' unless %w[! -].include?(operator)
          "(#{operator}#{emit_safe_ir(node[2])})"
        when :binary
          operator = node[1].to_s
          raise ArgumentError, 'unsupported differential binary operator' unless %w[&& || == != < <= > >= + - *].include?(operator)
          "(#{emit_safe_ir(node[2])} #{operator} #{emit_safe_ir(node[3])})"
        else
          raise ArgumentError, 'unsupported differential expression node'
        end
      end

      def execute_cruby(samples)
        input = JSON.generate(samples.map { |item| { 'source_expression' => item.fetch('source_expression'), 'x' => item.fetch('x'), 'y' => item.fetch('y') } })
        output, error, status = Open3.capture3(RbConfig.ruby, '-e', RUBY_RUNNER, stdin_data: input)
        raise "CRuby differential runner failed: #{error}" unless status.success?
        rows = output.lines.map { |line| JSON.parse(line) }
        raise 'CRuby differential result count mismatch' unless rows.length == samples.length
        rows
      end

      def shrink_case(sample)
        current = normalize_sample(sample)
        source = IR::Expression.new(current.fetch('source_expression'))
        candidate = IR::Expression.new(current.fetch('candidate_expression'))
        current_results = evaluate_pair(source, candidate, current)
        return nil if outcomes_equal?(current_results.fetch('cruby'), current_results.fetch('candidate'))
        original_source_outcome = outcome_signature(current_results.fetch('cruby'))
        original_candidate_outcome = outcome_signature(current_results.fetch('candidate'))
        steps = 0
        loop do
          changed = false
          %w[x y].each do |name|
            value = current.fetch(name)
            shrink_values(value).each do |smaller|
              proposed = current.merge(name => smaller)
              result = evaluate_pair(source, candidate, proposed)
              next unless outcome_signature(result.fetch('cruby')) == original_source_outcome &&
                outcome_signature(result.fetch('candidate')) == original_candidate_outcome
              current = proposed
              current_results = result
              steps += 1
              changed = true
              break
            end
          end
          break unless changed
        end
        { 'sample' => current, 'cruby' => current_results.fetch('cruby'),
          'candidate' => current_results.fetch('candidate'), 'shrink_steps' => steps }
      end

      def shrink_values(value)
        return [] if value.zero?
        sign = value.negative? ? -1 : 1
        [0, sign, sign * (value.abs / 2)].uniq.select { |candidate| candidate.abs < value.abs }
      end

      def evaluate_pair(source, candidate, sample)
        native = execute_cruby([sample]).first
        begin
          result = candidate.evaluate('x' => sample.fetch('x'), 'y' => sample.fetch('y'))
          candidate_result = { 'ok' => true, 'value' => result }
        rescue StandardError => error
          candidate_result = { 'ok' => false, 'error' => error.class.name }
        end
        { 'cruby' => native, 'candidate' => candidate_result }
      rescue StandardError => error
        { 'cruby' => native || { 'ok' => false, 'error' => error.class.name },
          'candidate' => { 'ok' => false, 'error' => error.class.name } }
      end

      def outcomes_equal?(left, right)
        return false unless left.is_a?(Hash) && right.is_a?(Hash) && left['ok'] == right['ok']
        left['ok'] == true ? left['value'] == right['value'] : left['error'] == right['error']
      end

      def outcome_signature(outcome)
        outcome['ok'] == true ? [:value, outcome['value']] : [:exception, outcome['error']]
      end

      def evidence_digest(report)
        Digest::SHA256.hexdigest(JSON.generate(report.sort.to_h))
      end
    end
  end
end
