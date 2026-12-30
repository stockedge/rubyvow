# frozen_string_literal: true

require 'digest'
require 'json'
require 'open3'
require 'timeout'
require 'prism'

require_relative 'frontend/source'
require_relative 'ir/expression'
require_relative 'verification/z3'
require_relative 'verification/process_runner'
require_relative 'verification/lean'
require_relative 'verification/checker'
require_relative 'verification/termination'

module RubyVow
  # The first independently replayable checker. It deliberately reports only
  # claims for which both the source and contract can be translated completely.
  module Core
    VERSION = '0.1.0'.freeze
    module_function

    def check(path, source_path: nil)
      source = File.binread(path)
      input = Frontend::Source.new(path, source, source_path: source_path).parse
      digest = Digest::SHA256.hexdigest(source)
      obligations = []
      errors = input.errors.map { |e| error(e[:code], e[:message], e[:line], e[:column]).merge(file: File.expand_path(path)) }
      input.methods.each do |method|
        next unless method[:mode] == 'verified' || method[:mode] == 'total'
        result = Verification::Checker.new(method, digest, path).run
        obligations.concat(result[:obligations])
        errors.concat(result[:errors])
      end
      if input.methods.none? { |m| %w[verified total].include?(m[:mode]) }
        errors << error('NO_VERIFIED_TARGET', 'No verified or total method was found', nil, nil)
      end
      status = if obligations.any? { |o| o[:status] == 'REFUTED' }
                 'REFUTED'
               elsif errors.any? { |e| %w[NO_VERIFIED_TARGET DUPLICATE_TARGET ORPHAN_ANNOTATION UNKNOWN_CLAUSE INVALID_UTF8 RUBY_SYNTAX SOURCE_NOT_FOUND TARGET_NOT_FOUND INVALID_SIDECAR CONTRADICTORY_PRECONDITION NO_NORMAL_EXIT].include?(e[:code]) }
                 'ERROR'
               elsif errors.any? || obligations.empty?
                 'UNKNOWN'
               elsif obligations.all? { |o| o[:status] == 'PROVED' }
                 'PROVED'
               elsif obligations.all? { |o| o[:status] == 'SMT_VALID' }
                 'SMT_VALID'
               else
                 'UNKNOWN'
               end
      {
        schema: 3, run_id: Digest::SHA256.hexdigest("#{path}\0#{digest}\0#{VERSION}")[0, 24],
        target: input.methods.map { |m| m[:target] }, policy_digest: digest,
        input_manifest: [{ path: File.expand_path(path), digest: digest }],
        expected_keys: obligations.map { |o| o[:id] }, checked_keys: obligations.select { |o| o[:status] != 'UNKNOWN' }.map { |o| o[:id] },
        obligations: obligations, status: status, errors: errors,
        independent_checker: false, complete: false,
        reason_codes: errors.map { |e| e[:code] }.uniq,
        environment_digest: Digest::SHA256.hexdigest("ruby=#{RUBY_VERSION};prism=#{Prism::VERSION}"),
        checker_digest: Digest::SHA256.hexdigest(VERSION), tcb: ['Prism parser', 'RubyVow source lowering', 'Z3 executable', 'Lean kernel', 'CRuby parser correspondence'],
        replay_result: 'not_applicable'
      }
    rescue Errno::ENOENT => e
      { schema: 3, target: [], obligations: [], status: 'UNKNOWN', errors: [error('INPUT_NOT_FOUND', e.message, nil, nil)], reason_codes: ['INPUT_NOT_FOUND'] }
    rescue StandardError => e
      { schema: 3, target: [], obligations: [], status: 'UNKNOWN', errors: [error('CHECKER_ERROR', "#{e.class}: #{e.message}", nil, nil)], reason_codes: ['CHECKER_ERROR'] }
    end

    def error(code, message, line, column)
      { code: code, message: message, line: line, column: column }
    end
  end
end
