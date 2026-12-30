# frozen_string_literal: true

require 'digest'
require 'json'
require 'optparse'
require_relative '../lib/rubyvow/soundness/protected_receipt'

options = {}
OptionParser.new do |parser|
  parser.banner = 'Usage: ruby tools/verify_t54_receipt.rb --receipt FILE (pins and public key come from protected RUBYVOW_T54_* environment)'
  parser.on('--receipt FILE') { |value| options[:receipt] = value }
end.parse!

unless ARGV.empty? && options[:receipt]
  warn 'a receipt file is required and unexpected arguments are forbidden'
  exit 2
end

begin
  trusted_root = File.realpath(File.expand_path('..', __dir__))
  configured_key = ENV.fetch('RUBYVOW_T54_PUBLIC_KEY_FILE')
  raise ArgumentError, 'T54 public key cannot be a symlink' if File.symlink?(configured_key)
  key_path = File.realpath(configured_key)
  raise ArgumentError, 'T54 public key must be stored outside this checkout' if key_path == trusted_root || key_path.start_with?(trusted_root + File::SEPARATOR)
  raise ArgumentError, 'T54 public key must be a regular file' unless File.file?(key_path) && !File.symlink?(key_path)
  receipt_bytes = File.binread(options.fetch(:receipt))
  key_bytes = File.binread(key_path)
  env_keys = {
    'receipt_sha256' => 'RUBYVOW_T54_RECEIPT_SHA256',
    'public_key_sha256' => 'RUBYVOW_T54_PUBLIC_KEY_SHA256',
    'trusted_commit' => 'RUBYVOW_T54_TRUSTED_COMMIT',
    'source_inventory_sha256' => 'RUBYVOW_T54_SOURCE_INVENTORY_SHA256',
    'candidate_commit' => 'RUBYVOW_T54_CANDIDATE_COMMIT',
    'candidate_inventory_sha256' => 'RUBYVOW_T54_CANDIDATE_INVENTORY_SHA256',
    'toolchain_sha256' => 'RUBYVOW_T54_TOOLCHAIN_SHA256'
  }
  expected = env_keys.to_h { |key, env_name| [key, ENV.fetch(env_name)] }
  result = RubyVow::Soundness::ProtectedReceipt.verify(
    envelope_bytes: receipt_bytes, public_key_bytes: key_bytes, expected: expected)
  puts JSON.pretty_generate(result)
  exit(result.fetch('valid') ? 0 : 4)
rescue StandardError => error
  warn JSON.generate('status' => 'REJECTED', 'reason_codes' => ['RECEIPT_IO_ERROR'],
    'error' => "#{error.class}: #{error.message}", 'protected_replay_complete' => false,
    'release_promotion' => false)
  exit 4
end
