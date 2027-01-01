# frozen_string_literal: true

require "pathname"
require "rbconfig"

if RbConfig::CONFIG["host_os"].match?(/mswin|mingw|cygwin/i)
  require "fiddle/import"
  module RubyVowInitWindowsAttributes
    extend Fiddle::Importer
    dlload "kernel32.dll"
    extern "unsigned long GetFileAttributesW(void*)"
  end
end

module RubyVow
  # Creates a small source example that can be passed directly to `check`.
  module Initializer
    EXAMPLE_NAME = "rubyvow_example.rbv"
    EXAMPLE = <<~'RUBY'
      # rubyvow: 1
      class AccountMath
        verified def self.withdraw(balance: Integer, amount: Integer) -> Integer
          pure
          requires balance >= 0 && amount > 0 && amount <= balance
          ensures result == balance - amount
          ensures result >= 0
          balance - amount
        end
      end
    RUBY

    def self.create(directory)
      root = File.expand_path(directory)
      raise ArgumentError, "init destination must be an existing directory" unless File.directory?(root)
      # Reject links in every existing component, including junctions exposed
      # by Ruby as symlinks or Windows reparse points, so a parent cannot
      # redirect the write elsewhere.
      Pathname.new(root).ascend do |component|
        if File.symlink?(component) || windows_reparse_point?(component)
          raise ArgumentError, "init destination cannot contain symlinks or junctions"
        end
      end

      path = File.join(root, EXAMPLE_NAME)
      flags = File::WRONLY | File::CREAT | File::EXCL
      File.open(path, flags, 0o644) { |file| file.binmode; file.write(EXAMPLE.b) }
      path
    rescue Errno::EEXIST
      raise ArgumentError, "#{EXAMPLE_NAME} already exists; init will not overwrite files"
    end

    def self.windows_reparse_point?(path)
      return false unless RbConfig::CONFIG["host_os"].match?(/mswin|mingw|cygwin/i)

      utf16_path = path.to_s.encode(Encoding::UTF_16LE) + "\0".encode(Encoding::UTF_16LE)
      attributes = RubyVowInitWindowsAttributes.GetFileAttributesW(utf16_path)
      attributes != 0xffff_ffff && (attributes & 0x400) != 0
    end
    private_class_method :windows_reparse_point?
  end
end
