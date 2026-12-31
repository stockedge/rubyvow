# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../lib/rubyvow/build"
require_relative "../lib/rubyvow/frontend/source"

class RubyVowBuildTest < Minitest::Test
  def test_marker_must_follow_shebang_and_magic_comments
    source = "#!/usr/bin/env ruby\n# frozen_string_literal: true\n# rubyvow: 1\nverified def self.call(x: Integer) -> Integer\n  ensures result == x\n  x\nend\n"
    result = RubyVow::Frontend::Source.new("sample.rbv", source).parse
    assert_empty result.errors
    assert_equal "call", result.methods.first.fetch(:name)
  end

  def test_unmarked_rbv_stays_ordinary_ruby_and_rejects_extension_syntax
    ruby = "class Sample\n  def self.call(x) = x + 1\nend\n"
    parsed = RubyVow::Frontend::Source.new("sample.rbv", ruby).parse
    assert_empty parsed.errors
    assert_empty parsed.methods

    extension = "class Sample\n  verified def self.call(x: Integer) -> Integer\n    ensures result == x\n    x\n  end\nend\n"
    rejected = RubyVow::Frontend::Source.new("sample.rbv", extension).parse
    assert_equal "RUBYVOW_VERSION_REQUIRED", rejected.errors.first.fetch(:code)
  end

  def test_unmarked_string_and_heredoc_text_do_not_activate_extension_syntax
    source = <<~'RUBY'
      class Sample
        TEXT = <<~TEXT
          verified def self.fake(x: Integer) -> Integer
          ensures result == x
        TEXT
        def self.call = TEXT
      end
    RUBY
    parsed = RubyVow::Frontend::Source.new("sample.rbv", source).parse
    assert_empty parsed.errors
    assert_empty parsed.methods
  end

  def test_build_erases_only_extension_tokens_and_writes_deterministic_line_map
    Dir.mktmpdir("rubyvow-build") do |root|
      input = File.join(root, "sample.rbv")
      output = File.join(root, "out")
      source = <<~'RBV'
        #!/usr/bin/env ruby
        # frozen_string_literal: true
        # rubyvow: 1
        class Sample
          verified def self.call(x: String) -> String
            ensures result == x
            body = <<~TEXT
              ensures this is string data
              end
            TEXT
            body
          end
        end
      RBV
      File.binwrite(input, source)
      report = RubyVow::Build.build(inputs: [input], output: output)
      generated = File.binread(File.join(output, "sample.rb"))
      assert_equal "BUILT", report.fetch(:status)
      assert_equal "#!/usr/bin/env ruby\n# frozen_string_literal: true\nclass Sample\n  def self.call(x:)\n    body = <<~TEXT\n      ensures this is string data\n      end\n    TEXT\n    body\n  end\nend\n", generated
      assert Prism.parse(generated).success?
      map = JSON.parse(File.read(File.join(output, "rubyvow-map.json")))
      assert_equal "sample.rb", map.dig("files", 0, "output")
      assert_equal Digest::SHA256.hexdigest(generated), map.dig("files", 0, "output_digest")
      assert_equal 4, map.dig("files", 0, "line_map", 2, "source_line")
      second = RubyVow::Build.erase(input, File.binread(input), "sample.rb").first
      assert_equal generated, second
      assert_raises(ArgumentError) { RubyVow::Build.build(inputs: [input], output: output) }
    end
  end

  def test_build_copies_ordinary_ruby_byte_for_byte_and_rejects_output_collision
    Dir.mktmpdir("rubyvow-build-ruby") do |root|
      input = File.join(root, "ordinary.rb")
      output = File.join(root, "out")
      bytes = "# frozen_string_literal: true\r\nclass Ordinary; def self.call = __FILE__; end\r\n".b
      File.binwrite(input, bytes)
      RubyVow::Build.build(inputs: [input], output: output)
      assert_equal bytes, File.binread(File.join(output, "ordinary.rb"))
      map = JSON.parse(File.read(File.join(output, "rubyvow-map.json")))
      assert_equal "FILE_LOCATION_CHANGED", map.dig("files", 0, "diagnostics", 0, "code")
    end
  end

  def test_build_rejects_duplicate_constants_across_inputs
    Dir.mktmpdir("rubyvow-build-duplicates") do |root|
      left = File.join(root, "left.rb")
      right = File.join(root, "right.rb")
      File.write(left, "class Shared; end\n")
      File.write(right, "class Shared; end\n")
      assert_raises(ArgumentError) do
        RubyVow::Build.build(inputs: [left, right], output: File.join(root, "out"))
      end
      refute File.exist?(File.join(root, "out"))
    end
  end

  def test_build_erases_verified_class_fields_invariants_and_method_contracts
    Dir.mktmpdir("rubyvow-build-class") do |root|
      input = File.join(root, "account.rbv")
      output = File.join(root, "out")
      source = "# rubyvow: 1.1\nverified class Account\n  @balance: Integer\n  invariant @balance >= 0\n  verified def withdraw(amount: Integer) -> Integer\n    requires amount > 0\n    modifies @balance\n    ensures result == old(@balance) - amount\n    @balance = @balance - amount\n    @balance\n  end\nend\n"
      File.write(input, source)
      RubyVow::Build.build(inputs: [input], output: output)
      generated = File.read(File.join(output, "account.rb"))
      assert_equal "class Account\n  def withdraw(amount:)\n    @balance = @balance - amount\n    @balance\n  end\nend\n", generated
      assert Prism.parse(generated).success?
    end
  end

  def test_marked_build_preserves_valid_ruby_command_calls_that_resemble_declarations
    source = "class Sample\n  type Foo = Integer\n  def self.call\n    invariant refresh_cache\n    record Point(1, 2)\n  end\nend\n"
    assert Prism.parse(source).success?, Prism.parse(source).errors.map(&:message).join("; ")
    Dir.mktmpdir("rubyvow-build-calls") do |root|
      input = File.join(root, "sample.rbv")
      output = File.join(root, "out")
      File.write(input, "# rubyvow: 1\n#{source}")
      RubyVow::Build.build(inputs: [input], output: output)
      generated = File.read(File.join(output, "sample.rb"))
      assert_equal source, generated
      assert Prism.parse(generated).success?
    end
  end
end
