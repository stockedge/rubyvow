# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "stringio"
require_relative "../lib/rubyvow/build"
require_relative "../lib/rubyvow/frontend/source"
require_relative "../lib/rubyvow/cli"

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
      bytes = "# frozen_string_literal: true\r\nclass RubyVowOrdinaryImplement; def self.implement = :ok; def self.call = implement; def self.path = __FILE__; end\r\n".b
      File.binwrite(input, bytes)
      RubyVow::Build.build(inputs: [input], output: output)
      assert_equal bytes, File.binread(File.join(output, "ordinary.rb"))
      map = JSON.parse(File.read(File.join(output, "rubyvow-map.json")))
      assert_equal "FILE_LOCATION_CHANGED", map.dig("files", 0, "diagnostics", 0, "code")
      load File.join(output, "ordinary.rb")
      assert_equal :ok, RubyVowOrdinaryImplement.call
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

  def test_marked_executable_build_rejects_a_bare_implement_hole
    Dir.mktmpdir("rubyvow-build-implement") do |root|
      input = File.join(root, "sample.rbv")
      output = File.join(root, "out")
      File.write(input, <<~RBV)
        # rubyvow: 1
        class ImplementHoleSample
          verified def self.call() -> Integer
            ensures result == 1
            implement
          end
        end
      RBV

      error = assert_raises(ArgumentError) { RubyVow::Build.build(inputs: [input], output: output) }
      assert_match(/IMPLEMENT_HOLE/, error.message)
      refute File.exist?(output)
    end
  end

  def test_unmarked_ruby_and_marked_lexical_decoys_keep_their_runtime_behavior
    Dir.mktmpdir("rubyvow-build-implement-decoys") do |root|
      marked = File.join(root, "marked.rbv")
      marked_output = File.join(root, "marked-out")
      marked_source = <<~RBV
        # rubyvow: 1
        # implement in a comment is inert
        class RubyVowBuildLexicalDecoySample
          def self.implement
            :ordinary_method
          end
          def self.message
            "implement"
          end
          def self.call
            self.implement
          end
          def self.longer_name
            implementation
          end
        end
      RBV
      File.write(marked, marked_source)
      RubyVow::Build.build(inputs: [marked], output: marked_output)
      generated = File.read(File.join(marked_output, "marked.rb"))
      assert_includes generated, '"implement"'
      assert_includes generated, 'def self.implement'
      load File.join(marked_output, "marked.rb")
      assert_equal :ordinary_method, RubyVowBuildLexicalDecoySample.call
      assert_equal "implement", RubyVowBuildLexicalDecoySample.message

      unmarked = File.join(root, "unmarked.rbv")
      unmarked_output = File.join(root, "unmarked-out")
      unmarked_source = <<~RUBY
        class RubyVowUnmarkedImplementSample
          def self.implement
            :ordinary_method
          end
          def self.call
            implement
          end
        end
      RUBY
      File.write(unmarked, unmarked_source)
      RubyVow::Build.build(inputs: [unmarked], output: unmarked_output)
      assert_equal unmarked_source, File.read(File.join(unmarked_output, "unmarked.rb"))
      load File.join(unmarked_output, "unmarked.rb")
      assert_equal :ordinary_method, RubyVowUnmarkedImplementSample.call
    end
  end

  def test_verified_build_rejects_a_marked_implement_hole_before_publication
    Dir.mktmpdir("rubyvow-verified-build-implement", Dir.pwd) do |root|
      source_path = File.join(root, "hole.rbv")
      source = "# rubyvow: 1\nclass VerifiedImplementHole\n  verified def self.call() -> Integer\n    ensures result == 1\n    implement\n  end\nend\n"
      File.binwrite(source_path, source)
      relative = Pathname.new(source_path).relative_path_from(Pathname.new(Dir.pwd)).to_s
      evidence_path = File.join(root, "evidence.json")
      manifest_path = File.join(root, "manifest.json")
      output_path = File.join(root, "verified-output")
      File.write(evidence_path, JSON.generate({ "status" => "PROVED" }))
      File.write(manifest_path, JSON.generate({
        "source_manifest" => [{ "path" => relative, "digest" => Digest::SHA256.file(source_path).hexdigest }],
        "generated_artifacts" => []
      }))

      created_closure = false
      unless RubyVow.const_defined?(:DependencyClosure, false)
        RubyVow.const_set(:DependencyClosure, Module.new)
        created_closure = true
      end
      closure = RubyVow::DependencyClosure
      original = closure.method(:check) if closure.respond_to?(:check)
      closure.define_singleton_method(:check) do |report:, manifest:|
        { "status" => "VALID", "valid" => true, "generated_artifacts" => [] }
      end
      prior_stdout = $stdout
      capture = StringIO.new
      $stdout = capture
      exit_code = RubyVow::CLI.build_verified(verified: true, evidence: evidence_path,
                                               manifest: manifest_path, output: output_path, format: "json")
      $stdout = prior_stdout
      payload = JSON.parse(capture.string)
      assert_equal 2, exit_code
      assert_equal "ERROR", payload.fetch("status")
      assert_match(/IMPLEMENT_HOLE/, payload.dig("errors", 0, "message"))
      refute File.exist?(output_path)
    ensure
      $stdout = prior_stdout if prior_stdout
      if original
        closure.define_singleton_method(:check, original)
      elsif closure&.singleton_class&.method_defined?(:check)
        closure.singleton_class.send(:remove_method, :check)
      end
      RubyVow.send(:remove_const, :DependencyClosure) if created_closure && RubyVow.const_defined?(:DependencyClosure, false)
    end
  end
end
