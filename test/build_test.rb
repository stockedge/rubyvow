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

  def test_generated_location_diagnostic_uses_ruby_semantics_for_ordinary_files
    Dir.mktmpdir("rubyvow-build-location-ruby") do |root|
      input = File.join(root, "ordinary.rb")
      output = File.join(root, "out")
      source = <<~'RUBY'
        # __FILE__ and require_relative in comments are inert
        TEXT = "__FILE__ __dir__ require_relative 'fake'"
        def require_relative(path); path; end
        require_relative = :local
        def self.call
          [TEXT, self.require_relative(:local)]
        end
      RUBY
      File.write(input, source)
      RubyVow::Build.build(inputs: [input], output: output)
      map = JSON.parse(File.read(File.join(output, "rubyvow-map.json")))
      assert_empty map.dig("files", 0, "diagnostics")
      assert_equal source, File.read(File.join(output, "ordinary.rb"))
    end
  end

  def test_generated_location_diagnostic_finds_special_calls_in_both_build_modes
    Dir.mktmpdir("rubyvow-build-location-sensitive") do |root|
      [
        ["ordinary.rb", "# __FILE__ comment\nTEXT = %q{__dir__ require_relative}\nPATH = __dir__\n"],
        ["dialect.rbv", "# rubyvow: 1\nTEXT = %q{__FILE__ require_relative}\nPATH = require_relative(\"helper\")\n"]
      ].each do |name, source|
        input = File.join(root, name)
        output = File.join(root, "out-#{name}")
        File.write(input, source)
        RubyVow::Build.build(inputs: [input], output: output)
        map = JSON.parse(File.read(File.join(output, "rubyvow-map.json")))
        diagnostics = map.dig("files", 0, "diagnostics")
        assert_equal ["FILE_LOCATION_CHANGED"], diagnostics.map { |diagnostic| diagnostic.fetch("code") }, name
      end
    end
  end

  def test_line_number_diagnostic_tracks_erased_lines_without_changing_ordinary_ruby
    Dir.mktmpdir("rubyvow-build-line-number") do |root|
      ordinary = File.join(root, "ordinary.rb")
      ordinary_bytes = "class RubyVowLineNumberOrdinary; def self.call; __LINE__; end; end\r\n".b
      File.binwrite(ordinary, ordinary_bytes)
      ordinary_output = File.join(root, "ordinary-out")
      RubyVow::Build.build(inputs: [ordinary], output: ordinary_output)
      assert_equal ordinary_bytes, File.binread(File.join(ordinary_output, "ordinary.rb"))
      ordinary_map = JSON.parse(File.read(File.join(ordinary_output, "rubyvow-map.json")))
      assert_empty ordinary_map.dig("files", 0, "diagnostics")

      dialect = File.join(root, "line.rbv")
      File.write(dialect, <<~RUBY)
        # rubyvow: 1
        class RubyVowLineNumberDialect
          SOURCE_FILE = __FILE__
          SOURCE_DIR = __dir__
          verified def self.call() -> Integer
            ensures result > 0
            __LINE__
          end
        end
      RUBY
      dialect_output = File.join(root, "dialect-out")
      RubyVow::Build.build(inputs: [dialect], output: dialect_output)
      dialect_map = JSON.parse(File.read(File.join(dialect_output, "rubyvow-map.json")))
      assert_equal ["FILE_LOCATION_CHANGED", "LINE_NUMBER_CHANGED"],
                   dialect_map.dig("files", 0, "diagnostics").map { |entry| entry.fetch("code") }
      load File.join(dialect_output, "line.rb")
      assert_equal 5, RubyVowLineNumberDialect.call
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

  def test_marked_extensions_inside_heredocs_and_end_data_remain_opaque
    Dir.mktmpdir("rubyvow-build-lexical-boundaries") do |root|
      input = File.join(root, "lexical.rbv")
      output = File.join(root, "out")
      source = <<~'RBV'
        # rubyvow: 1
        RUBYVOW_LEXICAL_TEXT = "verified def self.string_decoy() -> Integer; __FILE__; invariant false"
        RUBYVOW_LEXICAL_REGEXP = /verified def self.regex_decoy|__dir__|record Fake\(/
        class RubyVowLexicalBoundarySample
          def self.message
            <<~TEXT
              __END__
              verified def self.fake() -> Integer
              invariant cache_is_valid
              type Fake = Integer
              __FILE__
            TEXT
          end
          verified def self.live() -> Integer
            ensures result == 7
            7
          end
        end
        __END__
        verified def self.after_data() -> Integer
          ensures result == 9
          9
        end
        __FILE__
      RBV
      File.binwrite(input, source)

      RubyVow::Build.build(inputs: [input], output: output)
      generated = File.binread(File.join(output, "lexical.rb"))
      assert_includes generated, "verified def self.fake() -> Integer"
      assert_includes generated, "invariant cache_is_valid"
      assert_includes generated, "type Fake = Integer"
      assert_includes generated, "__FILE__"
      assert_includes generated, "verified def self.after_data() -> Integer"
      refute_includes generated, "ensures result == 7"
      assert Prism.parse(generated).success?

      map = JSON.parse(File.read(File.join(output, "rubyvow-map.json")))
      assert_empty map.dig("files", 0, "diagnostics")
      load File.join(output, "lexical.rb")
      assert_match(/verified def self.fake/, RubyVowLexicalBoundarySample.message)
      assert_equal 7, RubyVowLexicalBoundarySample.live
    end
  end

  def test_frontend_ignores_declaration_shaped_heredoc_and_end_data
    source = <<~'RBV'
      # rubyvow: 1
      lexical_payload = <<~TEXT
        verified def self.fake() -> Integer
        ensures result == 1
        end
      TEXT
      class RubyVowFrontendLexicalBoundarySample
        verified def self.live() -> Integer
          ensures result == 2
          2
        end
      end
      __END__
      verified def self.dead() -> Integer
        ensures result == 3
        3
      end
    RBV

    result = RubyVow::Frontend::Source.new("lexical.rbv", source).parse
    assert_empty result.errors
    assert_equal ["RubyVowFrontendLexicalBoundarySample.live"], result.methods.map { |method| method.fetch(:target) }
  end

  def test_build_maps_multiple_files_deterministically_and_rejects_basename_collisions
    Dir.mktmpdir("rubyvow-build-multifile") do |root|
      first_dir = File.join(root, "first")
      second_dir = File.join(root, "second")
      Dir.mkdir(first_dir)
      Dir.mkdir(second_dir)
      first = File.join(first_dir, "alpha.rbv")
      second = File.join(second_dir, "beta.rb")
      File.binwrite(first, "# rubyvow: 1\nclass RubyVowMultiAlpha; def self.value; 4; end; end\n")
      beta = "class RubyVowMultiBeta; def self.value; RubyVowMultiAlpha.value + 3; end; end\n"
      File.binwrite(second, beta)
      out_a = File.join(root, "out-a")
      out_b = File.join(root, "out-b")

      RubyVow::Build.build(inputs: [first, second], output: out_a)
      RubyVow::Build.build(inputs: [second, first], output: out_b)
      assert_equal File.binread(File.join(out_a, "alpha.rb")), File.binread(File.join(out_b, "alpha.rb"))
      assert_equal beta, File.binread(File.join(out_a, "beta.rb"))
      map_a = JSON.parse(File.read(File.join(out_a, "rubyvow-map.json")))
      map_b = JSON.parse(File.read(File.join(out_b, "rubyvow-map.json")))
      assert_equal map_a, map_b
      assert_equal ["alpha.rb", "beta.rb"], map_a.fetch("files").map { |entry| entry.fetch("output") }
      assert_equal map_a.dig("files", 0, "source_digest"), Digest::SHA256.file(first).hexdigest
      assert_equal map_a.dig("files", 1, "source_digest"), Digest::SHA256.file(second).hexdigest

      load File.join(out_a, "alpha.rb")
      load File.join(out_a, "beta.rb")
      assert_equal 7, RubyVowMultiBeta.value

      collision = File.join(second_dir, "alpha.rb")
      File.write(collision, "class RubyVowCollision; end\n")
      error = assert_raises(ArgumentError) do
        RubyVow::Build.build(inputs: [first, collision], output: File.join(root, "collision-out"))
      end
      assert_match(/paths collide/, error.message)
    end
  end

  def test_build_rejects_case_insensitive_output_collisions_and_qualified_constant_duplicates
    Dir.mktmpdir("rubyvow-build-case-collision") do |root|
      left_dir = File.join(root, "left")
      right_dir = File.join(root, "right")
      Dir.mkdir(left_dir)
      Dir.mkdir(right_dir)
      left = File.join(left_dir, "Shared.rbv")
      right = File.join(right_dir, "shared.rb")
      File.write(left, "# rubyvow: 1\nclass RubyVowCaseCollision; end\n")
      File.write(right, "class RubyVowOther; end\n")
      error = assert_raises(ArgumentError) do
        RubyVow::Build.build(inputs: [left, right], output: File.join(root, "case-out"))
      end
      assert_match(/paths collide/, error.message)
      refute File.exist?(File.join(root, "case-out"))

      first = File.join(left_dir, "first.rb")
      second = File.join(right_dir, "second.rb")
      File.write(first, "module RubyVowNamespaceCollision; class Entry; end; end\n")
      File.write(second, "class RubyVowNamespaceCollision::Entry; end\n")
      error = assert_raises(ArgumentError) do
        RubyVow::Build.build(inputs: [first, second], output: File.join(root, "constant-out"))
      end
      assert_match(/constant RubyVowNamespaceCollision::Entry/, error.message)
      refute File.exist?(File.join(root, "constant-out"))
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
