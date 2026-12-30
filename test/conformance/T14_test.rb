# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "prism"
require_relative "../../lib/rubyvow/analysis/source_effects"

class T14Test < Minitest::Test
  def test_native_gem_and_c_extension_execute_normally_but_are_not_silently_verified
    prism_tree = Prism.parse("1 + 1")
    assert prism_tree.success?
    assert_equal Digest::SHA256.hexdigest("rubyvow"), Digest::SHA256.hexdigest("rubyvow")

    prism_source = <<~RUBY
      class NativeBoundary
        def parse(source)
          Prism.parse(source)
        end
      end
    RUBY
    prism_result = RubyVow::Analysis::SourceEffects.analyze(
      prism_source, target: "NativeBoundary#parse", declared_effects: { reads: [], writes: [] },
      external_effects: {}
    )
    assert_equal "UNKNOWN", prism_result.fetch("status")
    assert_equal "Prism.parse", prism_result.dig("unresolved_calls", 0, "call")

    digest_source = <<~RUBY
      class NativeDigest
        def hash(value)
          Digest::SHA256.hexdigest(value)
        end
      end
    RUBY
    digest_result = RubyVow::Analysis::SourceEffects.analyze(
      digest_source, target: "NativeDigest#hash", declared_effects: { reads: [], writes: [] },
      external_effects: {}
    )
    assert_equal "UNKNOWN", digest_result.fetch("status")
    assert_equal "Digest::SHA256.hexdigest", digest_result.dig("unresolved_calls", 0, "call")
  end
end
