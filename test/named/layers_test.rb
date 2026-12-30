# frozen_string_literal: true

require "minitest/autorun"
require "rubyvow/runtime/resources"
require_relative "suite_support"

class NamedLayersTest < Minitest::Test
  include NamedSuiteSupport

  def test_three_service_two_wrapper_real_rails_layer_chain
    run_conformance("T41_test.rb")
  end

  def test_provider_cannot_introduce_unlisted_authority_or_hide_missing_root
    provider = { name: "App::Store", needs: [], acquire: ->(_deps) { :store }, release: ->(_value) {} }
    assert_raises(ArgumentError) { RubyVow::Runtime::ResourceScope.new([provider], allowed_roots: ["rails_boot"]) }
    rooted = provider.merge(root: "filesystem")
    assert_raises(ArgumentError) { RubyVow::Runtime::ResourceScope.new([rooted], allowed_roots: ["rails_boot"]) }
  end
end
