# frozen_string_literal: true

require "minitest/autorun"
require "open3"

class DocsReuseMapTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  PIN = "415f583d81b16fcb8185e1ba1e2969c956b95342"

  def test_reuse_map_tracks_pinned_sources_and_real_callers
    upstream_root = ENV["RUBYLEMMA_ROOT"]
    skip "set RUBYLEMMA_ROOT to a clean checkout at the documented RubyLemma revision" unless
      upstream_root && File.directory?(upstream_root)
    upstream_root = File.realpath(upstream_root)

    map = File.read(File.join(ROOT, "docs/reuse-map.md"))
    adapter = File.read(File.join(ROOT, "lib/rubyvow/adapters/rubylemma.rb"))
    t15 = File.read(File.join(ROOT, "test/conformance/T15_test.rb"))
    package_test = File.read(File.join(ROOT, "test/base_suites/package_test.rb"))

    assert_includes map, PIN
    assert_includes adapter, "revision mismatch"
    assert_includes t15, "PIN = \"#{PIN}\""
    assert_includes map, "test/conformance/T15_test.rb"
    assert_includes map, "test/base_suites/package_test.rb"
    assert_includes package_test, "RubyVow::Adapters::RubyLemma"
    assert_includes adapter, "version_space_cegis.rb"
    assert_includes adapter, "ensure_within_upstream!"

    head, head_status = Open3.capture2("git", "-C", upstream_root, "rev-parse", "HEAD")
    assert head_status.success?
    assert_equal PIN, head.strip
    tree, tree_status = Open3.capture2("git", "-C", upstream_root, "status", "--porcelain")
    assert tree_status.success?
    assert_empty tree, "refusing to validate reuse map against a modified upstream checkout"

    sources = %w[
      tools/version_space_cegis.rb
      lib/rails_formal/version_space_cegis.rb
      tools/recover_app_rules.rb
      lib/rails_formal/app_rule_recovery.rb
      lib/rails_formal/domain_synthesis.rb
      lib/rails_formal/rails_witness_adapter.rb
      tools/verification_portfolio.rb
      lib/rails_formal/verification_portfolio.rb
      tools/run_spec_only_demo.rb
      lib/rails_formal/understanding_debt_eval.rb
      test/neutral_rails_real_integration_test.rb
    ]
    sources.each do |relative|
      assert File.file?(File.join(upstream_root, relative)), "pinned upstream source missing: #{relative}"
      assert_includes map, "`#{relative}`"
    end
  end
end
