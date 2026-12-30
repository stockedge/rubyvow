# frozen_string_literal: true

require "minitest/autorun"
require "pathname"
require "open3"
require "tmpdir"
require_relative "../../lib/rubyvow/adapters/rubylemma"

class T15Test < Minitest::Test
  PIN = "415f583d81b16fcb8185e1ba1e2969c956b95342"

  def setup
    upstream = ENV["RUBYLEMMA_ROOT"]
    skip "set RUBYLEMMA_ROOT to a disposable, pinned RubyLemma checkout" unless upstream && File.directory?(upstream)
    @upstream = Pathname(upstream).realpath
    head, status = Open3.capture2("git", "-C", @upstream.to_s, "rev-parse", "HEAD")
    assert status.success?
    assert_equal PIN, head.strip
    cleanliness, clean_status = Open3.capture2("git", "-C", @upstream.to_s, "status", "--porcelain")
    assert clean_status.success?
    assert_empty cleanliness, "refusing to execute against a dirty upstream checkout"
    assert File.file?(spec)
    assert File.file?(implementation)
  end

  def test_upstream_identifies_both_boolean_implementations_without_approving_them
    z3 = ENV["RUBYVOW_Z3"]
    skip "set RUBYVOW_Z3 to the local Z3 executable for CEGIS candidate separation" unless z3 && File.file?(z3)
    with_z3(z3) do
      admin = adapter.version_space(spec: spec, impl_file: implementation,
                                    klass: "AdminPolicy", method: "allowed?")
      conjunction = adapter.version_space(spec: spec, impl_file: implementation,
                                          klass: "AdminAndActivePolicy", method: "allowed?")
      assert_equal :converged, admin.status
      assert_equal :converged, conjunction.status
      assert_equal ["admin"], admin.report.fetch("remaining_candidates")
      assert_equal ["admin and active"], conjunction.report.fetch("remaining_candidates")
      assert_equal false, admin.report.fetch("normative_approved")
      assert_equal false, conjunction.report.fetch("normative_approved")
      [admin, conjunction].each do |result|
        witness = result.report.fetch("rounds").first.fetch("input")
        assert_equal [true, false], witness
      end
    end
  end

  def test_upstream_runtime_exception_and_missing_z3_remain_unknown
    z3 = ENV["RUBYVOW_Z3"]
    skip "set RUBYVOW_Z3 to the local Z3 executable for the raising-fixture run" unless z3 && File.file?(z3)
    with_z3(z3) do
      raising = adapter.version_space(spec: spec, impl_file: implementation,
                                      klass: "RaisingAdminPolicy", method: "allowed?")
      assert_equal :unknown, raising.status
      assert_equal "runtime_error", raising.report.fetch("rounds").first.fetch("runtime_observation").fetch("status")
      assert_equal false, raising.report.fetch("normative_approved")
    end
    missing_z3 = Pathname(Dir.tmpdir).join("rubyvow-missing-z3-#{Process.pid}.exe").to_s
    with_z3(missing_z3) do
      missing = adapter.version_space(spec: spec, impl_file: implementation,
                                      klass: "AdminPolicy", method: "allowed?")
      assert_equal :unknown, missing.status
      assert_equal "solver_unavailable", missing.report.fetch("status")
      assert_equal false, missing.report.fetch("converged")
    end
  end

  private

  def adapter
    RubyVow::Adapters::RubyLemma.new(root: @upstream, revision: PIN, timeout: 40)
  end

  def spec = @upstream.join("test/fixtures/version_space/admin_policy.json").to_s
  def implementation = @upstream.join("test/fixtures/version_space/admin_policy.rb").to_s

  def with_z3(path)
    previous = ENV["Z3_BIN"]
    ENV["Z3_BIN"] = path
    yield
  ensure
    previous ? ENV["Z3_BIN"] = previous : ENV.delete("Z3_BIN")
  end
end
