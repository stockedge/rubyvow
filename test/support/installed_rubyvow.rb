# frozen_string_literal: true

require "tmpdir"
require "open3"
require "rbconfig"
require "digest"
require "rubygems/package"
require "rubygems/installer"

module InstalledRubyVow
  def with_installed_rubyvow
    root = File.expand_path("../..", __dir__)
    Dir.mktmpdir("rubyvow-installed-gem-") do |directory|
      package = File.join(directory, "rubyvow.gem")
      spec = Gem::Specification.load(File.join(root, "rubyvow.gemspec"))
      raise "could not load rubyvow.gemspec" unless spec
      build_output = Gem::Package.build(spec, true, false, package)
      install_root = File.join(directory, "install")
      installer = Gem::Installer.at(package, install_dir: install_root, ignore_dependencies: true,
        wrappers: false, env_shebang: true)
      installer_result = installer.install
      gem_root = File.join(install_root, "gems", "rubyvow-#{spec.version}")
      receipt = { "origin" => "local rubyvow.gemspec and source tree", "package_path" => package,
        "package_digest" => Digest::SHA256.file(package).hexdigest, "package_bytes" => File.size(package),
        "package_version" => spec.version.to_s, "build_output" => build_output.to_s,
        "installer_result" => installer_result.to_s, "install_root" => File.realpath(install_root),
        "installed_gem_root" => File.realpath(gem_root) }
      executable = File.join(gem_root, "exe", "rubyvow")
      invoke = lambda do |*arguments, stdin: ""|
        Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), executable, *arguments, stdin_data: stdin)
      end
      yield invoke, gem_root, receipt
    end
  end
end
