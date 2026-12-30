# frozen_string_literal: true

require "tmpdir"
require "open3"
require "rbconfig"
require "rubygems/package"
require "rubygems/installer"

module InstalledRubyVow
  def with_installed_rubyvow
    root = File.expand_path("../..", __dir__)
    Dir.mktmpdir("rubyvow-installed-gem-") do |directory|
      package = File.join(directory, "rubyvow.gem")
      spec = Gem::Specification.load(File.join(root, "rubyvow.gemspec"))
      raise "could not load rubyvow.gemspec" unless spec
      Gem::Package.build(spec, true, false, package)
      install_root = File.join(directory, "install")
      Gem::Installer.at(package, install_dir: install_root, ignore_dependencies: true,
        wrappers: false, env_shebang: true).install
      gem_root = File.join(install_root, "gems", "rubyvow-#{spec.version}")
      executable = File.join(gem_root, "exe", "rubyvow")
      invoke = lambda do |*arguments, stdin: ""|
        Open3.capture3(RbConfig.ruby, "-I", File.join(gem_root, "lib"), executable, *arguments, stdin_data: stdin)
      end
      yield invoke, gem_root
    end
  end
end
