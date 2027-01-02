Gem::Specification.new do |s|
  s.name = "rubyvow"
  # Internal packaging placeholder only. RubyVow has no public release version.
  s.version = "0"
  s.summary = "Fail-closed contract checking for Ruby"
  s.description = "A Ruby contract checker with explicit evidence and conservative status reporting."
  s.authors = ["RubyVow contributors"]
  s.required_ruby_version = ">= 3.3"
  s.add_runtime_dependency "base64", "= 0.3.0"
  s.files = Dir["lib/**/*.rb", "exe/*", "schemas/*", "lean/**/*", "docs/**/*", "README.md", "WORK_LEDGER.md", "upstream.lock.json"]
  s.bindir = "exe"
  s.executables = ["rubyvow"]
  s.require_paths = ["lib"]
end
