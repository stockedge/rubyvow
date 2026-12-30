Gem::Specification.new do |s|
  s.name = "rubyvow"
  s.version = "2.0.0"
  s.summary = "Fail-closed contract checking for Ruby"
  s.description = "A Ruby contract checker with explicit evidence and conservative status reporting."
  s.authors = ["RubyVow contributors"]
  s.required_ruby_version = ">= 3.3"
  s.files = Dir["lib/**/*.rb", "exe/*", "schemas/*", "lean/**/*", "README.md", "WORK_LEDGER.md", "upstream.lock.json"]
  s.bindir = "exe"
  s.executables = ["rubyvow"]
  s.require_paths = ["lib"]
end
