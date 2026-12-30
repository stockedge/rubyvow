# frozen_string_literal: true

ENV["RAILS_ENV"] ||= "test"
require "rails"
require "action_controller/railtie"
require "active_record/railtie"

class T12App < Rails::Application
  config.load_defaults 8.0
  config.root = File.expand_path("..", __dir__)
  config.eager_load = false
  config.enable_reloading = true
  config.secret_key_base = "rubyvow-t12-isolated-test-secret"
  config.logger = Logger.new(File::NULL)
  config.hosts << "example.test"
end
