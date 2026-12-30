# frozen_string_literal: true

T12App.routes.draw do
  post "/documents/:id/authorize", to: "t12#authorize"
end
