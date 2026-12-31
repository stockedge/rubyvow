# frozen_string_literal: true

# This is the executable Ruby source used by the Rails fixture and the input
# to the restricted Quint model generator. Keep the transition table literal.
module OrderFlow
  STATES = %w[pending paid shipped cancelled].freeze
  OPERATIONS = %w[pay ship cancel].freeze
  TRANSITIONS = {
    ["pending", "pay"] => ["paid", true],
    ["paid", "ship"] => ["shipped", true],
    ["pending", "cancel"] => ["cancelled", false],
    ["paid", "cancel"] => ["cancelled", true]
  }.freeze

  def self.apply(status, ever_paid, operation)
    target = TRANSITIONS[[status, operation]]
    target ? target : [status, ever_paid]
  end
end
