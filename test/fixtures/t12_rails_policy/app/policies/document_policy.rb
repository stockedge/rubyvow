# frozen_string_literal: true

class DocumentPolicy
  def self.allowed?(actor, document)
    return false unless actor.tenant_id == document.tenant_id

    actor.admin || actor.id == document.owner_id
  end
end
