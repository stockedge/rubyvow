# frozen_string_literal: true

class MutatedDocumentPolicy
  def self.allowed?(actor, document)
    actor.admin || (actor.tenant_id == document.tenant_id && actor.id == document.owner_id)
  end
end
