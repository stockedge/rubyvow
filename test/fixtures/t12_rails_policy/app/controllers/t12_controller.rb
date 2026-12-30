# frozen_string_literal: true

class T12Controller < ActionController::Base
  skip_forgery_protection

  def authorize
    actor = User.find(request.headers.fetch("HTTP_X_ACTOR_ID"))
    document = Document.find(params.fetch(:id))
    policy = params[:mutant] == "1" ? MutatedDocumentPolicy : DocumentPolicy
    return head :forbidden unless policy.allowed?(actor, document)

    document.update!(status: "approved")
    head :no_content
  end
end
