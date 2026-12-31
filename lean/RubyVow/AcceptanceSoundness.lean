import RubyVow.KSemantics

set_option autoImplicit false

namespace RubyVow.Soundness

/-- The accepted contract form is tied to the independently defined K outcome
    typing relation. A contract cannot declare an arbitrary postcondition and
    then pass that same postcondition back as an acceptance-certificate field. -/
structure TypedOutcomeContract (context : TypeContext) (signatures : KCallContext)
    (outcomeType : KOutcomeType) where
  pre : Environment → Prop

def typedContractAllows {context : TypeContext} {signatures : KCallContext}
    {outcomeType : KOutcomeType}
    (_contract : TypedOutcomeContract context signatures outcomeType)
    (_environment : Environment) (outcome : Outcome) : Prop :=
  HasTypedOutcome outcome outcomeType

structure TypedAcceptancePolicy (context : TypeContext) where
  requiredTargets : List String
  requiresTotal : Bool

structure TypedAcceptanceEvidence {context : TypeContext} (policy : TypedAcceptancePolicy context)
    (source : KExpr) (body : IRExpr) where
  targetKeys : List String

def typedAccept {context : TypeContext} (policy : TypedAcceptancePolicy context)
    (source : KExpr) (body : IRExpr)
    (evidence : TypedAcceptanceEvidence policy source body) : Bool :=
  decide (policy.requiredTargets ≠ [] ∧ policy.requiredTargets.Nodup ∧
    evidence.targetKeys = policy.requiredTargets ∧ body = lower source)

def typedCovers {context : TypeContext} {source : KExpr} {body : IRExpr}
    (policy : TypedAcceptancePolicy context)
    (evidence : TypedAcceptanceEvidence policy source body) : Prop :=
  evidence.targetKeys = policy.requiredTargets ∧ policy.requiredTargets.Nodup ∧
    policy.requiredTargets ≠ []

/-- Soundness for the compositional, typed K fragment. The witness environment
    is concrete non-vacuity evidence; totality and every observed outcome are
    derived from the K typing derivation and evaluator correspondence. -/
theorem typed_accept_sound
    (functions : StaticCall) (signatures : KCallContext)
    (callsTyped : CallsRespectTypes functions signatures)
    {context : TypeContext} {source : KExpr} {outcomeType : KOutcomeType}
    (sourceTyped : KOutcomeTyped context signatures source outcomeType)
    (policy : TypedAcceptancePolicy context)
    (contract : TypedOutcomeContract context signatures outcomeType)
    (body : IRExpr) (evidence : TypedAcceptanceEvidence policy source body)
    (haccepted : typedAccept policy source body evidence = true)
    (witnessEnvironment : Environment)
    (witnessTyped : HasTypedEnvironment witnessEnvironment context)
    (witnessPre : contract.pre witnessEnvironment) :
    typedCovers policy evidence ∧
    (∃ environment, HasTypedEnvironment environment context ∧ contract.pre environment) ∧
    (∀ environment, HasTypedEnvironment environment context → contract.pre environment →
      (observationsK functions environment source = observationsIR functions environment body ∧
       (∀ outcome, outcome ∈ observationsIR functions environment body →
          typedContractAllows contract environment outcome) ∧
       (policy.requiresTotal = true → terminates functions environment body))) := by
  have accepted := of_decide_eq_true haccepted
  rcases accepted with ⟨targetsNonempty, targetsUnique, keysMatch, bodyMatches⟩
  subst body
  refine ⟨⟨keysMatch, targetsUnique, targetsNonempty⟩,
    ⟨witnessEnvironment, witnessTyped, witnessPre⟩, ?_⟩
  intro environment environmentTyped contractPre
  have evaluation := typed_call_or_raise_evaluation_total_unique functions signatures callsTyped
    sourceTyped environment environmentTyped
  rcases evaluation with ⟨outcome, evaluatedK, outcomeTyped, unique⟩
  have evaluatedIR : evalIR functions environment (lower source) = outcome :=
    (typed_k_ir_outcome_correspond functions environment source outcome).mp evaluatedK
  refine ⟨k_ir_observations_correspond functions environment source, ?_, ?_⟩
  · intro observed observedIn
    have observedIsOutcome : observed = outcome := by
      calc
        observed = evalIR functions environment (lower source) := List.mem_singleton.mp observedIn
        _ = outcome := evaluatedIR
    subst observed
    exact outcomeTyped
  · intro _
    exact ⟨outcome, evaluatedIR⟩

theorem typed_accept_sound_no_extra_axioms
    (functions : StaticCall) (signatures : KCallContext)
    (callsTyped : CallsRespectTypes functions signatures)
    {context : TypeContext} {source : KExpr} {outcomeType : KOutcomeType}
    (sourceTyped : KOutcomeTyped context signatures source outcomeType)
    (policy : TypedAcceptancePolicy context)
    (contract : TypedOutcomeContract context signatures outcomeType)
    (body : IRExpr) (evidence : TypedAcceptanceEvidence policy source body)
    (haccepted : typedAccept policy source body evidence = true)
    (witnessEnvironment : Environment)
    (witnessTyped : HasTypedEnvironment witnessEnvironment context)
    (witnessPre : contract.pre witnessEnvironment) :
    typedCovers policy evidence ∧
      (∃ environment, HasTypedEnvironment environment context ∧ contract.pre environment) := by
  have sound := typed_accept_sound functions signatures callsTyped sourceTyped policy contract body
    evidence haccepted witnessEnvironment witnessTyped witnessPre
  exact ⟨sound.1, sound.2.1⟩

def positiveExamplePolicy : TypedAcceptancePolicy emptyTypeContext := {
  requiredTargets := ["Example.constant"]
  requiresTotal := true
}

def positiveExampleEvidence :
    TypedAcceptanceEvidence positiveExamplePolicy (.integer 7) (lower (.integer 7)) := {
  targetKeys := ["Example.constant"]
}

theorem typed_accept_positive_example_is_accepted :
    typedAccept positiveExamplePolicy (.integer 7) (lower (.integer 7)) positiveExampleEvidence = true := by
  rfl

def positiveExampleContract :
    TypedOutcomeContract emptyTypeContext (fun _ => none) (.normal .integer) := {
  pre := fun _ => True
}

theorem typed_accept_positive_example_is_sound :
    typedCovers positiveExamplePolicy positiveExampleEvidence ∧
    (∃ environment, HasTypedEnvironment environment emptyTypeContext ∧
      positiveExampleContract.pre environment) := by
  have sourceTyped : KOutcomeTyped emptyTypeContext (fun _ => none) (.integer 7) (.normal .integer) :=
    KOutcomeTyped.normal (KTypedIn.integer emptyTypeContext 7)
  have callsTyped : CallsRespectTypes (fun _ _ => Outcome.invalid) (fun _ => none) := by
    intro name signature argument signaturePresent argumentTyped
    simp at signaturePresent
  have environmentTyped : HasTypedEnvironment [] emptyTypeContext := by
    intro name type typePresent
    simp [emptyTypeContext] at typePresent
  have sound := typed_accept_sound (fun _ _ => Outcome.invalid) (fun _ => none) callsTyped
    sourceTyped positiveExamplePolicy positiveExampleContract (lower (.integer 7))
    positiveExampleEvidence typed_accept_positive_example_is_accepted [] environmentTyped trivial
  exact ⟨sound.1, sound.2.1⟩

end RubyVow.Soundness

#print axioms RubyVow.Soundness.typed_accept_sound
#print axioms RubyVow.Soundness.typed_accept_sound_no_extra_axioms
#print axioms RubyVow.Soundness.typed_accept_positive_example_is_accepted
#print axioms RubyVow.Soundness.typed_accept_positive_example_is_sound
