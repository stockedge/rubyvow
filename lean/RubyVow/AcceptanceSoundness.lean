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

def semanticWithdrawContext : TypeContext :=
  extendTypeContext (extendTypeContext emptyTypeContext "balance" .integer) "amount" .integer

def semanticWithdrawSource : KExpr :=
  .subtract (.variable "balance") (.variable "amount")

def semanticWithdrawPre (environment : Environment) : Prop :=
  ∃ balance amount : Int,
    lookup environment "balance" = some (.integer balance) ∧
    lookup environment "amount" = some (.integer amount) ∧
    0 ≤ balance ∧ 0 < amount ∧ amount ≤ balance

def semanticWithdrawAllowed (environment : Environment) (outcome : Outcome) : Prop :=
  ∃ balance amount : Int,
    lookup environment "balance" = some (.integer balance) ∧
    lookup environment "amount" = some (.integer amount) ∧
    outcome = .normal (.integer (balance - amount)) ∧ 0 ≤ balance - amount

def semanticWithdrawPolicy : TypedAcceptancePolicy semanticWithdrawContext := {
  requiredTargets := ["Account.withdraw"]
  requiresTotal := true
}

def semanticWithdrawEvidence :
    TypedAcceptanceEvidence semanticWithdrawPolicy semanticWithdrawSource (lower semanticWithdrawSource) := {
  targetKeys := ["Account.withdraw"]
}

def semanticWithdrawFunctions : StaticCall := fun _ _ => .invalid

theorem withdraw_environment_is_typed {environment : Environment} {balance amount : Int}
    (balanceLookup : lookup environment "balance" = some (.integer balance))
    (amountLookup : lookup environment "amount" = some (.integer amount)) :
    HasTypedEnvironment environment semanticWithdrawContext := by
  intro name type nameHasType
  have named : name = "balance" ∨ name = "amount" := by
    by_cases balanceName : name = "balance"
    · exact Or.inl balanceName
    · by_cases amountName : name = "amount"
      · exact Or.inr amountName
      · simp [semanticWithdrawContext, extendTypeContext, emptyTypeContext,
          balanceName, amountName] at nameHasType
  rcases named with balanceName | amountName
  · subst name
    have integerType : .integer = type := by
      simpa [semanticWithdrawContext, extendTypeContext, emptyTypeContext] using nameHasType
    subst type
    exact ⟨.integer balance, balanceLookup, .integer balance⟩
  · subst name
    have integerType : .integer = type := by
      simpa [semanticWithdrawContext, extendTypeContext, emptyTypeContext] using nameHasType
    subst type
    exact ⟨.integer amount, amountLookup, .integer amount⟩

theorem withdraw_k_evaluates_to_contract_result {environment : Environment}
    {balance amount : Int}
    (balanceLookup : lookup environment "balance" = some (.integer balance))
    (amountLookup : lookup environment "amount" = some (.integer amount)) :
    evalK semanticWithdrawFunctions environment semanticWithdrawSource =
      .normal (.integer (balance - amount)) := by
  simp [evalK, semanticWithdrawSource, balanceLookup, amountLookup]

theorem withdraw_postcondition_from_semantics {environment : Environment}
    (precondition : semanticWithdrawPre environment) :
    ∀ outcome, outcome ∈ observationsIR semanticWithdrawFunctions environment
        (lower semanticWithdrawSource) → semanticWithdrawAllowed environment outcome := by
  rcases precondition with ⟨balance, amount, balanceLookup, amountLookup, balanceNonnegative,
    amountPositive, amountWithinBalance⟩
  intro outcome observed
  have evaluatedK := withdraw_k_evaluates_to_contract_result balanceLookup amountLookup
  have evaluatedIR : evalIR semanticWithdrawFunctions environment (lower semanticWithdrawSource) =
      .normal (.integer (balance - amount)) :=
    (eval_preserved semanticWithdrawFunctions environment semanticWithdrawSource).symm.trans evaluatedK
  have outcomeIsResult : outcome = .normal (.integer (balance - amount)) := by
    have singleton := List.mem_singleton.mp observed
    rw [evaluatedIR] at singleton
    exact singleton
  subst outcome
  refine ⟨balance, amount, balanceLookup, amountLookup, rfl, ?_⟩
  omega

theorem withdraw_accept_positive :
    typedAccept semanticWithdrawPolicy semanticWithdrawSource (lower semanticWithdrawSource)
      semanticWithdrawEvidence = true := by
  rfl

theorem withdraw_accept_sound :
    typedCovers semanticWithdrawPolicy semanticWithdrawEvidence ∧
    (∃ environment, semanticWithdrawPre environment) ∧
    (∀ environment, semanticWithdrawPre environment →
      (observationsK semanticWithdrawFunctions environment semanticWithdrawSource =
        observationsIR semanticWithdrawFunctions environment (lower semanticWithdrawSource) ∧
       (∀ outcome, outcome ∈ observationsIR semanticWithdrawFunctions environment
            (lower semanticWithdrawSource) → semanticWithdrawAllowed environment outcome) ∧
       (semanticWithdrawPolicy.requiresTotal = true →
         terminates semanticWithdrawFunctions environment (lower semanticWithdrawSource)))) := by
  have concretePre : semanticWithdrawPre [("balance", .integer 9), ("amount", .integer 4)] := by
    refine ⟨9, 4, ?_, ?_, by omega, by omega, by omega⟩ <;> simp [lookup]
  refine ⟨?_, ⟨_, concretePre⟩, ?_⟩
  · exact ⟨rfl, by decide, by decide⟩
  · intro environment precondition
    refine ⟨k_ir_observations_correspond semanticWithdrawFunctions environment semanticWithdrawSource,
      ?_, ?_⟩
    · exact withdraw_postcondition_from_semantics precondition
    · intro _
      rcases precondition with ⟨balance, amount, balanceLookup, amountLookup, _, _, _⟩
      exact ⟨.normal (.integer (balance - amount)),
        (eval_preserved semanticWithdrawFunctions environment semanticWithdrawSource).symm.trans
          (withdraw_k_evaluates_to_contract_result balanceLookup amountLookup)⟩

theorem withdraw_rejects_wrong_value_of_right_type :
    ¬ semanticWithdrawAllowed [("balance", .integer 9), ("amount", .integer 4)]
      (.normal (.integer 6)) := by
  intro allowed
  rcases allowed with ⟨balance, amount, balanceLookup, amountLookup, resultIsExpected, _⟩
  simp [lookup] at balanceLookup amountLookup
  rcases balanceLookup with ⟨rfl, rfl⟩
  rcases amountLookup with ⟨rfl, rfl⟩
  injection resultIsExpected with resultValues
  injection resultValues with valueMismatch
  omega

end RubyVow.Soundness

#print axioms RubyVow.Soundness.typed_accept_sound
#print axioms RubyVow.Soundness.typed_accept_sound_no_extra_axioms
#print axioms RubyVow.Soundness.typed_accept_positive_example_is_accepted
#print axioms RubyVow.Soundness.typed_accept_positive_example_is_sound
#print axioms RubyVow.Soundness.withdraw_postcondition_from_semantics
#print axioms RubyVow.Soundness.withdraw_accept_positive
#print axioms RubyVow.Soundness.withdraw_accept_sound
#print axioms RubyVow.Soundness.withdraw_rejects_wrong_value_of_right_type
