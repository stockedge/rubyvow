import RubyVow.KSemantics

set_option autoImplicit false

namespace RubyVow.Soundness

/-- A small independent value language for postconditions. Its evaluator is
    defined separately from `evalK`; `compileValueExpr` is the checked bridge. -/
inductive ValueExpr where
  | integer : Int → ValueExpr
  | boolean : Bool → ValueExpr
  | variable : String → ValueExpr
  | add : ValueExpr → ValueExpr → ValueExpr
  | subtract : ValueExpr → ValueExpr → ValueExpr
  | lessEqual : ValueExpr → ValueExpr → ValueExpr
  | equal : ValueExpr → ValueExpr → ValueExpr
  | branch : ValueExpr → ValueExpr → ValueExpr → ValueExpr
deriving Repr, DecidableEq

def compileValueExpr : ValueExpr → KExpr
  | .integer value => .integer value
  | .boolean value => .boolean value
  | .variable name => .variable name
  | .add left right => .add (compileValueExpr left) (compileValueExpr right)
  | .subtract left right => .subtract (compileValueExpr left) (compileValueExpr right)
  | .lessEqual left right => .lessEqual (compileValueExpr left) (compileValueExpr right)
  | .equal left right => .equal (compileValueExpr left) (compileValueExpr right)
  | .branch condition yes no =>
      .branch (compileValueExpr condition) (compileValueExpr yes) (compileValueExpr no)

def evalValueExpr (environment : Environment) : ValueExpr → Outcome
  | .integer value => .normal (.integer value)
  | .boolean value => .normal (.boolean value)
  | .variable name => match lookup environment name with
      | some value => .normal value
      | none => .invalid
  | .add left right => match evalValueExpr environment left, evalValueExpr environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a + b))
      | .raised exception, _ => .raised exception
      | _, .raised exception => .raised exception
      | _, _ => .invalid
  | .subtract left right => match evalValueExpr environment left, evalValueExpr environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a - b))
      | .raised exception, _ => .raised exception
      | _, .raised exception => .raised exception
      | _, _ => .invalid
  | .lessEqual left right => match evalValueExpr environment left, evalValueExpr environment right with
      | .normal (.integer a), .normal (.integer b) =>
          .normal (.boolean (decide (a ≤ b)))
      | .raised exception, _ => .raised exception
      | _, .raised exception => .raised exception
      | _, _ => .invalid
  | .equal left right => match evalValueExpr environment left, evalValueExpr environment right with
      | .normal a, .normal b => .normal (.boolean (a == b))
      | .raised exception, _ => .raised exception
      | _, .raised exception => .raised exception
      | _, _ => .invalid
  | .branch condition yes no => match evalValueExpr environment condition with
      | .normal value => if rubyTruthy value then evalValueExpr environment yes
          else evalValueExpr environment no
      | .raised exception => .raised exception
      | _ => .invalid

theorem evalK_compileValueExpr_correspond (functions : StaticCall) (environment : Environment)
    (expression : ValueExpr) :
    evalK functions environment (compileValueExpr expression) = evalValueExpr environment expression := by
  induction expression <;> simp [compileValueExpr, evalValueExpr, evalK, lookup, *] <;> rfl

inductive ValueExprTyped : TypeContext → ValueExpr → KType → Prop where
  | integer (context : TypeContext) (value : Int) :
      ValueExprTyped context (.integer value) .integer
  | boolean (context : TypeContext) (value : Bool) :
      ValueExprTyped context (.boolean value) .boolean
  | var (context : TypeContext) (name : String) (type : KType) :
      context name = some type → ValueExprTyped context (.variable name) type
  | add {context : TypeContext} {left right : ValueExpr} :
      ValueExprTyped context left .integer → ValueExprTyped context right .integer →
      ValueExprTyped context (.add left right) .integer
  | subtract {context : TypeContext} {left right : ValueExpr} :
      ValueExprTyped context left .integer → ValueExprTyped context right .integer →
      ValueExprTyped context (.subtract left right) .integer
  | lessEqual {context : TypeContext} {left right : ValueExpr} :
      ValueExprTyped context left .integer → ValueExprTyped context right .integer →
      ValueExprTyped context (.lessEqual left right) .boolean
  | equal {context : TypeContext} {left right : ValueExpr} {leftType rightType : KType} :
      ValueExprTyped context left leftType → ValueExprTyped context right rightType →
      ValueExprTyped context (.equal left right) .boolean
  | branch {context : TypeContext} {condition yes no : ValueExpr} {type : KType} :
      ValueExprTyped context condition .boolean → ValueExprTyped context yes type →
      ValueExprTyped context no type → ValueExprTyped context (.branch condition yes no) type

theorem valueExpr_compiles_to_typedK {context : TypeContext} {expression : ValueExpr}
    {type : KType} (typed : ValueExprTyped context expression type) :
    KTypedIn context (compileValueExpr expression) type := by
  induction typed with
  | integer value => exact KTypedIn.integer context value
  | boolean value => exact KTypedIn.boolean context value
  | var name type nameHasType => exact KTypedIn.var context name type nameHasType
  | add leftTyped rightTyped leftIH rightIH => exact KTypedIn.add leftIH rightIH
  | subtract leftTyped rightTyped leftIH rightIH => exact KTypedIn.subtract leftIH rightIH
  | lessEqual leftTyped rightTyped leftIH rightIH => exact KTypedIn.lessEqual leftIH rightIH
  | equal leftTyped rightTyped leftIH rightIH => exact KTypedIn.equal leftIH rightIH
  | branch conditionTyped yesTyped noTyped conditionIH yesIH noIH =>
      exact KTypedIn.branch conditionIH yesIH noIH

theorem typed_value_expr_has_normal_evaluation (functions : StaticCall)
    {context : TypeContext} {expression : ValueExpr} {type : KType}
    (typed : ValueExprTyped context expression type) (environment : Environment)
    (environmentTyped : HasTypedEnvironment environment context) :
    ∃ value, evalValueExpr environment expression = .normal value ∧ HasValueType value type := by
  have compiledTyped := valueExpr_compiles_to_typedK typed
  rcases typed_k_evaluation_is_normal_in functions compiledTyped environment environmentTyped with
    ⟨value, evaluatedK, valueTyped⟩
  have evaluatedValue : evalValueExpr environment expression = .normal value := by
    rw [← evalK_compileValueExpr_correspond functions environment expression]
    exact evaluatedK
  exact ⟨value, evaluatedValue, valueTyped⟩

/-- The contract checker accepts a postcondition only when its expected value
    expression is the independently supplied source expression and the output
    AST is its checked compilation. -/
structure ValueAcceptancePolicy where
  requiredTargets : List String
  requiresTotal : Bool
  precondition : Environment → Prop

structure ValueAcceptanceEvidence (policy : ValueAcceptancePolicy)
    (source : ValueExpr) (expected : ValueExpr) (body : IRExpr) where
  targetKeys : List String

def valueStructureGate (policy : ValueAcceptancePolicy) (source : ValueExpr)
    (expected : ValueExpr) (body : IRExpr)
    (evidence : ValueAcceptanceEvidence policy source expected body) : Bool :=
  decide (policy.requiredTargets ≠ [] ∧ policy.requiredTargets.Nodup ∧
    evidence.targetKeys = policy.requiredTargets ∧
    body = lower (compileValueExpr source))

def valueAdmitted (policy : ValueAcceptancePolicy) (context : TypeContext)
    (environment : Environment) : Prop :=
  HasTypedEnvironment environment context ∧ policy.precondition environment

def valueSemanticallyEquivalent (policy : ValueAcceptancePolicy) (context : TypeContext)
    (source expected : ValueExpr) : Prop :=
  ∀ environment, HasTypedEnvironment environment context → policy.precondition environment →
    evalValueExpr environment source = evalValueExpr environment expected

/-- This proposition is the acceptance result. A structural Boolean alone is
    insufficient: the checked semantic-equivalence proof is part of the evidence. -/
def checkedValueAcceptance (policy : ValueAcceptancePolicy) (context : TypeContext)
    (source expected : ValueExpr) (body : IRExpr)
    (evidence : ValueAcceptanceEvidence policy source expected body) : Prop :=
  valueStructureGate policy source expected body evidence = true ∧
    valueSemanticallyEquivalent policy context source expected

def valueContractAllows (environment : Environment) (expected : ValueExpr)
    (outcome : Outcome) : Prop :=
  ∃ value, outcome = .normal value ∧ evalValueExpr environment expected = .normal value

theorem value_accept_sound
    (functions : StaticCall) (policy : ValueAcceptancePolicy)
    {context : TypeContext} {sourceType : KType}
    (source expected : ValueExpr) (body : IRExpr)
    (sourceTyped : ValueExprTyped context source sourceType)
    (evidence : ValueAcceptanceEvidence policy source expected body)
    (accepted : checkedValueAcceptance policy context source expected body evidence)
    (witnessEnvironment : Environment)
    (witnessTyped : HasTypedEnvironment witnessEnvironment context)
    (witnessPre : policy.precondition witnessEnvironment)
    :
    evidence.targetKeys = policy.requiredTargets ∧ policy.requiredTargets.Nodup ∧
    policy.requiredTargets ≠ [] ∧
    (∃ environment, HasTypedEnvironment environment context ∧ policy.precondition environment) ∧
    (∀ environment, valueAdmitted policy context environment →
      (observationsK functions (environment) (compileValueExpr source) =
          observationsIR functions environment body ∧
       (∀ outcome, outcome ∈ observationsIR functions environment body →
          valueContractAllows environment expected outcome) ∧
       (policy.requiresTotal = true → terminates functions environment body))) := by
  have acceptedConditions := of_decide_eq_true
    (by simpa [valueStructureGate] using accepted.1)
  have semanticEquivalence := accepted.2
  rcases acceptedConditions with ⟨targetsNonempty, targetsUnique, keysMatch, bodyMatches⟩
  subst body
  refine ⟨keysMatch, targetsUnique, targetsNonempty,
    ⟨witnessEnvironment, witnessTyped, witnessPre⟩, ?_⟩
  intro environment admitted
  rcases admitted with ⟨environmentTyped, _precondition⟩
  rcases typed_value_expr_has_normal_evaluation functions sourceTyped environment environmentTyped with
    ⟨value, sourceNormal, _valueTyped⟩
  have expectedNormal : evalValueExpr environment expected = .normal value := by
    rw [← semanticEquivalence environment environmentTyped _precondition]
    exact sourceNormal
  have kEval : evalK functions environment (compileValueExpr source) = .normal value :=
    (evalK_compileValueExpr_correspond functions environment source).trans sourceNormal
  have irEval : evalIR functions environment (lower (compileValueExpr source)) = .normal value :=
    (eval_preserved functions environment (compileValueExpr source)).symm.trans kEval
  refine ⟨k_ir_observations_correspond functions environment (compileValueExpr source), ?_, ?_⟩
  · intro outcome observed
    have outcomeIsValue : outcome = .normal value := by
      calc
        outcome = evalIR functions environment (lower (compileValueExpr source)) :=
          List.mem_singleton.mp observed
        _ = .normal value := irEval
    subst outcome
    exact ⟨value, rfl, expectedNormal⟩
  · intro _
    exact ⟨.normal value, irEval⟩

def branchExample : ValueExpr :=
  .subtract (.variable "balance") (.variable "amount")

def branchExampleExpected : ValueExpr :=
  .branch (.lessEqual (.variable "amount") (.variable "balance"))
    branchExample
    (.integer 0)

def branchExampleContext : TypeContext :=
  extendTypeContext (extendTypeContext emptyTypeContext "balance" .integer) "amount" .integer

def branchExamplePolicy : ValueAcceptancePolicy := {
  requiredTargets := ["Account.withdraw"]
  requiresTotal := true
  precondition := fun environment =>
    ∃ balance amount : Int,
      lookup environment "balance" = some (.integer balance) ∧
      lookup environment "amount" = some (.integer amount) ∧ amount ≤ balance
}

def branchExampleEvidence :
    ValueAcceptanceEvidence branchExamplePolicy branchExample branchExampleExpected
      (lower (compileValueExpr branchExample)) := {
  targetKeys := ["Account.withdraw"]
}

theorem branch_example_structure_gate_passes :
    valueStructureGate branchExamplePolicy branchExample branchExampleExpected
      (lower (compileValueExpr branchExample)) branchExampleEvidence = true := by
  rfl

theorem branch_example_is_statically_typed :
    ValueExprTyped branchExampleContext branchExample .integer := by
  have balanceTyped : ValueExprTyped branchExampleContext (.variable "balance") .integer :=
    ValueExprTyped.var branchExampleContext "balance" .integer (by
      simp [branchExampleContext, extendTypeContext, emptyTypeContext])
  have amountTyped : ValueExprTyped branchExampleContext (.variable "amount") .integer :=
    ValueExprTyped.var branchExampleContext "amount" .integer (by
      simp [branchExampleContext, extendTypeContext, emptyTypeContext])
  exact ValueExprTyped.subtract balanceTyped amountTyped

theorem branch_example_expected_is_statically_typed :
    ValueExprTyped branchExampleContext branchExampleExpected .integer := by
  have balanceTyped : ValueExprTyped branchExampleContext (.variable "balance") .integer :=
    ValueExprTyped.var branchExampleContext "balance" .integer (by
      simp [branchExampleContext, extendTypeContext, emptyTypeContext])
  have amountTyped : ValueExprTyped branchExampleContext (.variable "amount") .integer :=
    ValueExprTyped.var branchExampleContext "amount" .integer (by
      simp [branchExampleContext, extendTypeContext, emptyTypeContext])
  exact ValueExprTyped.branch
    (ValueExprTyped.lessEqual amountTyped balanceTyped)
    branch_example_is_statically_typed
    (ValueExprTyped.integer branchExampleContext 0)

def branchExampleEnvironment : Environment :=
  [("balance", .integer 9), ("amount", .integer 4)]

theorem branch_example_environment_is_typed :
    HasTypedEnvironment branchExampleEnvironment branchExampleContext := by
  intro name type nameHasType
  by_cases balanceName : name = "balance"
  · subst name
    have integerType : .integer = type := by
      simpa [branchExampleContext, extendTypeContext, emptyTypeContext] using nameHasType
    subst type
    exact ⟨.integer 9, by simp [branchExampleEnvironment, lookup], .integer 9⟩
  · by_cases amountName : name = "amount"
    · subst name
      have integerType : .integer = type := by
        simpa [branchExampleContext, extendTypeContext, emptyTypeContext] using nameHasType
      subst type
      exact ⟨.integer 4, by simp [branchExampleEnvironment, lookup], .integer 4⟩
    · simp [branchExampleContext, extendTypeContext, emptyTypeContext, balanceName, amountName]
        at nameHasType

theorem branch_example_environment_satisfies_precondition :
    branchExamplePolicy.precondition branchExampleEnvironment := by
  refine ⟨9, 4, ?_, ?_, by omega⟩ <;> simp [branchExampleEnvironment, lookup]

theorem branch_example_semantic_derivation :
    valueSemanticallyEquivalent branchExamplePolicy branchExampleContext branchExample
      branchExampleExpected := by
  intro environment environmentTyped precondition
  rcases precondition with ⟨balance, amount, balanceLookup, amountLookup, amountLeBalance⟩
  have conditionTrue : decide (amount ≤ balance) = true := by simp [amountLeBalance]
  have sourceValue : evalValueExpr environment branchExample =
      .normal (.integer (balance - amount)) := by
    simp [branchExample, evalValueExpr, balanceLookup, amountLookup]
  have expectedValue : evalValueExpr environment branchExampleExpected =
      .normal (.integer (balance - amount)) := by
    simp [branchExampleExpected, evalValueExpr, amountLookup, balanceLookup, conditionTrue,
      rubyTruthy, sourceValue]
  exact sourceValue.trans expectedValue.symm

theorem branch_example_is_accepted :
    checkedValueAcceptance branchExamplePolicy branchExampleContext branchExample
      branchExampleExpected (lower (compileValueExpr branchExample)) branchExampleEvidence :=
  ⟨branch_example_structure_gate_passes, branch_example_semantic_derivation⟩

def linearNormalFormSource : ValueExpr :=
  .add (.subtract (.variable "balance") (.variable "amount")) (.variable "amount")

def linearNormalFormExpected : ValueExpr := .variable "balance"

theorem linear_normal_form_semantic_derivation {environment : Environment}
    {balance amount : Int}
    (balanceLookup : lookup environment "balance" = some (.integer balance))
    (amountLookup : lookup environment "amount" = some (.integer amount)) :
    evalValueExpr environment linearNormalFormSource =
      evalValueExpr environment linearNormalFormExpected := by
  have arithmetic : (balance - amount) + amount = balance := by omega
  simp [linearNormalFormSource, linearNormalFormExpected, evalValueExpr, balanceLookup,
    amountLookup, arithmetic]

theorem branch_example_acceptance_is_sound :
    (∀ environment, valueAdmitted branchExamplePolicy branchExampleContext environment →
      ∀ outcome, outcome ∈ observationsIR (fun _ _ => Outcome.invalid) environment
        (lower (compileValueExpr branchExample)) →
        valueContractAllows environment branchExampleExpected outcome) := by
  intro environment admitted outcome observed
  have sound := value_accept_sound (fun _ _ => Outcome.invalid) branchExamplePolicy
    branchExample branchExampleExpected (lower (compileValueExpr branchExample))
    branch_example_is_statically_typed
    branchExampleEvidence branch_example_is_accepted branchExampleEnvironment
    branch_example_environment_is_typed branch_example_environment_satisfies_precondition
  exact (sound.2.2.2.2 environment admitted).2.1 outcome observed

def wrongBranchExpected : ValueExpr :=
  .branch (.lessEqual (.variable "amount") (.variable "balance"))
    (.add (.variable "balance") (.variable "amount")) (.integer 0)

theorem wrong_branch_has_no_equivalence_derivation :
    ¬ valueSemanticallyEquivalent branchExamplePolicy branchExampleContext branchExample
      wrongBranchExpected := by
  intro equivalence
  have mismatch := equivalence branchExampleEnvironment branch_example_environment_is_typed
    branch_example_environment_satisfies_precondition
  have sourceResult : evalValueExpr branchExampleEnvironment branchExample =
      .normal (.integer 5) := by
    simp [branchExample, evalValueExpr, branchExampleEnvironment, lookup]
  have wrongResult : evalValueExpr branchExampleEnvironment wrongBranchExpected =
      .normal (.integer 13) := by
    simp [wrongBranchExpected, evalValueExpr, branchExampleEnvironment, lookup, rubyTruthy]
  rw [sourceResult, wrongResult] at mismatch
  have valuesMismatch : Value.integer 5 = Value.integer 13 := by injection mismatch
  have numbersMismatch : (5 : Int) = 13 := by injection valuesMismatch
  omega

def wrongBranchEvidence :
    ValueAcceptanceEvidence branchExamplePolicy branchExample wrongBranchExpected
      (lower (compileValueExpr branchExample)) := {
  targetKeys := ["Account.withdraw"]
}

theorem wrong_branch_structure_gate_passes :
    valueStructureGate branchExamplePolicy branchExample wrongBranchExpected
      (lower (compileValueExpr branchExample)) wrongBranchEvidence = true := by
  rfl

theorem wrong_branch_expression_is_rejected :
    ¬ checkedValueAcceptance branchExamplePolicy branchExampleContext branchExample
      wrongBranchExpected (lower (compileValueExpr branchExample)) wrongBranchEvidence := by
  intro accepted
  exact wrong_branch_has_no_equivalence_derivation accepted.2

theorem unbound_variable_has_no_static_derivation :
    ¬ ValueExprTyped emptyTypeContext (.variable "missing") .integer := by
  intro typed
  cases typed with
  | var name type lookupProof => simp [emptyTypeContext] at lookupProof

theorem wrong_operand_type_has_no_static_derivation :
    ¬ ValueExprTyped emptyTypeContext (.add (.integer 2) (.boolean true)) .integer := by
  intro typed
  cases typed with
  | add leftTyped rightTyped => cases rightTyped

theorem wrong_value_fails_value_contract :
    ¬ valueContractAllows [("balance", .integer 9), ("amount", .integer 4)] branchExample
      (.normal (.integer 13)) := by
  intro allowed
  rcases allowed with ⟨value, resultMatches, evaluatedExpected⟩
  have resultValue : value = .integer 13 := by
    have valueEq : .integer 13 = value := by injection resultMatches
    exact valueEq.symm
  subst value
  simp [branchExample, evalValueExpr, lookup, rubyTruthy] at evaluatedExpected

end RubyVow.Soundness

#print axioms RubyVow.Soundness.evalK_compileValueExpr_correspond
#print axioms RubyVow.Soundness.value_accept_sound
#print axioms RubyVow.Soundness.branch_example_is_accepted
#print axioms RubyVow.Soundness.branch_example_structure_gate_passes
#print axioms RubyVow.Soundness.branch_example_acceptance_is_sound
#print axioms RubyVow.Soundness.wrong_branch_expression_is_rejected
#print axioms RubyVow.Soundness.wrong_branch_structure_gate_passes
#print axioms RubyVow.Soundness.wrong_branch_has_no_equivalence_derivation
#print axioms RubyVow.Soundness.wrong_value_fails_value_contract
#print axioms RubyVow.Soundness.branch_example_semantic_derivation
#print axioms RubyVow.Soundness.linear_normal_form_semantic_derivation
#print axioms RubyVow.Soundness.valueExpr_compiles_to_typedK
#print axioms RubyVow.Soundness.typed_value_expr_has_normal_evaluation
#print axioms RubyVow.Soundness.branch_example_is_statically_typed
#print axioms RubyVow.Soundness.branch_example_environment_is_typed
#print axioms RubyVow.Soundness.unbound_variable_has_no_static_derivation
#print axioms RubyVow.Soundness.wrong_operand_type_has_no_static_derivation
