import Std

namespace RubyVow.Soundness

-- Minimal V37 model: this theorem connects a restricted integer IR body to
-- its independently stated postcondition. It makes no claim about CRuby code.
def withdrawIR (balance amount : Int) : Int := balance - amount

def withdrawPre (balance amount : Int) : Prop :=
  balance >= 0 ∧ amount > 0 ∧ amount <= balance

def withdrawPost (balance amount result : Int) : Prop :=
  result = balance - amount ∧ result >= 0

theorem withdraw_ir_soundness :
    ∀ balance amount : Int, withdrawPre balance amount →
      withdrawPost balance amount (withdrawIR balance amount) := by
  intro balance amount h
  unfold withdrawPre at h
  unfold withdrawPost withdrawIR
  constructor
  · rfl
  · omega

theorem withdraw_admitted_domain :
    ∃ balance amount : Int, withdrawPre balance amount := by
  unfold withdrawPre
  exact ⟨2, 1, by omega⟩

end RubyVow.Soundness

namespace RubyVow.Acceptance

inductive IntExpr where
  | balance
  | amount
  | literal (n : Int)
  | add (left right : IntExpr)
  | sub (left right : IntExpr)
  | scale (factor : Int) (expression : IntExpr)
  deriving Repr, DecidableEq

structure Affine where
  balanceCoeff : Int
  amountCoeff : Int
  constant : Int
  deriving Repr, DecidableEq

def eval : IntExpr → Int → Int → Int
  | .balance, balance, _ => balance
  | .amount, _, amount => amount
  | .literal n, _, _ => n
  | .add left right, balance, amount => eval left balance amount + eval right balance amount
  | .sub left right, balance, amount => eval left balance amount - eval right balance amount
  | .scale factor expression, balance, amount => factor * eval expression balance amount

def normalize : IntExpr → Affine
  | .balance => ⟨1, 0, 0⟩
  | .amount => ⟨0, 1, 0⟩
  | .literal n => ⟨0, 0, n⟩
  | .add left right =>
      let l := normalize left
      let r := normalize right
      ⟨l.balanceCoeff + r.balanceCoeff, l.amountCoeff + r.amountCoeff, l.constant + r.constant⟩
  | .sub left right =>
      let l := normalize left
      let r := normalize right
      ⟨l.balanceCoeff - r.balanceCoeff, l.amountCoeff - r.amountCoeff, l.constant - r.constant⟩
  | .scale factor expression =>
      let form := normalize expression
      ⟨factor * form.balanceCoeff, factor * form.amountCoeff, factor * form.constant⟩

def evalAffine (form : Affine) (balance amount : Int) : Int :=
  form.balanceCoeff * balance + form.amountCoeff * amount + form.constant

/-- The affine normalizer preserves evaluation for the entire integer kernel.
    Acceptance can check a normal form instead of relying on one spelling. -/
theorem normalize_preserves_evaluation (expression : IntExpr) (balance amount : Int) :
    eval expression balance amount = evalAffine (normalize expression) balance amount := by
  induction expression with
  | balance => simp [eval, normalize, evalAffine]
  | amount => simp [eval, normalize, evalAffine]
  | literal value => simp [eval, normalize, evalAffine]
  | add left right leftIH rightIH =>
      simp [eval, normalize, evalAffine, leftIH, rightIH,
        Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  | sub left right leftIH rightIH =>
      simp [eval, normalize, evalAffine, leftIH, rightIH,
        Int.sub_mul, Int.add_sub_assoc, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      omega
  | scale factor expression expressionIH =>
      change factor * eval expression balance amount = _
      rw [expressionIH]
      simp only [evalAffine, normalize, Int.mul_add, Int.mul_assoc]

def pre (balance amount : Int) : Prop :=
  balance >= 0 ∧ amount > 0 ∧ amount <= balance

def contract (balance amount result : Int) : Prop :=
  result = balance - amount ∧ result >= 0

def valid (body : IntExpr) : Prop :=
  ∀ balance amount : Int, pre balance amount → contract balance amount (eval body balance amount)

def expected : Affine := ⟨1, -1, 0⟩

def withdrawBody : IntExpr := .sub .balance .amount

-- The checker accepts any syntax tree whose independently proven affine form
-- is the contract's balance-minus-amount result.
def accept (body : IntExpr) : Bool := decide (normalize body = expected)

theorem accept_soundness (body : IntExpr) (haccepted : accept body = true) :
    ∀ balance amount : Int, pre balance amount →
      contract balance amount (eval body balance amount) := by
  have hchecked : normalize body = expected := of_decide_eq_true haccepted
  intro balance amount hpre
  unfold pre at hpre
  have hvalue : eval body balance amount = balance - amount := by
    have normalized := normalize_preserves_evaluation body balance amount
    rw [hchecked] at normalized
    simp [evalAffine, expected] at normalized
    omega
  refine ⟨?_, ?_⟩
  · exact hvalue
  · rw [hvalue]
    omega

theorem withdraw_accepted : accept withdrawBody = true := by
  rfl

theorem withdraw_accepted_is_valid : valid withdrawBody := by
  intro balance amount hpre
  exact accept_soundness withdrawBody withdraw_accepted balance amount hpre

theorem accepted_domain_nonempty :
    ∃ balance amount : Int, pre balance amount := by
  exact ⟨2, 1, by unfold pre; omega⟩

def equivalentWithdrawBody : IntExpr := .add .balance (.sub (.literal 0) .amount)

def scaledWithdrawBody : IntExpr := .add .balance (.scale (-1) .amount)

theorem equivalent_withdraw_body_is_accepted : accept equivalentWithdrawBody = true := by
  rfl

theorem equivalent_withdraw_body_is_valid : valid equivalentWithdrawBody := by
  intro balance amount hpre
  exact accept_soundness equivalentWithdrawBody equivalent_withdraw_body_is_accepted balance amount hpre

theorem scaled_withdraw_body_is_accepted : accept scaledWithdrawBody = true := by
  rfl

theorem scaled_withdraw_body_is_valid : valid scaledWithdrawBody := by
  intro balance amount hpre
  exact accept_soundness scaledWithdrawBody scaled_withdraw_body_is_accepted balance amount hpre

def wrongAddBody : IntExpr := .add .balance .amount

theorem wrong_add_body_is_rejected : accept wrongAddBody = false := by
  rfl

#print axioms RubyVow.Acceptance.normalize_preserves_evaluation
#print axioms RubyVow.Acceptance.accept_soundness
#print axioms RubyVow.Acceptance.equivalent_withdraw_body_is_valid
#print axioms RubyVow.Acceptance.accepted_domain_nonempty
#print axioms RubyVow.Acceptance.wrong_add_body_is_rejected

end RubyVow.Acceptance
