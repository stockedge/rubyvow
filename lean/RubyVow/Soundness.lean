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

def evalAffine (form : Affine) (balance amount : Int) : Int :=
  form.balanceCoeff * balance + form.amountCoeff * amount + form.constant

def pre (balance amount : Int) : Prop :=
  balance >= 0 ∧ amount > 0 ∧ amount <= balance

def contract (balance amount result : Int) : Prop :=
  result = balance - amount ∧ result >= 0

def valid (body : IntExpr) : Prop :=
  ∀ balance amount : Int, pre balance amount → contract balance amount (eval body balance amount)

def expected : Affine := ⟨1, -1, 0⟩

def withdrawBody : IntExpr := .sub .balance .amount

-- The kernel checker accepts this initial slice only when both the syntax tree
-- and its computed affine normal form match the supported contract.
def accept (body : IntExpr) : Bool := decide (body = withdrawBody ∧ normalize body = expected)

theorem accept_soundness (body : IntExpr) (haccepted : accept body = true) :
    ∀ balance amount : Int, pre balance amount →
      contract balance amount (eval body balance amount) := by
  have hchecked : body = withdrawBody ∧ normalize body = expected := of_decide_eq_true haccepted
  intro balance amount hpre
  unfold pre at hpre
  rw [hchecked.1]
  simp only [contract, eval, withdrawBody]
  constructor
  · trivial
  · have hbalance : amount ≤ balance := hpre.2.2
    omega

theorem withdraw_accepted : accept withdrawBody = true := by
  rfl

theorem withdraw_accepted_is_valid : valid withdrawBody := by
  intro balance amount hpre
  exact accept_soundness withdrawBody withdraw_accepted balance amount hpre

theorem accepted_domain_nonempty :
    ∃ balance amount : Int, pre balance amount := by
  exact ⟨2, 1, by unfold pre; omega⟩

end RubyVow.Acceptance
