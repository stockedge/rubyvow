import Init

set_option autoImplicit false

inductive Value where
  | integer : Int → Value
  | boolean : Bool → Value
  | nil : Value
  | pair : Value → Value → Value
deriving Repr, DecidableEq

def rubyTruthy : Value → Bool
  | .boolean false => false
  | .nil => false
  | _ => true

inductive Outcome where
  | normal : Value → Outcome
  | raised : String → Outcome
  | invalid : Outcome
deriving Repr, DecidableEq

abbrev Environment := List (String × Value)
abbrev StaticCall := String → Value → Outcome

def lookup (environment : Environment) (name : String) : Option Value :=
  (environment.find? (fun binding => binding.1 == name)).map Prod.snd

def assign (environment : Environment) (name : String) (value : Value) : Environment :=
  (name, value) :: environment

inductive KExpr where
  | integer : Int → KExpr
  | boolean : Bool → KExpr
  | nil : KExpr
  | variable : String → KExpr
  | bind : String → KExpr → KExpr → KExpr
  | add : KExpr → KExpr → KExpr
  | subtract : KExpr → KExpr → KExpr
  | multiply : KExpr → KExpr → KExpr
  | negate : KExpr → KExpr
  | equal : KExpr → KExpr → KExpr
  | notEqual : KExpr → KExpr → KExpr
  | less : KExpr → KExpr → KExpr
  | lessEqual : KExpr → KExpr → KExpr
  | greater : KExpr → KExpr → KExpr
  | greaterEqual : KExpr → KExpr → KExpr
  | not : KExpr → KExpr
  | andThen : KExpr → KExpr → KExpr
  | orElse : KExpr → KExpr → KExpr
  | branch : KExpr → KExpr → KExpr → KExpr
  | first : KExpr → KExpr
  | second : KExpr → KExpr
  | pair : KExpr → KExpr → KExpr
  | call : String → KExpr → KExpr
  | raise : String → KExpr
  | return : KExpr → KExpr
deriving Repr, DecidableEq

inductive IRExpr where
  | integer : Int → IRExpr
  | boolean : Bool → IRExpr
  | nil : IRExpr
  | variable : String → IRExpr
  | bind : String → IRExpr → IRExpr → IRExpr
  | add : IRExpr → IRExpr → IRExpr
  | subtract : IRExpr → IRExpr → IRExpr
  | multiply : IRExpr → IRExpr → IRExpr
  | negate : IRExpr → IRExpr
  | equal : IRExpr → IRExpr → IRExpr
  | notEqual : IRExpr → IRExpr → IRExpr
  | less : IRExpr → IRExpr → IRExpr
  | lessEqual : IRExpr → IRExpr → IRExpr
  | greater : IRExpr → IRExpr → IRExpr
  | greaterEqual : IRExpr → IRExpr → IRExpr
  | not : IRExpr → IRExpr
  | andThen : IRExpr → IRExpr → IRExpr
  | orElse : IRExpr → IRExpr → IRExpr
  | branch : IRExpr → IRExpr → IRExpr → IRExpr
  | first : IRExpr → IRExpr
  | second : IRExpr → IRExpr
  | pair : IRExpr → IRExpr → IRExpr
  | call : String → IRExpr → IRExpr
  | raise : String → IRExpr
  | return : IRExpr → IRExpr
deriving Repr, DecidableEq

inductive RubyExpr where
  | integer : Int → RubyExpr
  | boolean : Bool → RubyExpr
  | nil : RubyExpr
  | variable : String → RubyExpr
  | bind : String → RubyExpr → RubyExpr → RubyExpr
  | add : RubyExpr → RubyExpr → RubyExpr
  | subtract : RubyExpr → RubyExpr → RubyExpr
  | multiply : RubyExpr → RubyExpr → RubyExpr
  | negate : RubyExpr → RubyExpr
  | equal : RubyExpr → RubyExpr → RubyExpr
  | notEqual : RubyExpr → RubyExpr → RubyExpr
  | less : RubyExpr → RubyExpr → RubyExpr
  | lessEqual : RubyExpr → RubyExpr → RubyExpr
  | greater : RubyExpr → RubyExpr → RubyExpr
  | greaterEqual : RubyExpr → RubyExpr → RubyExpr
  | not : RubyExpr → RubyExpr
  | andThen : RubyExpr → RubyExpr → RubyExpr
  | orElse : RubyExpr → RubyExpr → RubyExpr
  | branch : RubyExpr → RubyExpr → RubyExpr → RubyExpr
  | first : RubyExpr → RubyExpr
  | second : RubyExpr → RubyExpr
  | pair : RubyExpr → RubyExpr → RubyExpr
  | call : String → RubyExpr → RubyExpr
  | raise : String → RubyExpr
  | return : RubyExpr → RubyExpr
deriving Repr, DecidableEq

def lower : KExpr → IRExpr
  | .integer value => .integer value
  | .boolean value => .boolean value
  | .nil => .nil
  | .variable name => .variable name
  | .bind name value body => .bind name (lower value) (lower body)
  | .add left right => .add (lower left) (lower right)
  | .subtract left right => .subtract (lower left) (lower right)
  | .multiply left right => .multiply (lower left) (lower right)
  | .negate value => .negate (lower value)
  | .equal left right => .equal (lower left) (lower right)
  | .notEqual left right => .notEqual (lower left) (lower right)
  | .less left right => .less (lower left) (lower right)
  | .lessEqual left right => .lessEqual (lower left) (lower right)
  | .greater left right => .greater (lower left) (lower right)
  | .greaterEqual left right => .greaterEqual (lower left) (lower right)
  | .not value => .not (lower value)
  | .andThen left right => .andThen (lower left) (lower right)
  | .orElse left right => .orElse (lower left) (lower right)
  | .branch condition yes no => .branch (lower condition) (lower yes) (lower no)
  | .first value => .first (lower value)
  | .second value => .second (lower value)
  | .pair left right => .pair (lower left) (lower right)
  | .call name argument => .call name (lower argument)
  | .raise exception => .raise exception
  | .return value => .return (lower value)

def eraseIR : IRExpr → RubyExpr
  | .integer value => .integer value
  | .boolean value => .boolean value
  | .nil => .nil
  | .variable name => .variable name
  | .bind name value body => .bind name (eraseIR value) (eraseIR body)
  | .add left right => .add (eraseIR left) (eraseIR right)
  | .subtract left right => .subtract (eraseIR left) (eraseIR right)
  | .multiply left right => .multiply (eraseIR left) (eraseIR right)
  | .negate value => .negate (eraseIR value)
  | .equal left right => .equal (eraseIR left) (eraseIR right)
  | .notEqual left right => .notEqual (eraseIR left) (eraseIR right)
  | .less left right => .less (eraseIR left) (eraseIR right)
  | .lessEqual left right => .lessEqual (eraseIR left) (eraseIR right)
  | .greater left right => .greater (eraseIR left) (eraseIR right)
  | .greaterEqual left right => .greaterEqual (eraseIR left) (eraseIR right)
  | .not value => .not (eraseIR value)
  | .andThen left right => .andThen (eraseIR left) (eraseIR right)
  | .orElse left right => .orElse (eraseIR left) (eraseIR right)
  | .branch condition yes no => .branch (eraseIR condition) (eraseIR yes) (eraseIR no)
  | .first value => .first (eraseIR value)
  | .second value => .second (eraseIR value)
  | .pair left right => .pair (eraseIR left) (eraseIR right)
  | .call name argument => .call name (eraseIR argument)
  | .raise exception => .raise exception
  | .return value => .return (eraseIR value)



mutual
  def evalK (functions : StaticCall) (environment : Environment) : KExpr → Outcome
    | .integer value => .normal (.integer value)
    | .boolean value => .normal (.boolean value)
    | .nil => .normal .nil
    | .variable name => match lookup environment name with
      | some value => .normal value
      | none => .invalid
    | .bind name value body => match evalK functions environment value with
      | .normal result => evalK functions (assign environment name result) body
      | other => other
    | .add left right => match evalK functions environment left, evalK functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a + b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .subtract left right => match evalK functions environment left, evalK functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a - b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .multiply left right => match evalK functions environment left, evalK functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a * b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .negate value => match evalK functions environment value with
      | .normal (.integer n) => .normal (.integer (-n))
      | .raised name => .raised name
      | _ => .invalid
    | .equal left right => match evalK functions environment left, evalK functions environment right with
      | .normal a, .normal b => .normal (.boolean (a == b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .notEqual left right => match evalK functions environment left, evalK functions environment right with
      | .normal a, .normal b => .normal (.boolean (a != b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .less left right => match evalK functions environment left, evalK functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a < b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .lessEqual left right => match evalK functions environment left, evalK functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a <= b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .greater left right => match evalK functions environment left, evalK functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a > b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .greaterEqual left right => match evalK functions environment left, evalK functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a >= b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .not value => match evalK functions environment value with
      | .normal result => .normal (.boolean (!(rubyTruthy result)))
      | .raised name => .raised name
      | _ => .invalid
    | .andThen left right => match evalK functions environment left with
      | .normal value => if rubyTruthy value then evalK functions environment right else .normal value
      | .raised name => .raised name
      | _ => .invalid
    | .orElse left right => match evalK functions environment left with
      | .normal value => if rubyTruthy value then .normal value else evalK functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .branch condition yes no => match evalK functions environment condition with
      | .normal value => if rubyTruthy value then evalK functions environment yes else evalK functions environment no
      | .raised name => .raised name
      | _ => .invalid
    | .first value => match evalK functions environment value with
      | .normal (.pair first _) => .normal first
      | .raised name => .raised name
      | _ => .invalid
    | .second value => match evalK functions environment value with
      | .normal (.pair _ second) => .normal second
      | .raised name => .raised name
      | _ => .invalid
    | .pair left right => match evalK functions environment left, evalK functions environment right with
      | .normal a, .normal b => .normal (.pair a b)
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .call name argument => match evalK functions environment argument with
      | .normal value => functions name value
      | .raised exception => .raised exception
      | .invalid => .invalid
    | .raise exception => .raised exception
    | .return value => evalK functions environment value
end

mutual
  def evalIR (functions : StaticCall) (environment : Environment) : IRExpr → Outcome
    | .integer value => .normal (.integer value)
    | .boolean value => .normal (.boolean value)
    | .nil => .normal .nil
    | .variable name => match lookup environment name with
      | some value => .normal value
      | none => .invalid
    | .bind name value body => match evalIR functions environment value with
      | .normal result => evalIR functions (assign environment name result) body
      | other => other
    | .add left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a + b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .subtract left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a - b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .multiply left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a * b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .negate value => match evalIR functions environment value with
      | .normal (.integer n) => .normal (.integer (-n))
      | .raised name => .raised name
      | _ => .invalid
    | .equal left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal a, .normal b => .normal (.boolean (a == b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .notEqual left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal a, .normal b => .normal (.boolean (a != b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .less left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a < b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .lessEqual left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a <= b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .greater left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a > b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .greaterEqual left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a >= b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .not value => match evalIR functions environment value with
      | .normal result => .normal (.boolean (!(rubyTruthy result)))
      | .raised name => .raised name
      | _ => .invalid
    | .andThen left right => match evalIR functions environment left with
      | .normal value => if rubyTruthy value then evalIR functions environment right else .normal value
      | .raised name => .raised name
      | _ => .invalid
    | .orElse left right => match evalIR functions environment left with
      | .normal value => if rubyTruthy value then .normal value else evalIR functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .branch condition yes no => match evalIR functions environment condition with
      | .normal value => if rubyTruthy value then evalIR functions environment yes else evalIR functions environment no
      | .raised name => .raised name
      | _ => .invalid
    | .first value => match evalIR functions environment value with
      | .normal (.pair first _) => .normal first
      | .raised name => .raised name
      | _ => .invalid
    | .second value => match evalIR functions environment value with
      | .normal (.pair _ second) => .normal second
      | .raised name => .raised name
      | _ => .invalid
    | .pair left right => match evalIR functions environment left, evalIR functions environment right with
      | .normal a, .normal b => .normal (.pair a b)
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .call name argument => match evalIR functions environment argument with
      | .normal value => functions name value
      | .raised exception => .raised exception
      | .invalid => .invalid
    | .raise exception => .raised exception
    | .return value => evalIR functions environment value
end

mutual
  def evalRuby (functions : StaticCall) (environment : Environment) : RubyExpr → Outcome
    | .integer value => .normal (.integer value)
    | .boolean value => .normal (.boolean value)
    | .nil => .normal .nil
    | .variable name => match lookup environment name with
      | some value => .normal value
      | none => .invalid
    | .bind name value body => match evalRuby functions environment value with
      | .normal result => evalRuby functions (assign environment name result) body
      | other => other
    | .add left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a + b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .subtract left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a - b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .multiply left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.integer (a * b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .negate value => match evalRuby functions environment value with
      | .normal (.integer n) => .normal (.integer (-n))
      | .raised name => .raised name
      | _ => .invalid
    | .equal left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal a, .normal b => .normal (.boolean (a == b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .notEqual left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal a, .normal b => .normal (.boolean (a != b))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .less left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a < b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .lessEqual left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a <= b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .greater left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a > b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .greaterEqual left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal (.integer a), .normal (.integer b) => .normal (.boolean (decide (a >= b)))
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .not value => match evalRuby functions environment value with
      | .normal result => .normal (.boolean (!(rubyTruthy result)))
      | .raised name => .raised name
      | _ => .invalid
    | .andThen left right => match evalRuby functions environment left with
      | .normal value => if rubyTruthy value then evalRuby functions environment right else .normal value
      | .raised name => .raised name
      | _ => .invalid
    | .orElse left right => match evalRuby functions environment left with
      | .normal value => if rubyTruthy value then .normal value else evalRuby functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .branch condition yes no => match evalRuby functions environment condition with
      | .normal value => if rubyTruthy value then evalRuby functions environment yes else evalRuby functions environment no
      | .raised name => .raised name
      | _ => .invalid
    | .first value => match evalRuby functions environment value with
      | .normal (.pair first _) => .normal first
      | .raised name => .raised name
      | _ => .invalid
    | .second value => match evalRuby functions environment value with
      | .normal (.pair _ second) => .normal second
      | .raised name => .raised name
      | _ => .invalid
    | .pair left right => match evalRuby functions environment left, evalRuby functions environment right with
      | .normal a, .normal b => .normal (.pair a b)
      | .raised name, _ => .raised name
      | _, .raised name => .raised name
      | _, _ => .invalid
    | .call name argument => match evalRuby functions environment argument with
      | .normal value => functions name value
      | .raised exception => .raised exception
      | .invalid => .invalid
    | .raise exception => .raised exception
    | .return value => evalRuby functions environment value
end

theorem erased_preserved (functions : StaticCall) (environment : Environment) (expression : IRExpr) :
    evalIR functions environment expression = evalRuby functions environment (eraseIR expression) := by
  induction expression generalizing environment <;> simp [evalIR, evalRuby, eraseIR, *]

theorem eval_preserved (functions : StaticCall) (environment : Environment) (expression : KExpr) :
    evalK functions environment expression = evalIR functions environment (lower expression) := by
  induction expression generalizing environment <;> simp [evalK, evalIR, lower, *]

def accepts (functions : StaticCall) (environment : Environment) (expression : KExpr)
    (post : Outcome → Prop) : Prop :=
  post (evalRuby functions environment (eraseIR (lower expression)))

-- If the checker discharges a postcondition on erased Ruby, equality of the
-- complete Outcome values transports that result back to the K source term.
-- This covers normal values, declared raises, and invalid outcomes together.
theorem accepted_post_soundness
    (functions : StaticCall) (environment : Environment) (expression : KExpr)
    (post : Outcome → Prop)
    (haccepted : accepts functions environment expression post) :
    post (evalK functions environment expression) := by
  unfold accepts at haccepted
  rw [eval_preserved, erased_preserved]
  exact haccepted

namespace RubyVow.Soundness

structure Policy where
  requiredTargets : List String
  requiresTotal : Bool

inductive KType where
  | integer
  | boolean
  | nil
  | pair : KType → KType → KType
deriving Repr, DecidableEq

inductive HasValueType : Value → KType → Prop where
  | integer (value : Int) : HasValueType (.integer value) .integer
  | boolean (value : Bool) : HasValueType (.boolean value) .boolean
  | nil : HasValueType .nil .nil
  | pair {left right : Value} {leftType rightType : KType} :
      HasValueType left leftType → HasValueType right rightType →
      HasValueType (.pair left right) (.pair leftType rightType)

-- This source typing relation is independent of evalK. It covers closed,
-- recursion-free expressions built from literals, typed arithmetic/Boolean
-- operations, branches, pairs, projections, and return. Variables, bind, raise,
-- and calls are intentionally outside the non-invalid theorem: they require an
-- environment, exception, or call-signature typing relation.
inductive KTyped : KExpr → KType → Prop where
  | integer (value : Int) : KTyped (.integer value) .integer
  | boolean (value : Bool) : KTyped (.boolean value) .boolean
  | nil : KTyped .nil .nil
  | add {left right : KExpr} : KTyped left .integer → KTyped right .integer → KTyped (.add left right) .integer
  | subtract {left right : KExpr} : KTyped left .integer → KTyped right .integer → KTyped (.subtract left right) .integer
  | multiply {left right : KExpr} : KTyped left .integer → KTyped right .integer → KTyped (.multiply left right) .integer
  | negate {value : KExpr} : KTyped value .integer → KTyped (.negate value) .integer
  | equal {left right : KExpr} {leftType rightType : KType} :
      KTyped left leftType → KTyped right rightType → KTyped (.equal left right) .boolean
  | notEqual {left right : KExpr} {leftType rightType : KType} :
      KTyped left leftType → KTyped right rightType → KTyped (.notEqual left right) .boolean
  | less {left right : KExpr} : KTyped left .integer → KTyped right .integer → KTyped (.less left right) .boolean
  | lessEqual {left right : KExpr} : KTyped left .integer → KTyped right .integer → KTyped (.lessEqual left right) .boolean
  | greater {left right : KExpr} : KTyped left .integer → KTyped right .integer → KTyped (.greater left right) .boolean
  | greaterEqual {left right : KExpr} : KTyped left .integer → KTyped right .integer → KTyped (.greaterEqual left right) .boolean
  | not {value : KExpr} : KTyped value .boolean → KTyped (.not value) .boolean
  | andThen {left right : KExpr} : KTyped left .boolean → KTyped right .boolean → KTyped (.andThen left right) .boolean
  | orElse {left right : KExpr} : KTyped left .boolean → KTyped right .boolean → KTyped (.orElse left right) .boolean
  | branch {condition yes no : KExpr} {type : KType} :
      KTyped condition .boolean → KTyped yes type → KTyped no type → KTyped (.branch condition yes no) type
  | first {value : KExpr} {leftType rightType : KType} :
      KTyped value (.pair leftType rightType) → KTyped (.first value) leftType
  | second {value : KExpr} {leftType rightType : KType} :
      KTyped value (.pair leftType rightType) → KTyped (.second value) rightType
  | pair {left right : KExpr} {leftType rightType : KType} :
      KTyped left leftType → KTyped right rightType → KTyped (.pair left right) (.pair leftType rightType)
  | returned {value : KExpr} {type : KType} : KTyped value type → KTyped (.return value) type

theorem typed_k_evaluation_is_normal (functions : StaticCall) {source : KExpr} {type : KType}
    (typed : KTyped source type) : ∃ value, evalK functions [] source = .normal value ∧ HasValueType value type := by
  induction typed with
  | integer value => exact ⟨.integer value, rfl, .integer value⟩
  | boolean value => exact ⟨.boolean value, rfl, .boolean value⟩
  | nil => exact ⟨.nil, rfl, .nil⟩
  | add _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.integer (left + right), by simp [evalK, leftEval, rightEval], .integer _⟩
  | subtract _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.integer (left - right), by simp [evalK, leftEval, rightEval], .integer _⟩
  | multiply _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.integer (left * right), by simp [evalK, leftEval, rightEval], .integer _⟩
  | negate _ ih =>
      rcases ih with ⟨value, valueEval, valueType⟩
      cases valueType with
      | integer number => exact ⟨.integer (-number), by simp [evalK, valueEval], .integer _⟩
  | equal _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      exact ⟨.boolean (leftValue == rightValue), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | notEqual _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      exact ⟨.boolean (leftValue != rightValue), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | less _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left < right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | lessEqual _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left ≤ right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | greater _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left > right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | greaterEqual _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left ≥ right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | not _ ih =>
      rcases ih with ⟨value, valueEval, valueType⟩
      cases valueType with
      | boolean booleanValue =>
        refine ⟨.boolean (!booleanValue), ?_, .boolean _⟩
        by_cases hvalue : booleanValue <;> simp [evalK, valueEval, rubyTruthy, hvalue]
  | andThen _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | boolean left => cases rightType with
        | boolean right =>
          refine ⟨.boolean (left && right), ?_, .boolean _⟩
          by_cases hleft : left <;> by_cases hright : right <;>
            simp [evalK, leftEval, rightEval, rubyTruthy, hleft, hright]
  | orElse _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | boolean left => cases rightType with
        | boolean right =>
          refine ⟨.boolean (left || right), ?_, .boolean _⟩
          by_cases hleft : left <;> by_cases hright : right <;>
            simp [evalK, leftEval, rightEval, rubyTruthy, hleft, hright]
  | branch _ _ _ ihCondition ihYes ihNo =>
      rcases ihCondition with ⟨conditionValue, conditionEval, conditionType⟩
      cases conditionType with
      | boolean condition =>
        by_cases hcondition : condition
        · rcases ihYes with ⟨value, valueEval, valueType⟩
          exact ⟨value, by simp [evalK, conditionEval, rubyTruthy, hcondition, valueEval], valueType⟩
        · rcases ihNo with ⟨value, valueEval, valueType⟩
          exact ⟨value, by simp [evalK, conditionEval, rubyTruthy, hcondition, valueEval], valueType⟩
  | first _ ih =>
      rcases ih with ⟨value, valueEval, valueType⟩
      cases valueType with
      | pair leftType rightType => exact ⟨_, by simp [evalK, valueEval], leftType⟩
  | second _ ih =>
      rcases ih with ⟨value, valueEval, valueType⟩
      cases valueType with
      | pair leftType rightType => exact ⟨_, by simp [evalK, valueEval], rightType⟩
  | pair _ _ ihLeft ihRight =>
      rcases ihLeft with ⟨leftValue, leftEval, leftType⟩
      rcases ihRight with ⟨rightValue, rightEval, rightType⟩
      exact ⟨.pair leftValue rightValue, by simp [evalK, leftEval, rightEval], .pair leftType rightType⟩
  | returned _ ih => exact ih

abbrev TypeContext := String → Option KType

def emptyTypeContext : TypeContext := fun _ => none

def extendTypeContext (context : TypeContext) (name : String) (type : KType) : TypeContext :=
  fun candidate => if candidate = name then some type else context candidate

def HasTypedEnvironment (environment : Environment) (context : TypeContext) : Prop :=
  ∀ name type, context name = some type →
    ∃ value, lookup environment name = some value ∧ HasValueType value type

theorem lookup_assign_same (environment : Environment) (name : String) (value : Value) :
    lookup (assign environment name value) name = some value := by
  simp [lookup, assign]

theorem lookup_assign_ne (environment : Environment) (name candidate : String) (value : Value)
    (different : candidate ≠ name) :
    lookup (assign environment name value) candidate = lookup environment candidate := by
  have nameDifferent : name ≠ candidate := Ne.symm different
  simp [lookup, assign, nameDifferent]

theorem hasTypedEnvironment_assign (environment : Environment) (context : TypeContext)
    (name : String) (value : Value) (type : KType)
    (environmentTyped : HasTypedEnvironment environment context)
    (valueTyped : HasValueType value type) :
    HasTypedEnvironment (assign environment name value) (extendTypeContext context name type) := by
  intro candidate candidateType contextTyped
  by_cases sameName : candidate = name
  · subst candidate
    simp [extendTypeContext] at contextTyped
    subst candidateType
    exact ⟨value, lookup_assign_same environment name value, valueTyped⟩
  · have oldType : context candidate = some candidateType := by
      simpa [extendTypeContext, sameName] using contextTyped
    rcases environmentTyped candidate candidateType oldType with ⟨oldValue, oldLookup, oldTyped⟩
    exact ⟨oldValue, (lookup_assign_ne environment name candidate value sameName).trans oldLookup, oldTyped⟩

-- Contextual typing for the closed first-order K fragment. Calls and raises
-- remain outside this relation because they need explicit call signatures and
-- exceptional result typing. The context is independent of the evaluator.
inductive KTypedIn : TypeContext → KExpr → KType → Prop where
  | integer (context : TypeContext) (value : Int) : KTypedIn context (.integer value) .integer
  | boolean (context : TypeContext) (value : Bool) : KTypedIn context (.boolean value) .boolean
  | nil (context : TypeContext) : KTypedIn context .nil .nil
  | var (context : TypeContext) (name : String) (type : KType) :
      context name = some type → KTypedIn context (.variable name) type
  | bind (context : TypeContext) (name : String) (value body : KExpr) (valueType bodyType : KType) :
      KTypedIn context value valueType →
      KTypedIn (extendTypeContext context name valueType) body bodyType →
      KTypedIn context (.bind name value body) bodyType
  | add {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .integer → KTypedIn context right .integer →
      KTypedIn context (.add left right) .integer
  | subtract {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .integer → KTypedIn context right .integer →
      KTypedIn context (.subtract left right) .integer
  | multiply {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .integer → KTypedIn context right .integer →
      KTypedIn context (.multiply left right) .integer
  | negate {context : TypeContext} {value : KExpr} :
      KTypedIn context value .integer → KTypedIn context (.negate value) .integer
  | equal {context : TypeContext} {left right : KExpr} {leftType rightType : KType} :
      KTypedIn context left leftType → KTypedIn context right rightType →
      KTypedIn context (.equal left right) .boolean
  | notEqual {context : TypeContext} {left right : KExpr} {leftType rightType : KType} :
      KTypedIn context left leftType → KTypedIn context right rightType →
      KTypedIn context (.notEqual left right) .boolean
  | less {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .integer → KTypedIn context right .integer →
      KTypedIn context (.less left right) .boolean
  | lessEqual {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .integer → KTypedIn context right .integer →
      KTypedIn context (.lessEqual left right) .boolean
  | greater {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .integer → KTypedIn context right .integer →
      KTypedIn context (.greater left right) .boolean
  | greaterEqual {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .integer → KTypedIn context right .integer →
      KTypedIn context (.greaterEqual left right) .boolean
  | not {context : TypeContext} {value : KExpr} :
      KTypedIn context value .boolean → KTypedIn context (.not value) .boolean
  | andThen {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .boolean → KTypedIn context right .boolean →
      KTypedIn context (.andThen left right) .boolean
  | orElse {context : TypeContext} {left right : KExpr} :
      KTypedIn context left .boolean → KTypedIn context right .boolean →
      KTypedIn context (.orElse left right) .boolean
  | branch {context : TypeContext} {condition yes no : KExpr} {type : KType} :
      KTypedIn context condition .boolean → KTypedIn context yes type → KTypedIn context no type →
      KTypedIn context (.branch condition yes no) type
  | pair {context : TypeContext} {left right : KExpr} {leftType rightType : KType} :
      KTypedIn context left leftType → KTypedIn context right rightType →
      KTypedIn context (.pair left right) (.pair leftType rightType)
  | first {context : TypeContext} {value : KExpr} {leftType rightType : KType} :
      KTypedIn context value (.pair leftType rightType) → KTypedIn context (.first value) leftType
  | second {context : TypeContext} {value : KExpr} {leftType rightType : KType} :
      KTypedIn context value (.pair leftType rightType) → KTypedIn context (.second value) rightType
  | returned {context : TypeContext} {value : KExpr} {type : KType} :
      KTypedIn context value type → KTypedIn context (.return value) type

theorem typed_k_evaluation_is_normal_in (functions : StaticCall) {context : TypeContext}
    {source : KExpr} {type : KType} (typed : KTypedIn context source type) :
    ∀ environment, HasTypedEnvironment environment context →
      ∃ value, evalK functions environment source = .normal value ∧ HasValueType value type := by
  induction typed with
  | integer context value =>
      intro environment _
      exact ⟨.integer value, rfl, .integer value⟩
  | boolean context value =>
      intro environment _
      exact ⟨.boolean value, rfl, .boolean value⟩
  | nil context =>
      intro environment _
      exact ⟨.nil, rfl, .nil⟩
  | var context name type typeBound =>
      intro environment environmentTyped
      rcases environmentTyped name type typeBound with ⟨value, lookupValue, valueTyped⟩
      exact ⟨value, by simp [evalK, lookupValue], valueTyped⟩
  | bind context name value body valueType bodyType valueTyped bodyTyped valueIH bodyIH =>
      intro environment environmentTyped
      rcases valueIH environment environmentTyped with ⟨boundValue, valueEval, boundType⟩
      have extendedTyped := hasTypedEnvironment_assign environment context name boundValue valueType environmentTyped boundType
      rcases bodyIH (assign environment name boundValue) extendedTyped with ⟨result, bodyEval, resultType⟩
      exact ⟨result, by simp [evalK, valueEval, bodyEval], resultType⟩
  | add leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.integer (left + right), by simp [evalK, leftEval, rightEval], .integer _⟩
  | subtract leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.integer (left - right), by simp [evalK, leftEval, rightEval], .integer _⟩
  | multiply leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.integer (left * right), by simp [evalK, leftEval, rightEval], .integer _⟩
  | negate valueTyped valueIH =>
      intro environment environmentTyped
      rcases valueIH environment environmentTyped with ⟨value, valueEval, valueType⟩
      cases valueType with
      | integer number => exact ⟨.integer (-number), by simp [evalK, valueEval], .integer _⟩
  | equal leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      exact ⟨.boolean (leftValue == rightValue), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | notEqual leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      exact ⟨.boolean (leftValue != rightValue), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | less leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left < right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | lessEqual leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left ≤ right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | greater leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left > right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | greaterEqual leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | integer left => cases rightType with
        | integer right => exact ⟨.boolean (decide (left ≥ right)), by simp [evalK, leftEval, rightEval], .boolean _⟩
  | not valueTyped valueIH =>
      intro environment environmentTyped
      rcases valueIH environment environmentTyped with ⟨value, valueEval, valueType⟩
      cases valueType with
      | boolean booleanValue =>
        refine ⟨.boolean (!booleanValue), ?_, .boolean _⟩
        by_cases booleanIsTrue : booleanValue <;> simp [evalK, valueEval, rubyTruthy, booleanIsTrue]
  | andThen leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | boolean left => cases rightType with
        | boolean right =>
          refine ⟨.boolean (left && right), ?_, .boolean _⟩
          by_cases leftIsTrue : left <;> by_cases rightIsTrue : right <;>
            simp [evalK, leftEval, rightEval, rubyTruthy, leftIsTrue, rightIsTrue]
  | orElse leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      cases leftType with
      | boolean left => cases rightType with
        | boolean right =>
          refine ⟨.boolean (left || right), ?_, .boolean _⟩
          by_cases leftIsTrue : left <;> by_cases rightIsTrue : right <;>
            simp [evalK, leftEval, rightEval, rubyTruthy, leftIsTrue, rightIsTrue]
  | branch conditionTyped yesTyped noTyped conditionIH yesIH noIH =>
      intro environment environmentTyped
      rcases conditionIH environment environmentTyped with ⟨conditionValue, conditionEval, conditionType⟩
      cases conditionType with
      | boolean condition =>
        by_cases conditionIsTrue : condition
        · rcases yesIH environment environmentTyped with ⟨value, valueEval, valueType⟩
          exact ⟨value, by simp [evalK, conditionEval, rubyTruthy, conditionIsTrue, valueEval], valueType⟩
        · rcases noIH environment environmentTyped with ⟨value, valueEval, valueType⟩
          exact ⟨value, by simp [evalK, conditionEval, rubyTruthy, conditionIsTrue, valueEval], valueType⟩
  | pair leftTyped rightTyped leftIH rightIH =>
      intro environment environmentTyped
      rcases leftIH environment environmentTyped with ⟨leftValue, leftEval, leftType⟩
      rcases rightIH environment environmentTyped with ⟨rightValue, rightEval, rightType⟩
      exact ⟨.pair leftValue rightValue, by simp [evalK, leftEval, rightEval], .pair leftType rightType⟩
  | first valueTyped valueIH =>
      intro environment environmentTyped
      rcases valueIH environment environmentTyped with ⟨value, valueEval, valueType⟩
      cases valueType with
      | pair leftType rightType => exact ⟨_, by simp [evalK, valueEval], leftType⟩
  | second valueTyped valueIH =>
      intro environment environmentTyped
      rcases valueIH environment environmentTyped with ⟨value, valueEval, valueType⟩
      cases valueType with
      | pair leftType rightType => exact ⟨_, by simp [evalK, valueEval], rightType⟩
  | returned valueTyped valueIH =>
      intro environment environmentTyped
      exact valueIH environment environmentTyped

theorem typed_k_observation_total_unique (functions : StaticCall) {context : TypeContext}
    {source : KExpr} {type : KType} (typed : KTypedIn context source type)
    (environment : Environment) (environmentTyped : HasTypedEnvironment environment context) :
    ∃ value, evalK functions environment source = .normal value ∧ HasValueType value type ∧
      ∀ other, evalK functions environment source = .normal other → other = value := by
  rcases typed_k_evaluation_is_normal_in functions typed environment environmentTyped with
    ⟨value, evaluated, valueTyped⟩
  refine ⟨value, evaluated, valueTyped, ?_⟩
  intro other otherEvaluation
  rw [evaluated] at otherEvaluation
  exact (Outcome.normal.inj otherEvaluation).symm

theorem typed_ir_observation_total_unique (functions : StaticCall) {context : TypeContext}
    {source : KExpr} {type : KType} (typed : KTypedIn context source type)
    (environment : Environment) (environmentTyped : HasTypedEnvironment environment context) :
    ∃ value, evalIR functions environment (lower source) = .normal value ∧ HasValueType value type ∧
      ∀ other, evalIR functions environment (lower source) = .normal other → other = value := by
  rcases typed_k_observation_total_unique functions typed environment environmentTyped with
    ⟨value, evaluatedK, valueTyped, uniqueK⟩
  have correspondence := eval_preserved functions environment source
  refine ⟨value, ?_, valueTyped, ?_⟩
  · exact correspondence.symm.trans evaluatedK
  · intro other evaluatedIR
    apply uniqueK other
    exact correspondence.trans evaluatedIR

inductive KOutcomeType where
  | normal (valueType : KType)
  | raised (exception : String)
deriving Repr, DecidableEq

inductive HasTypedOutcome : Outcome → KOutcomeType → Prop where
  | normal {value : Value} {valueType : KType} :
      HasValueType value valueType → HasTypedOutcome (.normal value) (.normal valueType)
  | raised (exception : String) : HasTypedOutcome (.raised exception) (.raised exception)

structure KCallSignature where
  argumentType : KType
  outcomeType : KOutcomeType
deriving Repr, DecidableEq

abbrev KCallContext := String → Option KCallSignature

def CallsRespectTypes (functions : StaticCall) (signatures : KCallContext) : Prop :=
  ∀ name signature argument,
    signatures name = some signature → HasValueType argument signature.argumentType →
      HasTypedOutcome (functions name argument) signature.outcomeType

inductive KOutcomeTyped (context : TypeContext) (signatures : KCallContext) : KExpr → KOutcomeType → Prop where
  | normal {source : KExpr} {valueType : KType} :
      KTypedIn context source valueType → KOutcomeTyped context signatures source (.normal valueType)
  | raise (exception : String) :
      KOutcomeTyped context signatures (.raise exception) (.raised exception)
  | call (name : String) (argument : KExpr) {argumentType : KType} {outcomeType : KOutcomeType} :
      KTypedIn context argument argumentType →
      signatures name = some ⟨argumentType, outcomeType⟩ →
      KOutcomeTyped context signatures (.call name argument) outcomeType
  | bindRaised {name : String} {value body : KExpr} {exception : String} :
      KOutcomeTyped context signatures value (.raised exception) →
      KOutcomeTyped context signatures (.bind name value body) (.raised exception)
  | callArgumentRaised (name : String) {argument : KExpr} {exception : String} :
      KOutcomeTyped context signatures argument (.raised exception) →
      KOutcomeTyped context signatures (.call name argument) (.raised exception)
theorem typed_call_or_raise_evaluation_total_unique (functions : StaticCall) (signatures : KCallContext)
    (callsTyped : CallsRespectTypes functions signatures) {context : TypeContext}
    {source : KExpr} {outcomeType : KOutcomeType}
    (typed : KOutcomeTyped context signatures source outcomeType)
    (environment : Environment) (environmentTyped : HasTypedEnvironment environment context) :
    ∃ outcome, evalK functions environment source = outcome ∧ HasTypedOutcome outcome outcomeType ∧
      ∀ other, evalK functions environment source = other → other = outcome := by
  induction typed with
  | normal expressionTyped =>
      rcases typed_k_evaluation_is_normal_in functions expressionTyped environment environmentTyped with
        ⟨value, evaluated, valueTyped⟩
      refine ⟨.normal value, evaluated, .normal valueTyped, ?_⟩
      intro other otherEvaluation
      rw [evaluated] at otherEvaluation
      cases other with
      | normal otherValue =>
          have sameValue := Outcome.normal.inj otherEvaluation
          congr 1
          exact sameValue.symm
      | raised exception => cases otherEvaluation
      | invalid => cases otherEvaluation
  | raise exception =>
      refine ⟨.raised exception, rfl, .raised exception, ?_⟩
      intro other otherEvaluation
      exact otherEvaluation.symm

  | call name argumentExpr argumentTyped signatureTyped =>
      rcases typed_k_evaluation_is_normal_in functions argumentTyped environment environmentTyped with
        ⟨argument, argumentEval, argumentValueTyped⟩
      have resultTyped := callsTyped name _ argument signatureTyped argumentValueTyped
      have callEvaluation : evalK functions environment (.call name argumentExpr) = functions name argument := by
        simp [evalK, argumentEval]
      refine ⟨functions name argument, callEvaluation, resultTyped, ?_⟩
      intro other otherEvaluation
      rw [callEvaluation] at otherEvaluation
      exact otherEvaluation.symm
  | bindRaised inner innerIH =>
      rcases innerIH with
        ⟨outcome, evaluated, outcomeTyped, unique⟩
      cases outcomeTyped with
      | raised =>
          rename_i exception
          refine ⟨.raised exception, ?_, .raised exception, ?_⟩
          · simp [evalK, evaluated]
          · intro other otherEvaluation
            simp [evalK, evaluated] at otherEvaluation
            exact otherEvaluation.symm
  | callArgumentRaised name inner innerIH =>
      rcases innerIH with
        ⟨outcome, evaluated, outcomeTyped, unique⟩
      cases outcomeTyped with
      | raised =>
          rename_i exception
          refine ⟨.raised exception, ?_, .raised exception, ?_⟩
          · simp [evalK, evaluated]
          · intro other otherEvaluation
            simp [evalK, evaluated] at otherEvaluation
            exact otherEvaluation.symm

/-- Lowering preserves exact normal and exceptional outcomes for the typed
    compositional fragment (and, by the same evaluator equation, all K terms). -/
theorem typed_k_ir_outcome_correspond (functions : StaticCall) (environment : Environment)
    (source : KExpr) (outcome : Outcome) :
    evalK functions environment source = outcome ↔
      evalIR functions environment (lower source) = outcome := by
  rw [eval_preserved]

/-- Exceptions from a bind's value expression propagate without evaluating the body. -/
theorem typed_bind_raised_propagates (functions : StaticCall) (signatures : KCallContext)
    (callsTyped : CallsRespectTypes functions signatures) {context : TypeContext}
    {name : String} {value body : KExpr} {exception : String}
    (typed : KOutcomeTyped context signatures value (.raised exception))
    (environment : Environment) (environmentTyped : HasTypedEnvironment environment context) :
    evalK functions environment (.bind name value body) = .raised exception := by
  have bindTyped := KOutcomeTyped.bindRaised (name := name) (body := body) typed
  rcases typed_call_or_raise_evaluation_total_unique functions signatures callsTyped
      bindTyped environment environmentTyped with ⟨outcome, evaluated, outcomeTyped, _⟩
  cases outcomeTyped with
  | raised _ => exact evaluated

/-- A call propagates an exception raised while evaluating its argument. -/
theorem typed_call_argument_raised_propagates (functions : StaticCall) (signatures : KCallContext)
    (callsTyped : CallsRespectTypes functions signatures) {context : TypeContext}
    (name : String) {argument : KExpr} {exception : String}
    (typed : KOutcomeTyped context signatures argument (.raised exception))
    (environment : Environment) (environmentTyped : HasTypedEnvironment environment context) :
    evalK functions environment (.call name argument) = .raised exception := by
  have callTyped := KOutcomeTyped.callArgumentRaised name typed
  rcases typed_call_or_raise_evaluation_total_unique functions signatures callsTyped
      callTyped environment environmentTyped with ⟨outcome, evaluated, outcomeTyped, _⟩
  cases outcomeTyped with
  | raised _ => exact evaluated

def typedEchoContext : KCallContext := fun name =>
  if name = "echo_int" then some ⟨.integer, .normal .integer⟩ else none

def typedEchoFunction : StaticCall := fun name argument =>
  if name = "echo_int" then .normal argument else .invalid

theorem typedEchoFunction_respects : CallsRespectTypes typedEchoFunction typedEchoContext := by
  intro name signature argument hasSignature argumentTyped
  simp [typedEchoContext] at hasSignature
  rcases hasSignature with ⟨nameIsEcho, signatureIsEcho⟩
  subst name
  subst signature
  simp [typedEchoFunction, HasTypedOutcome.normal, argumentTyped]

theorem typed_echo_call_has_a_unique_typed_result :
    ∃ outcome, evalK typedEchoFunction [("input", .integer 8)]
      (.call "echo_int" (.variable "input")) = outcome ∧
      HasTypedOutcome outcome (.normal .integer) ∧
      ∀ other, evalK typedEchoFunction [("input", .integer 8)]
        (.call "echo_int" (.variable "input")) = other → other = outcome := by
  have argumentTyped : KTypedIn (extendTypeContext emptyTypeContext "input" .integer)
      (.variable "input") .integer := KTypedIn.var _ _ _ rfl
  have callTyped : KOutcomeTyped (extendTypeContext emptyTypeContext "input" .integer)
      typedEchoContext (.call "echo_int" (.variable "input")) (.normal .integer) :=
    KOutcomeTyped.call "echo_int" (.variable "input") argumentTyped rfl
  have environmentTyped : HasTypedEnvironment [("input", .integer 8)]
      (extendTypeContext emptyTypeContext "input" .integer) := by
    intro name type htype
    by_cases same : name = "input"
    · subst name
      simp [extendTypeContext] at htype
      subst type
      exact ⟨.integer 8, by simp [lookup], .integer 8⟩
    · simp [extendTypeContext, same, emptyTypeContext] at htype
  apply typed_call_or_raise_evaluation_total_unique typedEchoFunction typedEchoContext
    typedEchoFunction_respects callTyped [("input", .integer 8)] environmentTyped

def typedFailureContext : KCallContext := fun name =>
  if name = "fail_int" then some ⟨.integer, .raised "DomainError"⟩ else none

def typedFailureFunction : StaticCall := fun name _ =>
  if name = "fail_int" then .raised "DomainError" else .invalid

theorem typedFailureFunction_respects : CallsRespectTypes typedFailureFunction typedFailureContext := by
  intro name signature argument hasSignature _
  simp [typedFailureContext] at hasSignature
  rcases hasSignature with ⟨nameIsFailure, signatureIsFailure⟩
  subst name
  subst signature
  exact .raised "DomainError"

theorem typed_exceptional_call_has_a_unique_typed_exception :
    ∃ outcome, evalK typedFailureFunction [("input", .integer 8)]
      (.call "fail_int" (.variable "input")) = outcome ∧
      HasTypedOutcome outcome (.raised "DomainError") ∧
      ∀ other, evalK typedFailureFunction [("input", .integer 8)]
        (.call "fail_int" (.variable "input")) = other → other = outcome := by
  have argumentTyped : KTypedIn (extendTypeContext emptyTypeContext "input" .integer)
      (.variable "input") .integer := KTypedIn.var _ _ _ rfl
  have callTyped : KOutcomeTyped (extendTypeContext emptyTypeContext "input" .integer)
      typedFailureContext (.call "fail_int" (.variable "input")) (.raised "DomainError") :=
    KOutcomeTyped.call "fail_int" (.variable "input") argumentTyped rfl
  have environmentTyped : HasTypedEnvironment [("input", .integer 8)]
      (extendTypeContext emptyTypeContext "input" .integer) := by
    intro name type htype
    by_cases same : name = "input"
    · subst name
      simp [extendTypeContext] at htype
      subst type
      exact ⟨.integer 8, by simp [lookup], .integer 8⟩
    · simp [extendTypeContext, same, emptyTypeContext] at htype
  exact typed_call_or_raise_evaluation_total_unique typedFailureFunction typedFailureContext
    typedFailureFunction_respects callTyped [("input", .integer 8)] environmentTyped

theorem explicit_raise_has_a_unique_typed_exception :
    ∃ outcome, evalK typedEchoFunction [] (.raise "DomainError") = outcome ∧
      HasTypedOutcome outcome (.raised "DomainError") ∧
      ∀ other, evalK typedEchoFunction [] (.raise "DomainError") = other → other = outcome := by
  have typed : KOutcomeTyped emptyTypeContext typedEchoContext
      (.raise "DomainError") (.raised "DomainError") := KOutcomeTyped.raise "DomainError"
  have emptyTyped : HasTypedEnvironment [] emptyTypeContext := by
    intro name type impossible
    simp [emptyTypeContext] at impossible
  exact typed_call_or_raise_evaluation_total_unique typedEchoFunction typedEchoContext
    typedEchoFunction_respects typed [] emptyTyped

theorem typed_variable_and_binding_example_is_total :
    ∃ value, evalK (fun _ _ => .invalid) [("input", .integer 4)]
      (.bind "local" (.variable "input") (.add (.variable "local") (.integer 3))) = .normal value ∧
      HasValueType value .integer := by
  have typed : KTypedIn (extendTypeContext (fun _ => none) "input" .integer)
      (.bind "local" (.variable "input") (.add (.variable "local") (.integer 3))) .integer := by
    apply KTypedIn.bind (extendTypeContext (fun _ => none) "input" .integer) "local" (.variable "input")
      (.add (.variable "local") (.integer 3)) .integer .integer
    · exact KTypedIn.var _ _ _ rfl
    · apply KTypedIn.add
      · exact KTypedIn.var _ _ _ rfl
      · exact KTypedIn.integer _ 3
  have environmentTyped : HasTypedEnvironment [("input", .integer 4)]
      (extendTypeContext (fun _ => none) "input" .integer) := by
    intro name type htype
    by_cases same : name = "input"
    · subst name
      simp [extendTypeContext] at htype
      subst type
      exact ⟨.integer 4, by simp [lookup], .integer 4⟩
    · simp [extendTypeContext, same] at htype
  exact typed_k_evaluation_is_normal_in (fun _ _ => .invalid) typed _ environmentTyped

theorem unbound_variable_has_no_contextual_typing :
    ¬ KTypedIn emptyTypeContext (.variable "missing") .integer := by
  intro impossible
  cases impossible with
  | var context name type typeBound => simp [emptyTypeContext] at typeBound

theorem typed_integer_example_has_a_normal_observation :
    evalK (fun _ _ => .invalid) [] (.add (.integer 2) (.integer 3)) = .normal (.integer 5) := by
  rfl

theorem ill_typed_integer_add_has_no_derivation :
    ¬ KTyped (.add (.integer 1) (.boolean true)) .integer := by
  intro impossible
  cases impossible with
  | add _ rightTyped => cases rightTyped

inductive Contract where
  | withdraw
deriving Repr, DecidableEq

def observationsK (functions : StaticCall) (environment : Environment) (source : KExpr) : List Outcome :=
  [evalK functions environment source]

def observationsIR (functions : StaticCall) (environment : Environment) (body : IRExpr) : List Outcome :=
  [evalIR functions environment body]

def observationsRuby (functions : StaticCall) (environment : Environment) (body : RubyExpr) : List Outcome :=
  [evalRuby functions environment body]

/-- Every finite KExpr tree has exactly one modeled observation. This is totality
    of this recursion-free denotational fragment: StaticCall is a total Lean
    function and `invalid` is an explicit modeled outcome. It does not establish
    normal termination, successful typing, or correspondence for arbitrary Ruby. -/
theorem k_observations_total_unique (functions : StaticCall) (environment : Environment) (source : KExpr) :
    ∃ outcome, outcome ∈ observationsK functions environment source ∧
      ∀ other, other ∈ observationsK functions environment source → other = outcome := by
  refine ⟨evalK functions environment source, ?_, ?_⟩
  · simp [observationsK]
  · intro outcome observed
    exact List.mem_singleton.mp observed

theorem ir_observations_total_unique (functions : StaticCall) (environment : Environment) (body : IRExpr) :
    ∃ outcome, outcome ∈ observationsIR functions environment body ∧
      ∀ other, other ∈ observationsIR functions environment body → other = outcome := by
  refine ⟨evalIR functions environment body, ?_, ?_⟩
  · simp [observationsIR]
  · intro outcome observed
    exact List.mem_singleton.mp observed

theorem ruby_observations_total_unique (functions : StaticCall) (environment : Environment) (body : RubyExpr) :
    ∃ outcome, outcome ∈ observationsRuby functions environment body ∧
      ∀ other, other ∈ observationsRuby functions environment body → other = outcome := by
  refine ⟨evalRuby functions environment body, ?_, ?_⟩
  · simp [observationsRuby]
  · intro outcome observed
    exact List.mem_singleton.mp observed

theorem k_ir_observations_correspond (functions : StaticCall) (environment : Environment) (source : KExpr) :
    observationsK functions environment source = observationsIR functions environment (lower source) := by
  simp [observationsK, observationsIR, eval_preserved]

theorem k_ruby_observations_correspond (functions : StaticCall) (environment : Environment) (source : KExpr) :
    observationsK functions environment source = observationsRuby functions environment (eraseIR (lower source)) := by
  simp [observationsK, observationsRuby, eval_preserved, erased_preserved]

theorem invalid_is_still_a_unique_observation (functions : StaticCall) :
    observationsK functions [] (.variable "unbound") = [.invalid] := by
  simp [observationsK, evalK, lookup]

def terminates (functions : StaticCall) (environment : Environment) (body : IRExpr) : Prop :=
  ∃ outcome, evalIR functions environment body = outcome

def intAt (environment : Environment) (name : String) : Int :=
  match lookup environment name with
  | some (.integer value) => value
  | _ => 0

def admitted (environment : Environment) : Prop :=
  ∃ balance amount : Int,
    lookup environment "balance" = some (.integer balance) ∧
    lookup environment "amount" = some (.integer amount)

def pre (contract : Contract) (environment : Environment) : Prop :=
  match contract with
  | .withdraw =>
      intAt environment "balance" >= 0 ∧
      intAt environment "amount" > 0 ∧
      intAt environment "amount" ≤ intAt environment "balance"

def allowed (contract : Contract) (environment : Environment) (outcome : Outcome) : Prop :=
  match contract, outcome with
  | .withdraw, .normal (.integer result) =>
      result = intAt environment "balance" - intAt environment "amount" ∧ result >= 0
  | _, _ => False

def withdrawSource : KExpr :=
  .subtract (.variable "balance") (.variable "amount")

def withdrawBody : IRExpr := lower withdrawSource

def withdrawFunctions : StaticCall := fun _ _ => .invalid

def withdrawPolicy : Policy := {
  requiredTargets := ["Account.withdraw"]
  requiresTotal := true
}

def withdrawContract : Contract := .withdraw

structure Evidence where
  targetKeys : List String
deriving Repr, DecidableEq

def covers (policy : Policy) (evidence : Evidence) : Prop :=
  evidence.targetKeys = policy.requiredTargets ∧ policy.requiredTargets.Nodup ∧ policy.requiredTargets ≠ []

def accept (policy : Policy) (source : KExpr) (contract : Contract) (body : IRExpr) (evidence : Evidence) : Bool :=
  decide (policy.requiredTargets = ["Account.withdraw"] ∧
    policy.requiresTotal = true ∧
    source = withdrawSource ∧
    contract = .withdraw ∧
    body = withdrawBody ∧
    evidence.targetKeys = policy.requiredTargets ∧
    policy.requiredTargets.Nodup)

theorem accept_sound
    (functions : StaticCall) (policy : Policy) (source : KExpr) (contract : Contract) (body : IRExpr)
    (evidence : Evidence)
    (haccepted : accept policy source contract body evidence = true) :
    covers policy evidence ∧
    (∃ environment, admitted environment ∧ pre contract environment) ∧
    (∀ environment, admitted environment → pre contract environment →
      (observationsK functions environment source = observationsIR functions environment body ∧
       (∀ outcome, outcome ∈ observationsIR functions environment body → allowed contract environment outcome) ∧
       (policy.requiresTotal = true → terminates functions environment body))) := by
  have hcheck : policy.requiredTargets = ["Account.withdraw"] ∧ policy.requiresTotal = true ∧
      source = withdrawSource ∧ contract = .withdraw ∧ body = withdrawBody ∧
      evidence.targetKeys = policy.requiredTargets ∧ policy.requiredTargets.Nodup := of_decide_eq_true haccepted
  rcases hcheck with ⟨htarget, htotal, hsource, hcontract, hbody, hkeys, hnodup⟩
  have hcoverage : covers policy evidence := by
    refine ⟨hkeys, hnodup, ?_⟩
    rw [htarget]
    simp
  constructor
  · exact hcoverage
  constructor
  · refine ⟨[("balance", .integer 2), ("amount", .integer 1)], ?_, ?_⟩
    · exact ⟨2, 1, rfl, rfl⟩
    · simp [pre, intAt, lookup]
  · intro environment hadmitted hpre
    constructor
    · rw [hsource, hbody]
      simpa [observationsK, observationsIR, withdrawBody] using
        (eval_preserved functions environment withdrawSource)
    constructor
    · intro outcome observed
      rw [hbody] at observed
      rw [hcontract] at hpre ⊢
      have houtcome : outcome = evalIR functions environment withdrawBody := List.mem_singleton.mp observed
      subst outcome
      rcases hadmitted with ⟨balance, amount, hbalance, hamount⟩
      rcases hpre with ⟨hnonnegative, hpositive, hbounded⟩
      simp [intAt, hbalance, hamount] at hnonnegative hpositive hbounded
      simp [allowed, withdrawBody, withdrawSource, lower, evalIR, intAt, hbalance, hamount]
      omega
    · intro _
      exact ⟨evalIR functions environment body, rfl⟩

inductive KShape where
  | integer | boolean | nil
  | pair : KShape → KShape → KShape
deriving Repr, DecidableEq

-- Full-K certificate boundary. Unlike the minimal withdraw checker above,
-- this interface accepts any K constructor. The executable guard checks exact
-- target coverage and exact `lower` output identity; Lean then checks the
-- certificate terms against the concrete policy, source AST, contract, and
-- output AST types below.
structure FullKPolicy where
  requiredTargets : List String
  parameterShapes : List (String × KShape)
  admitted : Environment → Prop
  requiresTotal : Bool

-- Contracts crossing the protected boundary are syntax, not caller supplied
-- predicates.  The checker evaluates this closed K expression language.
structure FullKContract where
  preconditions : List KExpr
  ensures : List KExpr
  fails : List String
  ensuresOn : List (String × List KExpr)
deriving Repr, DecidableEq

def contractFormula (functions : StaticCall) (environment : Environment) (formula : KExpr) : Prop :=
  evalK functions environment formula = .normal (.boolean true)

def contractFormulas (functions : StaticCall) (environment : Environment) (formulas : List KExpr) : Prop :=
  ∀ formula, formula ∈ formulas → contractFormula functions environment formula

def fullKPre (functions : StaticCall) (contract : FullKContract) (environment : Environment) : Prop :=
  contractFormulas functions environment contract.preconditions

def fullKAllowed (functions : StaticCall) (contract : FullKContract)
    (environment : Environment) (outcome : Outcome) : Prop :=
  match outcome with
  | .normal value =>
      contract.ensures.length > 0 ∧
      contractFormulas functions (assign environment "result" value) contract.ensures
  | .raised exception =>
      exception ∈ contract.fails ∧
      (∃ formulas, (exception, formulas) ∈ contract.ensuresOn ∧
        contractFormulas functions environment formulas)
  | .invalid => False

def valueMatchesShape : KShape → Value → Prop
  | .integer, .integer _ => True
  | .boolean, .boolean _ => True
  | .nil, .nil => True
  | .pair left right, .pair first second => valueMatchesShape left first ∧ valueMatchesShape right second
  | _, _ => False

def bindingsMatchShapes : List (String × KShape) → Environment → Prop
  | [], [] => True
  | (name, shape) :: expected, (actual, value) :: environment =>
      name = actual ∧ valueMatchesShape shape value ∧ bindingsMatchShapes expected environment
  | _, _ => False

structure FullKCertificate (functions : StaticCall) (policy : FullKPolicy)
    (source : KExpr) (contract : FullKContract) (body : IRExpr) where
  targetKeys : List String
  admissionExact : ∀ environment,
    policy.admitted environment ↔ bindingsMatchShapes policy.parameterShapes environment
  contractAllowed : ∀ environment, policy.admitted environment → fullKPre functions contract environment →
    ∀ outcome, outcome ∈ observationsIR functions environment body → fullKAllowed functions contract environment outcome
  nonVacuous : ∃ environment, policy.admitted environment ∧ fullKPre functions contract environment
  totality : ∀ environment, policy.admitted environment → fullKPre functions contract environment →
    terminates functions environment body

def fullKCovers {functions : StaticCall} {source : KExpr} {contract : FullKContract} {body : IRExpr}
    (policy : FullKPolicy) (certificate : FullKCertificate functions policy source contract body) : Prop :=
  certificate.targetKeys = policy.requiredTargets ∧ policy.requiredTargets.Nodup ∧ policy.requiredTargets ≠ []

def fullKAccept {functions : StaticCall} (policy : FullKPolicy)
    (expectedTargets : List String) (expectedSource : KExpr) (expectedContract : FullKContract)
    (expectedShapes : List (String × KShape)) (expectedTotal : Bool)
    (source : KExpr) (contract : FullKContract) (body : IRExpr)
    (certificate : FullKCertificate functions policy source contract body) : Bool :=
  decide (certificate.targetKeys = policy.requiredTargets ∧
    policy.requiredTargets = expectedTargets ∧ policy.parameterShapes = expectedShapes ∧
    policy.requiresTotal = expectedTotal ∧ source = expectedSource ∧ contract = expectedContract ∧
    policy.requiredTargets.Nodup ∧ policy.requiredTargets ≠ [] ∧ body = lower source)

theorem fullK_accept_sound
    (functions : StaticCall) (policy : FullKPolicy) (source : KExpr)
    (contract : FullKContract) (body : IRExpr)
    (expectedTargets : List String) (expectedSource : KExpr) (expectedContract : FullKContract)
    (expectedShapes : List (String × KShape)) (expectedTotal : Bool)
    (certificate : FullKCertificate functions policy source contract body)
    (haccepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal source contract body certificate = true) :
    fullKCovers policy certificate ∧
    (∃ environment, policy.admitted environment ∧ fullKPre functions contract environment) ∧
    (∀ environment, policy.admitted environment → fullKPre functions contract environment →
      (observationsK functions environment source = observationsIR functions environment body ∧
       (∀ outcome, outcome ∈ observationsIR functions environment body → fullKAllowed functions contract environment outcome) ∧
       (policy.requiresTotal = true → terminates functions environment body))) := by
  have hcheck : certificate.targetKeys = policy.requiredTargets ∧
      policy.requiredTargets = expectedTargets ∧ policy.parameterShapes = expectedShapes ∧
      policy.requiresTotal = expectedTotal ∧ source = expectedSource ∧ contract = expectedContract ∧
      policy.requiredTargets.Nodup ∧ policy.requiredTargets ≠ [] ∧ body = lower source :=
    of_decide_eq_true haccepted
  rcases hcheck with ⟨hkeys, htargets, hshapes, htotal, hsource, hcontract, hnodup, hnonempty, hbody⟩
  constructor
  · exact ⟨hkeys, hnodup, hnonempty⟩
  constructor
  · exact certificate.nonVacuous
  · intro environment hadmitted hpre
    constructor
    · rw [hbody]
      simpa [observationsK, observationsIR] using (eval_preserved functions environment source)
    constructor
    · intro outcome observed
      exact certificate.contractAllowed environment hadmitted hpre outcome observed
    · intro _
      exact certificate.totality environment hadmitted hpre

/-- Every accepted full-K certificate has one concrete observation, and the
    K, lowered IR, and erased Ruby observation sets are the same.  The
    accepted contract permits every such outcome and rules out model-invalid
    exits; required totality is preserved as well. -/
theorem fullK_accept_three_way_observation_correspondence
    (functions : StaticCall) (policy : FullKPolicy) (source : KExpr)
    (contract : FullKContract) (body : IRExpr)
    (expectedTargets : List String) (expectedSource : KExpr) (expectedContract : FullKContract)
    (expectedShapes : List (String × KShape)) (expectedTotal : Bool)
    (certificate : FullKCertificate functions policy source contract body)
    (haccepted : fullKAccept policy expectedTargets expectedSource expectedContract expectedShapes expectedTotal source contract body certificate = true) :
    fullKCovers policy certificate ∧
    (∃ environment, policy.admitted environment ∧ fullKPre functions contract environment) ∧
    (∀ environment, policy.admitted environment → fullKPre functions contract environment →
      (observationsK functions environment source = observationsIR functions environment body ∧
       observationsIR functions environment body =
         observationsRuby functions environment (eraseIR (lower source)) ∧
       (∃ outcome, outcome ∈ observationsK functions environment source ∧
         ∀ other, other ∈ observationsK functions environment source → other = outcome) ∧
       (∃ outcome, outcome ∈ observationsIR functions environment body ∧
         ∀ other, other ∈ observationsIR functions environment body → other = outcome) ∧
       (∃ outcome, outcome ∈ observationsRuby functions environment (eraseIR (lower source)) ∧
         ∀ other, other ∈ observationsRuby functions environment (eraseIR (lower source)) → other = outcome) ∧
       (∀ outcome, outcome ∈ observationsK functions environment source →
         fullKAllowed functions contract environment outcome) ∧
       Outcome.invalid ∉ observationsK functions environment source ∧
       (policy.requiresTotal = true → terminates functions environment body))) := by
  have hs := fullK_accept_sound functions policy source contract body expectedTargets expectedSource
    expectedContract expectedShapes expectedTotal certificate haccepted
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro environment hadmitted hpre
  have hbase := hs.2.2 environment hadmitted hpre
  have hkir : observationsK functions environment source = observationsIR functions environment body := hbase.1
  have hiruby : observationsIR functions environment body =
      observationsRuby functions environment (eraseIR (lower source)) := by
    rw [← hkir]
    exact k_ruby_observations_correspond functions environment source
  have hkUnique := k_observations_total_unique functions environment source
  have hiUnique := ir_observations_total_unique functions environment body
  have hrUnique := ruby_observations_total_unique functions environment (eraseIR (lower source))
  refine ⟨hkir, hiruby, hkUnique, hiUnique, hrUnique, ?_, ?_, ?_⟩
  · intro outcome observed
    exact hbase.2.1 outcome (by rw [← hkir]; exact observed)
  · intro invalidObserved
    have allowedInvalid := hbase.2.1 Outcome.invalid (by rw [← hkir]; exact invalidObserved)
    simp [fullKAllowed] at allowedInvalid
  · exact hbase.2.2

def withdrawPositiveEnvironment : Environment :=
  [("balance", .integer 2), ("amount", .integer 1)]

def withdrawPositiveEvidence : Evidence := { targetKeys := ["Account.withdraw"] }

theorem withdraw_positive_accepted :
    accept withdrawPolicy withdrawSource withdrawContract withdrawBody withdrawPositiveEvidence = true := by
  rfl

theorem withdraw_positive_is_sound :
    covers withdrawPolicy withdrawPositiveEvidence ∧
    (∃ environment, admitted environment ∧ pre withdrawContract environment) ∧
    (∀ environment, admitted environment → pre withdrawContract environment →
      ∀ outcome, outcome ∈ observationsIR withdrawFunctions environment withdrawBody →
        allowed withdrawContract environment outcome) := by
  have h := accept_sound withdrawFunctions withdrawPolicy withdrawSource withdrawContract withdrawBody
    withdrawPositiveEvidence withdraw_positive_accepted
  constructor
  · exact h.1
  constructor
  · exact h.2.1
  · intro environment hadmitted hpre outcome houtcome
    exact (h.2.2 environment hadmitted hpre).2.1 outcome houtcome

end RubyVow.Soundness
