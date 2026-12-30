import Std

set_option autoImplicit false

inductive Value where
  | integer : Int → Value
  | boolean : Bool → Value
  | nil : Value
  | pair : Value → Value → Value
deriving Repr, DecidableEq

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
  (name, value) :: environment.filter (fun binding => binding.1 != name)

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
      | .normal (.boolean result) => .normal (.boolean (!result))
      | .raised name => .raised name
      | _ => .invalid
    | .andThen left right => match evalK functions environment left with
      | .normal (.boolean false) => .normal (.boolean false)
      | .normal (.boolean true) => evalK functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .orElse left right => match evalK functions environment left with
      | .normal (.boolean true) => .normal (.boolean true)
      | .normal (.boolean false) => evalK functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .branch condition yes no => match evalK functions environment condition with
      | .normal (.boolean true) => evalK functions environment yes
      | .normal (.boolean false) => evalK functions environment no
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
      | .normal (.boolean result) => .normal (.boolean (!result))
      | .raised name => .raised name
      | _ => .invalid
    | .andThen left right => match evalIR functions environment left with
      | .normal (.boolean false) => .normal (.boolean false)
      | .normal (.boolean true) => evalIR functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .orElse left right => match evalIR functions environment left with
      | .normal (.boolean true) => .normal (.boolean true)
      | .normal (.boolean false) => evalIR functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .branch condition yes no => match evalIR functions environment condition with
      | .normal (.boolean true) => evalIR functions environment yes
      | .normal (.boolean false) => evalIR functions environment no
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
      | .normal (.boolean result) => .normal (.boolean (!result))
      | .raised name => .raised name
      | _ => .invalid
    | .andThen left right => match evalRuby functions environment left with
      | .normal (.boolean false) => .normal (.boolean false)
      | .normal (.boolean true) => evalRuby functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .orElse left right => match evalRuby functions environment left with
      | .normal (.boolean true) => .normal (.boolean true)
      | .normal (.boolean false) => evalRuby functions environment right
      | .raised name => .raised name
      | _ => .invalid
    | .branch condition yes no => match evalRuby functions environment condition with
      | .normal (.boolean true) => evalRuby functions environment yes
      | .normal (.boolean false) => evalRuby functions environment no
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
