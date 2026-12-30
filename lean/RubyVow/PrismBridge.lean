import RubyVow.KSemantics

namespace RubyVow.PrismBridge

inductive NodeTag where
  | sequence | bind | integer | boolean | nil | variable
  | add | subtract | multiply | negate
  | equal | notEqual | less | lessEqual | greater | greaterEqual
  | not | andThen | orElse | branch | first | second | pair
  | call | raise | return | unsupported
deriving Repr, DecidableEq

inductive BridgeExpr where
  | integer (value : Int)
  | boolean (value : Bool)
  | nil
  | variable (name : String)
  | sequence (name : String) (value body : BridgeExpr)
  | add (left right : BridgeExpr)
  | subtract (left right : BridgeExpr)
  | multiply (left right : BridgeExpr)
  | negate (value : BridgeExpr)
  | equal (left right : BridgeExpr)
  | notEqual (left right : BridgeExpr)
  | less (left right : BridgeExpr)
  | lessEqual (left right : BridgeExpr)
  | greater (left right : BridgeExpr)
  | greaterEqual (left right : BridgeExpr)
  | not (value : BridgeExpr)
  | andThen (left right : BridgeExpr)
  | orElse (left right : BridgeExpr)
  | branch (condition yes no : BridgeExpr)
  | first (value : BridgeExpr)
  | second (value : BridgeExpr)
  | pair (left right : BridgeExpr)
  | call (name : String) (argument : BridgeExpr)
  | raise (exception : String)
  | return (value : BridgeExpr)
deriving Repr, DecidableEq

def NodeTag.supported : NodeTag → Bool
  | .unsupported => false
  | _ => true

def astTag : BridgeExpr → NodeTag
  | .integer _ => .integer
  | .boolean _ => .boolean
  | .nil => .nil
  | .variable _ => .variable
  | .sequence _ _ _ => .sequence
  | .add _ _ => .add
  | .subtract _ _ => .subtract
  | .multiply _ _ => .multiply
  | .negate _ => .negate
  | .equal _ _ => .equal
  | .notEqual _ _ => .notEqual
  | .less _ _ => .less
  | .lessEqual _ _ => .lessEqual
  | .greater _ _ => .greater
  | .greaterEqual _ _ => .greaterEqual
  | .not _ => .not
  | .andThen _ _ => .andThen
  | .orElse _ _ => .orElse
  | .branch _ _ _ => .branch
  | .first _ => .first
  | .second _ => .second
  | .pair _ _ => .pair
  | .call _ _ => .call
  | .raise _ => .raise
  | .return _ => .return

def kTag (expression : BridgeExpr) : NodeTag :=
  match expression with
  | .sequence _ _ _ => .bind
  | _ => astTag expression

def payload : BridgeExpr → String
  | .integer value => toString value
  | .boolean true => "true"
  | .boolean false => "false"
  | .nil => "nil"
  | .variable name => name
  | .sequence name _ _ => name
  | .add _ _ => "+"
  | .subtract _ _ => "-"
  | .multiply _ _ => "*"
  | .negate _ => "-@"
  | .equal _ _ => "=="
  | .notEqual _ _ => "!="
  | .less _ _ => "<"
  | .lessEqual _ _ => "<="
  | .greater _ _ => ">"
  | .greaterEqual _ _ => ">="
  | .not _ => "!"
  | .andThen _ _ => "&&"
  | .orElse _ _ => "||"
  | .branch _ _ _ => "if"
  | .first _ => "first"
  | .second _ => "second"
  | .pair _ _ => "pair"
  | .call name _ => name
  | .raise exception => exception
  | .return _ => "return"

def children : BridgeExpr → List BridgeExpr
  | .integer _ | .boolean _ | .nil | .variable _ | .raise _ => []
  | .sequence _ value body => [value, body]
  | .add left right | .subtract left right | .multiply left right
  | .equal left right | .notEqual left right | .less left right | .lessEqual left right
  | .greater left right | .greaterEqual left right | .andThen left right
  | .orElse left right | .pair left right => [left, right]
  | .negate value | .not value | .first value | .second value | .return value => [value]
  | .branch condition yes no => [condition, yes, no]
  | .call _ argument => [argument]

def toK : BridgeExpr → _root_.KExpr
  | .integer value => .integer value
  | .boolean value => .boolean value
  | .nil => .nil
  | .variable name => .variable name
  | .sequence name value body => .bind name (toK value) (toK body)
  | .add left right => .add (toK left) (toK right)
  | .subtract left right => .subtract (toK left) (toK right)
  | .multiply left right => .multiply (toK left) (toK right)
  | .negate value => .negate (toK value)
  | .equal left right => .equal (toK left) (toK right)
  | .notEqual left right => .notEqual (toK left) (toK right)
  | .less left right => .less (toK left) (toK right)
  | .lessEqual left right => .lessEqual (toK left) (toK right)
  | .greater left right => .greater (toK left) (toK right)
  | .greaterEqual left right => .greaterEqual (toK left) (toK right)
  | .not value => .not (toK value)
  | .andThen left right => .andThen (toK left) (toK right)
  | .orElse left right => .orElse (toK left) (toK right)
  | .branch condition yes no => .branch (toK condition) (toK yes) (toK no)
  | .first value => .first (toK value)
  | .second value => .second (toK value)
  | .pair left right => .pair (toK left) (toK right)
  | .call name argument => .call name (toK argument)
  | .raise exception => .raise exception
  | .return value => .return (toK value)

structure NodeRow where
  path : List Nat
  childPaths : List (List Nat)
  astTag : NodeTag
  kTag : NodeTag
  irTag : NodeTag
  outputTag : NodeTag
  payload : String
deriving Repr, DecidableEq

def rowAt (path : List Nat) (expression : BridgeExpr) : NodeRow :=
  let childExpressions := children expression
  let row := {
    path := path,
    childPaths := (List.range childExpressions.length).map (fun index => path ++ [index]),
    astTag := astTag expression,
    kTag := kTag expression,
    irTag := kTag expression,
    outputTag := astTag expression,
    payload := payload expression
  }
  row

def flattenAt (path : List Nat) : BridgeExpr → List NodeRow
  | expression@(.integer _) => [rowAt path expression]
  | expression@(.boolean _) => [rowAt path expression]
  | expression@(.nil) => [rowAt path expression]
  | expression@(.variable _) => [rowAt path expression]
  | expression@(.raise _) => [rowAt path expression]
  | expression@(.sequence _ value body) => rowAt path expression :: (flattenAt (path ++ [0]) value ++ flattenAt (path ++ [1]) body)
  | expression@(.add left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.subtract left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.multiply left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.negate value) => rowAt path expression :: flattenAt (path ++ [0]) value
  | expression@(.equal left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.notEqual left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.less left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.lessEqual left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.greater left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.greaterEqual left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.not value) => rowAt path expression :: flattenAt (path ++ [0]) value
  | expression@(.andThen left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.orElse left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.branch condition yes no) => rowAt path expression :: (flattenAt (path ++ [0]) condition ++ flattenAt (path ++ [1]) yes ++ flattenAt (path ++ [2]) no)
  | expression@(.first value) => rowAt path expression :: flattenAt (path ++ [0]) value
  | expression@(.second value) => rowAt path expression :: flattenAt (path ++ [0]) value
  | expression@(.pair left right) => rowAt path expression :: (flattenAt (path ++ [0]) left ++ flattenAt (path ++ [1]) right)
  | expression@(.call _ argument) => rowAt path expression :: flattenAt (path ++ [0]) argument
  | expression@(.return value) => rowAt path expression :: flattenAt (path ++ [0]) value

def flatten (expression : BridgeExpr) : List NodeRow := flattenAt [] expression

structure TranslationCertificate where
  source : BridgeExpr
  output : BridgeExpr
  sourceK : _root_.KExpr
  outputIR : _root_.IRExpr
  rows : List NodeRow
deriving Repr, DecidableEq

def certificateValid (certificate : TranslationCertificate) : Prop :=
  certificate.source = certificate.output ∧
  toK certificate.source = certificate.sourceK ∧
  _root_.lower (toK certificate.output) = certificate.outputIR ∧
  certificate.rows = flatten certificate.source ∧
  certificate.rows = flatten certificate.output ∧
  certificate.rows ≠ []

theorem translation_certificate_sound (certificate : TranslationCertificate)
    (hvalid : certificateValid certificate) (functions : _root_.StaticCall)
    (environment : _root_.Environment) :
    _root_.evalK functions environment certificate.sourceK =
      _root_.evalIR functions environment certificate.outputIR ∧
    _root_.evalIR functions environment certificate.outputIR =
      _root_.evalRuby functions environment (_root_.eraseIR certificate.outputIR) := by
  have same : certificate.source = certificate.output := hvalid.1
  have sourceK : toK certificate.source = certificate.sourceK := hvalid.2.1
  have outputIR : _root_.lower (toK certificate.output) = certificate.outputIR := hvalid.2.2.1
  constructor
  · rw [← sourceK, ← outputIR, same]
    exact _root_.eval_preserved functions environment (toK certificate.output)
  · exact _root_.erased_preserved functions environment certificate.outputIR

end RubyVow.PrismBridge
