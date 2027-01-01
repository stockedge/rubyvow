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
  | .negate _ => "-"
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

/-- Structural interpretation of the independently reparsed generated AST in
    the closed Ruby expression model. This map is intentionally exhaustive over
    BridgeExpr; unsupported Prism syntax never reaches this datatype. -/
def toRuby : BridgeExpr → _root_.RubyExpr
  | .integer value => .integer value
  | .boolean value => .boolean value
  | .nil => .nil
  | .variable name => .variable name
  | .sequence name value body => .bind name (toRuby value) (toRuby body)
  | .add left right => .add (toRuby left) (toRuby right)
  | .subtract left right => .subtract (toRuby left) (toRuby right)
  | .multiply left right => .multiply (toRuby left) (toRuby right)
  | .negate value => .negate (toRuby value)
  | .equal left right => .equal (toRuby left) (toRuby right)
  | .notEqual left right => .notEqual (toRuby left) (toRuby right)
  | .less left right => .less (toRuby left) (toRuby right)
  | .lessEqual left right => .lessEqual (toRuby left) (toRuby right)
  | .greater left right => .greater (toRuby left) (toRuby right)
  | .greaterEqual left right => .greaterEqual (toRuby left) (toRuby right)
  | .not value => .not (toRuby value)
  | .andThen left right => .andThen (toRuby left) (toRuby right)
  | .orElse left right => .orElse (toRuby left) (toRuby right)
  | .branch condition yes no => .branch (toRuby condition) (toRuby yes) (toRuby no)
  | .first value => .first (toRuby value)
  | .second value => .second (toRuby value)
  | .pair left right => .pair (toRuby left) (toRuby right)
  | .call name argument => .call name (toRuby argument)
  | .raise exception => .raise exception
  | .return value => .return (toRuby value)

/-- The K lowering and IR erasure agree structurally with the direct generated
    AST interpretation for every admitted BridgeExpr constructor. -/
theorem erased_lower_toRuby (expression : BridgeExpr) :
    _root_.eraseIR (_root_.lower (toK expression)) = toRuby expression := by
  induction expression <;> simp [toK, toRuby, _root_.lower, _root_.eraseIR, *]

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

/-- The independently represented source and generated-AST terms have the same
    modeled observation after the checked source-to-K and generated-AST-to-IR
    derivations are composed. `evalRuby` is RubyVow's closed erased-IR model;
    this theorem does not establish correspondence with arbitrary CRuby code. -/
theorem translation_certificate_source_generated_ast_observations
    (certificate : TranslationCertificate)
    (hvalid : certificateValid certificate) (functions : _root_.StaticCall)
    (environment : _root_.Environment) :
    _root_.RubyVow.Soundness.observationsK functions environment certificate.sourceK =
      _root_.RubyVow.Soundness.observationsRuby functions environment (toRuby certificate.output) := by
  rcases translation_certificate_sound certificate hvalid functions environment with
    ⟨sourceToIR, irToErasure⟩
  have lowered : _root_.lower (toK certificate.output) = certificate.outputIR := hvalid.2.2.1
  have erasureIsGeneratedAst : _root_.eraseIR certificate.outputIR = toRuby certificate.output := by
    rw [← lowered]
    exact erased_lower_toRuby certificate.output
  have sourceToGeneratedAst :
      _root_.evalK functions environment certificate.sourceK =
        _root_.evalRuby functions environment (toRuby certificate.output) := by
    calc
      _root_.evalK functions environment certificate.sourceK =
          _root_.evalIR functions environment certificate.outputIR := sourceToIR
      _ = _root_.evalRuby functions environment (_root_.eraseIR certificate.outputIR) := irToErasure
      _ = _root_.evalRuby functions environment (toRuby certificate.output) :=
          congrArg (_root_.evalRuby functions environment) erasureIsGeneratedAst
  unfold _root_.RubyVow.Soundness.observationsK _root_.RubyVow.Soundness.observationsRuby
  exact congrArg (fun outcome => [outcome]) sourceToGeneratedAst

/-- Compose the independent AST translation certificate with the full-K
    acceptance theorem.  This closes the boundary from the checked K source
    through lowered IR to the erased Ruby observation for every admitted
    environment, while retaining the full contract, coverage, and totality
    conclusions of the acceptance certificate. -/
theorem fullK_accept_with_translation_sound
    (translation : TranslationCertificate)
    (translationValid : certificateValid translation)
    (functions : _root_.StaticCall)
    (policy : _root_.RubyVow.Soundness.FullKPolicy)
    (contract : _root_.RubyVow.Soundness.FullKContract)
    (expectedTargets : List String)
    (expectedSource : _root_.KExpr)
    (expectedContract : _root_.RubyVow.Soundness.FullKContract)
    (expectedShapes : List (String × _root_.RubyVow.Soundness.KShape))
    (expectedTotal : Bool)
    (certificate : _root_.RubyVow.Soundness.FullKCertificate functions policy
      translation.sourceK contract translation.outputIR)
    (accepted : _root_.RubyVow.Soundness.fullKAccept policy expectedTargets
      expectedSource expectedContract expectedShapes expectedTotal
      translation.sourceK contract translation.outputIR certificate = true) :
    _root_.RubyVow.Soundness.fullKCovers policy certificate ∧
    (∃ environment, policy.admitted environment ∧
      _root_.RubyVow.Soundness.fullKPre functions contract environment) ∧
    (∀ environment, policy.admitted environment →
      _root_.RubyVow.Soundness.fullKPre functions contract environment →
      (_root_.RubyVow.Soundness.observationsK functions environment translation.sourceK =
          _root_.RubyVow.Soundness.observationsIR functions environment translation.outputIR ∧
       _root_.RubyVow.Soundness.observationsIR functions environment translation.outputIR =
          _root_.RubyVow.Soundness.observationsRuby functions environment
            (_root_.eraseIR translation.outputIR) ∧
       (∀ outcome, outcome ∈ _root_.RubyVow.Soundness.observationsRuby functions environment
            (_root_.eraseIR translation.outputIR) →
          _root_.RubyVow.Soundness.fullKAllowed functions contract environment outcome) ∧
       _root_.Outcome.invalid ∉ _root_.RubyVow.Soundness.observationsRuby functions environment
          (_root_.eraseIR translation.outputIR) ∧
       (policy.requiresTotal = true →
          _root_.RubyVow.Soundness.terminates functions environment translation.outputIR))) := by
  have lowered : _root_.lower translation.sourceK = translation.outputIR := by
    calc
      _ = _root_.lower (toK translation.source) := congrArg _root_.lower translationValid.2.1.symm
      _ = _root_.lower (toK translation.output) := congrArg (fun expression =>
        _root_.lower (toK expression)) translationValid.1
      _ = translation.outputIR := translationValid.2.2.1
  have acceptedSound := _root_.RubyVow.Soundness.fullK_accept_three_way_observation_correspondence
    functions policy translation.sourceK contract translation.outputIR expectedTargets
    expectedSource expectedContract expectedShapes expectedTotal certificate accepted
  rcases acceptedSound with ⟨covered, nonVacuous, outcomes⟩
  refine ⟨covered, nonVacuous, ?_⟩
  intro environment admitted precondition
  rcases outcomes environment admitted precondition with
    ⟨kIr, irRuby, _kUnique, _irUnique, _rubyUnique, allowed, invalidAbsent, total⟩
  have outputRuby : _root_.RubyVow.Soundness.observationsIR functions environment translation.outputIR =
      _root_.RubyVow.Soundness.observationsRuby functions environment (_root_.eraseIR translation.outputIR) := by
    simpa [lowered] using irRuby
  constructor
  · exact kIr
  constructor
  · exact outputRuby
  constructor
  · intro outcome observed
    have observedIR : outcome ∈ _root_.RubyVow.Soundness.observationsIR functions environment
        translation.outputIR := by
      rw [outputRuby]
      exact observed
    have observedK : outcome ∈ _root_.RubyVow.Soundness.observationsK functions environment
        translation.sourceK := by
      rw [kIr]
      exact observedIR
    exact allowed outcome observedK
  constructor
  · intro invalidObserved
    have invalidIR : _root_.Outcome.invalid ∈
        _root_.RubyVow.Soundness.observationsIR functions environment translation.outputIR := by
      rw [outputRuby]
      exact invalidObserved
    have invalidK : _root_.Outcome.invalid ∈
        _root_.RubyVow.Soundness.observationsK functions environment translation.sourceK := by
      rw [kIr]
      exact invalidIR
    have allowedInvalid := allowed _ invalidK
    simp [_root_.RubyVow.Soundness.fullKAllowed] at allowedInvalid
  · exact total

/-- Add the direct source-to-generated-AST observation equality to the accepted
    Full-K result. The equality is derived from the checked bridge certificate,
    not supplied as an acceptance premise. -/
theorem fullK_accept_with_source_generated_ast_correspondence
    (translation : TranslationCertificate)
    (translationValid : certificateValid translation)
    (functions : _root_.StaticCall)
    (policy : _root_.RubyVow.Soundness.FullKPolicy)
    (contract : _root_.RubyVow.Soundness.FullKContract)
    (expectedTargets : List String)
    (expectedSource : _root_.KExpr)
    (expectedContract : _root_.RubyVow.Soundness.FullKContract)
    (expectedShapes : List (String × _root_.RubyVow.Soundness.KShape))
    (expectedTotal : Bool)
    (certificate : _root_.RubyVow.Soundness.FullKCertificate functions policy
      translation.sourceK contract translation.outputIR)
    (accepted : _root_.RubyVow.Soundness.fullKAccept policy expectedTargets
      expectedSource expectedContract expectedShapes expectedTotal
      translation.sourceK contract translation.outputIR certificate = true) :
    (_root_.RubyVow.Soundness.fullKCovers policy certificate ∧
      (∃ environment, policy.admitted environment ∧
        _root_.RubyVow.Soundness.fullKPre functions contract environment) ∧
      (∀ environment, policy.admitted environment →
        _root_.RubyVow.Soundness.fullKPre functions contract environment →
        (_root_.RubyVow.Soundness.observationsK functions environment translation.sourceK =
            _root_.RubyVow.Soundness.observationsIR functions environment translation.outputIR ∧
         _root_.RubyVow.Soundness.observationsIR functions environment translation.outputIR =
            _root_.RubyVow.Soundness.observationsRuby functions environment
              (_root_.eraseIR translation.outputIR) ∧
         (∀ outcome, outcome ∈ _root_.RubyVow.Soundness.observationsRuby functions environment
              (_root_.eraseIR translation.outputIR) →
            _root_.RubyVow.Soundness.fullKAllowed functions contract environment outcome) ∧
         _root_.Outcome.invalid ∉ _root_.RubyVow.Soundness.observationsRuby functions environment
            (_root_.eraseIR translation.outputIR) ∧
         (policy.requiresTotal = true →
            _root_.RubyVow.Soundness.terminates functions environment translation.outputIR)))) ∧
    (∀ environment, policy.admitted environment →
      _root_.RubyVow.Soundness.fullKPre functions contract environment →
      _root_.RubyVow.Soundness.observationsK functions environment translation.sourceK =
        _root_.RubyVow.Soundness.observationsRuby functions environment (toRuby translation.output)) := by
  constructor
  · exact fullK_accept_with_translation_sound translation translationValid functions policy contract
      expectedTargets expectedSource expectedContract expectedShapes expectedTotal certificate accepted
  · intro environment _admitted _precondition
    exact translation_certificate_source_generated_ast_observations translation translationValid
      functions environment

end RubyVow.PrismBridge
