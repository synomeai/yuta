import Tests.Preservation
import Tests.Facts
import Tests.Specialization
import Tests.Call

/-! Alternative elaboration experiment only. No kernel soundness theorem
    applies. The recursive checker never receives a Position. -/
namespace Yuta.Separate
open Expr Check
private abbrev Ctx := List (Binder × Expr)

private structure Info where
  ty : Expr
  /-- Indices of linear binders used by this expression, with repetitions. -/
  uses : List Nat := []
  runnable : Bool

-- This check is relevant only if the parent is retained at runtime.
-- Erasure may drop ghost demand, never live linear demand.
private def retained (c : Ctx) (b : Binder) (r : Info) : Bool :=
  if b.phase == .exist then r.runnable
  else r.uses.all fun i => (c[i]?).any fun slot => slot.1.phase == .erase

private def Info.unbind (r : Info) (b : Binder) : Result (List Nat) := do
  if b.usage == .linear && r.uses.count 0 != 1 then throw .usage
  return (r.uses.filter (· != 0)).map Nat.pred

private def Info.universe (r : Info) : Result Universe := do
  if !r.uses.isEmpty then throw .linearAccess
  match r.ty with
  | .sort u => pure u
  | _ => throw .expectedSort

private def level : Universe → Nat
  | .prop => 0
  | .type i => i

private def productSort (u : Universe) : Universe → Universe
  | .prop => .prop
  | .type i => .type (max (level u) i)

private def reusable : Expr → Bool
  | .sigma b s .. => b.usage == .unrestricted && s.usage == .unrestricted
  | .const "Nat" | .sort _ | .pi .unrestricted .. => true
  | _ => false

private def observe (depth : Nat) (a : Expr) : Result Expr :=
  match TypeView.view depth a with
  | none => throw .depthLimit
  | some v => pure v

private def allows (c : Ctx) (a : Expr) (need : Requirement) : Result Unit := do
  if need.value && !Typing.valueShape c a then throw .phase
  if need.share && !reusable a && !(Typing.assumed c a).share then throw .reuse

private def validBinder (depth : Nat) (c : Ctx) (b : Binder) (raw : Expr) (u : Universe) : Result Unit := do
  let a ← observe depth raw
  if b.phase == .exist && u == .prop then throw .phase
  if b.requires != {} && !Typing.provider a then throw .expectedProvider
  allows c a ⟨b.phase == .exist, b.usage == .unrestricted && u != .prop⟩

private def supply : Nat → Ctx → Expr → Requirement → Result Unit
  | 0, _, _, _ => throw .depthLimit
  | n+1, c, x, need => do
    if need == {} then return ()
    let v ← observe (n+1) x
    match v with
    | .lam b a t => supply n ((b,a)::c) t need
    | _ => allows c v need

private def transfer (depth : Nat) (c : Ctx) (b : Binder) (x : Expr) (uses : List Nat) :
    Result Unit := do
  if b.usage == .unrestricted && !uses.isEmpty then throw .capture
  supply depth c x b.requires

private def expect (eligible : Bool) (e a t : Expr) (form : Unit → Result Universe) :
    Result Unit := do
  if a == t then return ()
  if !eligible || !Call.accepts e a t then throw .mismatch
  let _ ← form ()

private def infer : Nat → Ctx → Expr → Result Info
  | 0, _, _ => throw .depthLimit
  | _+1, _, .sort u => pure ⟨.sort (Typing.next u), [], false⟩
  | _+1, _, .const n => do
    if n != "Nat" then throw .unknown
    return ⟨.sort (.type 0), [], false⟩
  | _+1, c, .var i => do
    let some (b,a) := c[i]? | throw .unbound
    return ⟨rename (fun j => j+i+1) a, if b.usage == .linear then [i] else [], b.phase == .exist⟩
  | fuel+1, c, .pi calls b a t => do
    let u ← (← infer fuel c a).universe
    validBinder fuel c b a u
    let v ← (← infer fuel ((b,a)::c) t).universe
    if v == .prop && (b.phase == .exist || calls == .linear) then throw .phase
    return ⟨.sort (productSort u v), [], false⟩
  | fuel+1, c, .lam b a body => do
    let u ← (← infer fuel c a).universe
    validBinder fuel c b a u
    let r ← infer fuel ((b,a)::c) body
    let used ← r.unbind b
    let calls := if used.isEmpty then Usage.unrestricted else Usage.linear
    let ty := Expr.pi calls b a r.ty
    let _ ← (← infer fuel c ty).universe
    return ⟨ty, used, r.runnable⟩
  | fuel+1, c, .app f x => do
    let rf ← infer fuel c f
    let .pi _ b a t := rf.ty | throw .expectedPi
    let rx ← infer fuel c x
    expect (b.usage == .linear) x rx.ty a (fun _ => do (← infer fuel c a).universe)
    transfer fuel c b x rx.uses
    return ⟨instantiate t x, rf.uses ++ rx.uses, rf.runnable && retained c b rx⟩
  | fuel+1, c, .sigma b s a t => do
    let u ← (← infer fuel c a).universe
    validBinder fuel c b a u
    let v ← (← infer fuel ((b,a)::c) t).universe
    validBinder fuel ((b,a)::c) s t v
    return ⟨.sort (.type (max (level u) (level v))), [], false⟩
  | fuel+1, c, .pair ann x y => do
    let .sigma b s a t := ann | throw .expectedSigma
    let _ ← (← infer fuel c ann).universe
    let rx ← infer fuel c x
    expect (b.usage == .linear) x rx.ty a (fun _ => do (← infer fuel c a).universe)
    transfer fuel c b x rx.uses
    let ty := instantiate t x
    let ry ← infer fuel c y
    expect (s.usage == .linear) y ry.ty ty (fun _ => do (← infer fuel c ty).universe)
    transfer fuel c s y ry.uses
    return ⟨ann, rx.uses ++ ry.uses, retained c b rx && retained c s ry⟩
  | fuel+1, c, .unpack x body => do
    let rx ← infer fuel c x
    let .sigma b s a t := rx.ty | throw .expectedSigma
    let r ← infer fuel ((s,t)::(b,a)::c) body
    let tail ← r.unbind s
    let outer ← Info.unbind { r with uses := tail } b
    -- Lower the result under both binders, then check the inverse.
    -- Any reference to a local component makes the round trip fail.
    let result := rename (· - 2) r.ty
    if rename (· + 2) result != r.ty then throw .escapingIndex
    return ⟨result, rx.uses ++ outer, rx.runnable && r.runnable⟩
  | _+1, _, .letE .. => throw .unsupportedLet

def formation (a : Expr) (depth : Nat := 512) : Result Universe := do
  (← infer depth [] a).universe

-- External requests only. The same synthesis is used for all three.
def testAt (p : Position) (e t : Expr) (depth := 512) : Result Unit := do
  let u ← formation t depth
  let r ← infer depth [] e
  expect true e r.ty t (fun _ => pure u)
  if !r.uses.isEmpty then throw .usage
  if p == .run then
    if u == .prop || !Typing.valueShape [] (← observe depth t) then throw .phase
    if !r.runnable then throw .erasedAccess

end Yuta.Separate

namespace Research.Separate
open Yuta Yuta.Expr Yuta.Separate Tests.Sigma Tests.Contracts Tests.Preservation
open Tests.Architecture Tests.Boundaries Tests.Axes

-- An intermediate application hides two changed result contracts.
def nested := app (lam live many (lam live many (lam live many (.var 3)))) ident
def nestedBefore := app (lam lin many nested) ident
def nestedAfter := instantiate nested ident
def nestedTy (k : Usage) := pi k live many (pi k live many many)
def make := lam live many (lam live many (lam live many ident))
def makeTy := arr live many (nestedTy .linear)
#guard nestedAfter == app make ident
#guard ok (Yuta.Check.check .run nestedBefore (nestedTy .linear))
#guard result (Yuta.Check.check .run nestedAfter (nestedTy .linear)) == some .mismatch
#guard ok (testAt .run nestedBefore (nestedTy .linear))
#guard result (testAt .run nestedAfter (nestedTy .linear)) == some .mismatch
#guard ok (testAt .run nestedAfter (nestedTy .unrestricted))
#guard ok (testAt .run make makeTy)

-- The existing declarative system can derive this exact target by retaining
-- the expected type of the intermediate function. No change to the term.
open Yuta.Typing
theorem nested_derivable : Closed .run nestedAfter (nestedTy .linear) := by
  obtain ⟨_,_,_,hf⟩ := Yuta.Check.check_sound (p := .run) (e := make) (a := makeTy)
    (depth := 48) (by rfl)
  obtain ⟨_,_,_,hx⟩ := Yuta.Check.check_sound (p := .run) (e := ident) (a := many)
    (depth := 48) (by rfl)
  obtain ⟨u,hu,hv,_⟩ := Yuta.Check.check_sound (p := .run) (e := nestedBefore)
    (a := nestedTy .linear) (depth := 48) (by rfl)
  refine ⟨u,hu,hv,?_⟩
  have hp : Positioned [] .run live many .run := by
    refine ⟨many, TypeView.view_sound (n := 8) (by rfl), ?_⟩
    simp [Argument, many, arr, live, natTy, Family]
  exact HasType.app hf hp hx ⟨fun _ => rfl, .trivial⟩

-- No retry at a second position. Linear locals discharge normally.
#guard [source, target, composedSource, composedTarget].all fun e => ok (testAt .run e many)
#guard [captured, opened].all fun e => ok (testAt .run e ann)
#guard [Check.Position.run, .index, .proof].all fun p => ok (testAt p idLin fn)
#guard [betaBefore,betaAfter,splitBefore,splitAfter].all fun e =>
  ok (testAt .run e (contract .linear))
#guard result (testAt .run betaBefore (contract .unrestricted)) == some .mismatch
#guard result (testAt .run (app callTwice (limit ident)) many) == some .mismatch
#guard ok (testAt .run (boxedProducer (.var 0)) boxedTy)
#guard result (testAt .run (pair Tests.Call.packedMany ident ident) Tests.Call.packed) == some .mismatch

-- Consumption is checked before erasure, outward live use at an erased
-- edge is forbidden. Returning an erased argument is logical only.
#guard result (testAt .run hiddenOp (arr lin operation hiddenTy)) == some .erasedAccess
#guard ok (testAt .proof twice twiceTy)
#guard result (testAt .run twice twiceTy) == some .phase
#guard result (testAt .run viaLemma (copyTy propositions token token)) == some .capture
#guard result (testAt .run (smuggle propositions) (smuggleTy propositions)) == some .capture
#guard result (testAt .run (Tests.Facts.store2 ghost) (Tests.Facts.storeTy2 ghost)) == some .capture
#guard ok (testAt .run Tests.Facts.repeatFact Tests.Facts.repeatTy)
#guard result (testAt .run Tests.Facts.dropLinear Tests.Facts.dropLinearTy) == some .usage
def leaked := lam ghost natTy (.var 0)
#guard ok (testAt .proof leaked (arr ghost natTy natTy))
#guard result (testAt .run leaked (arr ghost natTy natTy)) == some .erasedAccess
#guard result (testAt .run (app leaked (.var 0)) natTy) == some .unbound
#guard result (testAt .run (lam live natTy (app leaked (.var 0))) many) == some .erasedAccess
#guard result (testAt .run (lam lin natTy (app (lam token natTy ident) (.var 0)))
  (arr lin natTy many)) == some .usage
#guard ok (testAt .run (store live token) (storeTy live token))
#guard ok (testAt .run (repack live token) (repackTy live token))
#guard result (testAt .run clone cloneTy) == some .usage
#guard result (testAt .run forge (wrapTy (arr live natTy (pkg 1 live token)))) == some .mismatch
#guard result (testAt .run (mixed token) (mixedTy token)) == some .mismatch

-- An erased linear argument can be forwarded but cannot be a free
-- resource in an annotation. No need to guess its position from its type.
open Tests.Specialization
#guard ok (testAt .proof (app (lam ghost smallU transferProof) propositions)
  (instantiate keepsGhost propositions))
#guard ok (testAt .proof (instantiate transferProof propositions)
  (instantiate keepsGhost propositions))
#guard result (Yuta.Separate.formation (arr token smallU (.var 0))) == some .linearAccess
#guard result (Yuta.Separate.formation (specialize propositions)) == some .phase
#guard result (Yuta.Separate.formation (ask shared two)) == some .reuse
#guard ok (testAt .run dup dupTy)
#guard result (testAt .run beforeRaw callerTy) == some .capture
#guard result (testAt .run afterRaw callerTy) == some .capture
#guard result (Yuta.Separate.formation snapshotOnly) == some .capture
#guard result (Yuta.Separate.formation computedOnly) == some .capture
#guard result (Yuta.Separate.formation (arr live Tests.TypeView.bad natTy)) == some .mismatch
#guard result (testAt .run ident many 0) == some .depthLimit

-- Same outer type, same logical usage of each parameter, swapped erasure.
def mixedPair := sigma ghost live natTy natTy
def order (i j : Nat) := lam ghost natTy (lam live natTy
  (pair mixedPair (.var i) (.var j)))
def orderTy := arr ghost natTy (arr live natTy mixedPair)
#guard [order 1 0, order 0 1].all fun e => ok (testAt .proof e orderTy)
#guard ok (testAt .run (order 1 0) orderTy)
#guard result (testAt .run (order 0 1) orderTy) == some .erasedAccess

-- Moving a live linear variable into an erased linear argument pays
-- exactly once in the logical ledger, but is invalid after erasure.
def erasedPair := sigma token live natTy many
def eraseOne := lam token natTy (pair erasedPair (.var 0) ident)
def loseOne := lam lin natTy (app eraseOne (.var 0))
#guard ok (testAt .proof loseOne (arr lin natTy erasedPair))
#guard result (testAt .run loseOne (arr lin natTy erasedPair)) == some .erasedAccess

-- Keep the checks for erased data independent of whether its type is a sort.
#guard ok (testAt .proof Tests.TypeView.applyHidden
  (arr token Tests.TypeView.hidden Tests.TypeView.hidden))
#guard result (Yuta.Separate.formation (arr token Tests.TypeView.hidden (.var 0))) ==
  some .linearAccess

-- Unlike the earlier Retry probe, no choice depends on the phase of
-- the lambda's binder when discharging a completely local linear field.
def localInsideGhost := lam ghost natTy
  (unpack (pair (sigma lin live (arr live many many) many)
    (lam live many (.var 0)) ident) (app (.var 1) (.var 0)))
def ghostFn := arr ghost natTy many
#guard ok (Yuta.Check.check .run localInsideGhost ghostFn)
#guard result (Yuta.Check.check .index localInsideGhost ghostFn) == some .linearAccess
#guard [Check.Position.index,.run,.proof].all fun p => ok (testAt p localInsideGhost ghostFn)
-- Contract restriction at a closed root does not identify the types.
#guard ok (testAt .index ident once)
#guard result (testAt .index (lam lin once (.var 0)) (arr lin once many)) == some .mismatch

end Research.Separate
