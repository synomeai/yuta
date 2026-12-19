import Yuta.Kernel.Scope

/-! Executable M0.2 fragment. Exact syntactic conversion and one built-in
    type name only. A scope check alone does not establish typability. -/
namespace Yuta.Check
open Expr

inductive Position where
  | run | proof | index
  deriving DecidableEq, Repr

inductive Error where
  | unsupportedLet | unknown | unbound | expectedSort | expectedPi | mismatch
  | erasedAccess | linearAccess | usage | capture | reuse | phase
  deriving DecidableEq, Repr

abbrev Result := Except Error
private abbrev Ctx := List (Binder × Expr)

private structure Info where
  ty : Expr
  /-- Indices of linear binders used by this expression, with repetitions. -/
  uses : List Nat := []

private def Info.unbind (r : Info) (b : Binder) : Result (List Nat) := do
  if b.usage == .linear && r.uses.count 0 != 1 then throw .usage
  return (r.uses.filter (· != 0)).map Nat.pred

private def Info.universe (r : Info) : Result Universe :=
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
  | .const "Nat" | .sort _ | .pi .unrestricted .. => true
  | _ => false

/-- Type parameters and type-valued families are checked at index position.
    This test is syntactic while conversion is syntactic. -/
private def typeValued : Expr → Bool
  | .sort _ => true
  | .pi _ _ _ t => typeValued t
  | _ => false

private def validBinder (b : Binder) (a : Expr) (u : Universe) : Result Unit := do
  if b.phase == .exist && (u == .prop || typeValued a) then throw .phase
  if b.usage == .unrestricted && !reusable a then throw .reuse

private def argument (p : Position) (b : Binder) (domain : Expr) : Position :=
  if p == .index || typeValued domain then .index
  else if b.phase == .erase then .proof else p

private def lookupLocal (c : Ctx) (p : Position) (i : Nat) : Result Info := do
  let some (b, a) := c[i]? | throw .unbound
  if p == .run && b.phase == .erase then throw .erasedAccess
  if b.usage == .linear &&
      (p == .index || (p == .proof && b.phase == .exist)) then throw .linearAccess
  -- The stored type is relative to the context just before this binder.
  return ⟨rename (fun j => j+i+1) a, if b.usage == .linear then [i] else []⟩

private def infer (c : Ctx) (p : Position) : Expr → Result Info
  | .sort u => do
    if p != .index then throw .phase
    return ⟨.sort (.type (match u with | .prop => 0 | .type i => i+1)), []⟩
  | .const "Nat" => do
    if p != .index then throw .phase
    return ⟨.sort (.type 0), []⟩
  | .const _ => throw .unknown
  | .var i => lookupLocal c p i
  | .pi calls b a t => do
    if p != .index then throw .phase
    let u ← (← infer c .index a).universe
    validBinder b a u
    let v ← (← infer ((b,a)::c) .index t).universe
    if v == .prop && (b.phase == .exist || calls == .linear) then throw .phase
    return ⟨.sort (productSort u v), []⟩
  | .lam b a body => do
    let u ← (← infer c .index a).universe
    validBinder b a u
    let r ← infer ((b,a)::c) p body
    let used ← r.unbind b
    let calls := if used.isEmpty then Usage.unrestricted else Usage.linear
    return ⟨.pi calls b a r.ty, used⟩
  | .app f x => do
    let rf ← infer c p f
    let .pi _ b a t := rf.ty | throw .expectedPi
    let rx ← infer c (argument p b a) x
    if rx.ty != a then throw .mismatch
    if b.usage == .unrestricted && !rx.uses.isEmpty then throw .capture
    return ⟨instantiate t x, rf.uses ++ rx.uses⟩
  | .letE .. => throw .unsupportedLet

def formation (a : Expr) : Result Universe := do
  (← infer [] .index a).universe

def check (p : Position) (e expected : Expr) : Result Unit := do
  let u ← formation expected
  if p == .run && (u == .prop || typeValued expected) then throw .phase
  let r ← infer [] p e
  if r.ty != expected then throw .mismatch
  if !r.uses.isEmpty then throw .usage

end Yuta.Check
