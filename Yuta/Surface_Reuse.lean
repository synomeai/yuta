import Yuta.Surface_Types

/-! Explain a use after the kernel has refused a declaration and the offending
part has been located. All readings here run on a private copy of the world. -/
namespace Surface
open Yuta.Term Yuta.Term.Expr

namespace Reused

private partial def original (p : Pos) (e : Syn) : Option Syn :=
  if e.pos == p then some e else e.parts.findSome? fun (_,x) => original p x

/-- One input to the kernel's argument rule, before its demand is scaled. -/
private structure Input where
  value : Expr
  mode : YutaUsage.Grant
  receiver : Receiver
  name : String := ""
  param : Option (String × Nat) := none

/-- A function value may still have named inputs in its written arrow type.
Only use a parameter of the enclosing declaration if it names this very slot. -/
private def parameter (w : World) (s : Scope) : Expr → Nat → String × Option (String × Nat)
  | .app f _,i => parameter w s f (i+1)
  | .global k,i => Id.run do
    let some e := w.fns.lookup k | return ("",none)
    let .done f := e.state | return ("",none)
    return match f.names[i]? with
    | some x => (x,some (k,i))
    | none => (arrow e.decl.out (i-f.names.length),none)
  | .var j,i => Id.run do
    let some e := w.fns.lookup s.inside | return ("",none)
    let some p := e.decl.params[s.ctx.length-1-j]? | return ("",none)
    return if s.vars.lookup p.name == some (.var j) then (arrow p.ty i,none) else ("",none)
  | _,_ => ("",none)
where
  arrow : Option Syn → Nat → String
    | some (.arrow _ _ ps _),i => (ps[i]?.map Param.name).getD ""
    | _,_ => ""

private def inputs (s : Scope) (e : Syn) (t : Expr) : M (List Input) := do
  let w ← get
  match e,t with
  | .bind _ _ p _ .., .app (.lam _ m _ _) v =>
    let name := match p with | .var _ x => x | _ => ""
    return [⟨v,m,.binding,name,none⟩]
  | .tuple .., .pack (.sigma m n ..) x y =>
    return [{value := x, mode := m, receiver := .field}, {value := y, mode := n, receiver := .field}]
  | .call .., .intro k j vs =>
    let some row := (← family w.env k).rows[j]? | return []
    let fields := (do
      let inst ← w.insts.find? fun i => i.family == k && i.ctors.any (·.2 == j)
      let (d,_) ← w.types.lookup inst.ref.key
      let c ← (← d.ctors).find? (·.name == w.ctorName k j)
      return c.fields : Option (List Param)).getD []
    return (row.fields.zip vs).zipIdx.map fun ((b,v),i) =>
      ⟨v,(b.binding k).mode,.field,(fields[i]?.map Param.name).getD "",none⟩
  | .call _ _ xs, .app .. =>
    let mut out := []
    let mut f := t
    for _ in xs do
      let .app g v := f | return []
      let .pi _ m .. ← typeOf s g | return []
      let (name,param) := parameter w s g 0
      out := ⟨v,m,.argument,name,param⟩ :: out
      f := g
    return out
  | _,_ => return []

/-- Open the value and pass its reconstruction in each branch. The trial
below also checks visibility, dependent types and the uses of the fields. -/
private def opened (w : World) (a : Expr) (x : Syn) (put : Syn → Syn) : Option Syn := do
  let p := x.pos
  if a matches .sigma .. then
    let pat := Pat.tuple p (.var p "$left") (.var p "$right")
    let v := Syn.tuple p (.mk p none "" (some (.name p "$left" []))) (.name p "$right" [])
    return .cases p x "" [(pat,put v)]
  let .fam k ix := a | none
  let inst ← w.instOf k ix
  guard (!inst.opaque_)
  let (_,f) ← w.env.families.lookup k
  let arms ← inst.ctors.mapM fun (c,j) => do
    let row ← f.rows[j]?
    let names := row.fields.zipIdx.map fun (_,i) => s!"$field{i}"
    let pat := Pat.ctor p c (names.map (.var p ·))
    let ctor := Syn.name p c []
    let v := if names.isEmpty then ctor else Syn.call p ctor (names.map (.name p · []))
    return (pat,put v)
  return .cases p x "" arms

/-- Try a change in isolation. The ordinary checker must still accept the
term at its goal, and the kernel must give this variable demand one. -/
private def works (check : Checker) (s : Scope) (goal : Expr) (i : Nat) (change : M Syn) : M Bool := do
  let test : M Bool := do
    let t ← check s (← change) goal
    let info ← infer (← get).env limit true s.ctx (← full t)
    return decide (YutaUsage.Fits lin (info.use i))
  return (test.run' (← get)).toOption.getD false

private partial def explain (check : Checker) (once : String → Nat → M Unit)
    (s : Scope) (goal : Expr) (i : Nat) (e : Syn) (t : Expr) (put : Syn → Syn) : M (Option Reused) := do
  let parts := e.parts.map Prod.snd
  for ((a,x),j) in ((← inputs s e t).zip parts).zipIdx do
    unless a.mode.live && uses i a.value do continue
    let info ← infer (← get).env limit true s.ctx (← full a.value)
    let replace := fun y => put (e.withParts (parts.set j y))
    if (info.use i).get 1 == .many then
      return ← explain check once s goal i x a.value replace
    unless a.mode == reuse && decide (YutaUsage.Fits lin (info.use i)) do continue
    let test := works check s goal i
    let canMatch ← match opened (← get) (← normal info.ty) x replace with
      | some y => test (pure y)
      | none => pure false
    let canOnce ← if a.name.isEmpty then pure false else match e,a.param with
      | .bind p _ pat ty v b,_ => test (pure (put (.bind p (some lin) pat ty v b)))
      | _,some (k,n) => test (do once k n; return put e)
      | _,none => pure false
    return some ⟨a.receiver,a.name,canMatch,canOnce⟩
  return none

/-- Look only at the original part replaced by this hole. A genuine second
occurrence (including in a different argument) keeps the ordinary message. -/
def reasons (check : Checker) (once : String → Nat → M Unit) (w : World)
    (s : Scope) (p : Pos) (goal : Expr) : Thunk (List (Nat × Reused)) := Thunk.mk fun _ => Id.run do
  let .told body := w.recovery | return []
  unless w.refusal.usage && s.live do return []
  let some e := original p body | return []
  let .ok (t,w) := (check s e goal).run {w with recovery := .stop} | return []
  let refs := e.refs []
  return s.titles.zipIdx.filterMap fun (x,i) => do
    guard (s.ctx[i]?.any (·.mode == lin) && s.vars.lookup x == some (.var i) && refs.count x == 1)
    let some r ← ((explain check once s goal i e t id).run' w).toOption | none
    return (i,r)

end Reused
end Surface
