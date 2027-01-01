import Yuta.Ownership_IssuedRun

namespace AutoRegion.Joint.Closure.Tests
open Yuta.Term Surface.Machine Yuta.Admission

section Examples
private def bit := Expr.fam "B" []
private def one := Expr.intro "B" 1 []
private def many := YutaUsage.Grant.reuse
private def repeated : Nat → Expr
  | 0 => one
  | n+1 => .app (.lam .once lin bit (.var 0)) (repeated n)

private def checked (t : Expr) : E Result := do
  let some d := (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none) | throw "signature"
  IssuedRun.checkRun d (d.entry t)

private def trial (t : Expr) := (checked t).toOption

open AutoRegion.CheckedEmission in
private def demands (t : Expr) : Option (Bool × Bool) := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  derive d.log.tabled.table.2.ready .empty (d.entry t) fun w =>
    match cache w with
    | .no _ => none
    | .yes a =>
      let v := a.full rfl
      some ((v.use false).run.isSome,(v.use true).run.isSome)


-- An erased premise can succeed even though its live use fails.
#guard demands (.lam .once lin bit one) == some (true,false)
#guard demands (.lam .once lin bit (.var 0)) == some (true,true)
#guard match checked (.lam .once lin bit one) with
  | .error "usage exceeds budget" => true
  | _ => false
#guard match checked (.lam .once lin bit (.pack (.sigma many many bit bit) (.var 0) (.var 0))) with
  | .error "usage exceeds budget" => true
  | _ => false
#guard match checked (.var 0) with
  | .error "the kernel refuses it" => true
  | _ => false

private def tag (r : Option Result) : Option Nat := do
  let (some p,h) ← r | none
  let .node _ j [] ← h[p]? | none
  return j

#guard tag (trial (repeated 64)) == some 1
#guard tag (trial (.app (.lam .once lin bit (.var 0)) (.intro "B" 0 []))) == some 0
#guard (trial (.var 0)).isNone
#guard (trial (.lam .once lin bit (.app (.var 0) (.var 0)))).isNone
#guard match trial (.lam .once lin bit (.var 0)) with
  | some (some 0,#[.fn [] f]) => match f.apply [some 7] with
    | .ret (some 7) => true
    | _ => false
  | _ => false
#guard match trial (.pack (.sigma lin lin bit bit) one (.intro "B" 0 [])) with
  | some (some 2,#[.node _ 1 [],.node _ 0 [],.pair true true (some 0) (some 1)]) => true
  | _ => false
#guard match trial (.app (.lam .once many bit
    (.pack (.sigma many many bit bit) (.var 0) (.var 0))) one) with
  | some (some 2,#[.fn ..,.node _ 1 [],.pair true true (some 1) (some 1)]) => true
  | _ => false

private def recursiveTrial : Option Result := do
  let d ← (default : Surface.Kernel).push
    (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none)
  let ty := Expr.fam "N" []
  let z := Expr.intro "N" 0 []
  let step := Expr.lam .once many ty (.lam .once many ty (.var 0))
  let t := Expr.elim "N" [[],[true]] (.lam .many .index ty ty)
    [z,step] (.intro "N" 1 [.intro "N" 1 [z]])
  (IssuedRun.checkRun d (d.entry t)).toOption

#guard tag recursiveTrial == some 0

-- Call a function selected from an allocated pair without a method table.
private def indirect : Expr :=
  let id := Expr.lam .many lin bit (.var 0)
  let fn := Expr.pi .many lin bit bit
  let get := Expr.split (.pack (.sigma many many fn fn) id id) fn (.var 1)
  .app get one

#guard tag (trial indirect) == some 1

-- Applying the captured closure must select the outer argument.
#guard tag (trial (.app (.app (.lam .once many bit (.lam .many many bit (.var 1))) one)
    (.intro "B" 0 []))) == some 1
#guard match trial (.app (.lam .once many bit (.lam .many many bit (.var 1))) one) with
  | some (some i,h) => match h[i]? with
    | some (.fn [some p] f) => match f.apply [none,some p], h[p]? with
      | .ret (some q), some (.node _ 1 []) => p == q
      | _,_ => false
    | _ => false
  | _ => false
#guard tag (trial (.split (.pack (.sigma many many bit bit) one (.intro "B" 0 []))
  bit (.var 1))) == some 1
#guard (trial (.lam .once lin bit one)).isNone
end Examples

end AutoRegion.Joint.Closure.Tests
