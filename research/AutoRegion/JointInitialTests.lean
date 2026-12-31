import JointFilling
import Tests.Witnesses
import Yuta.Surface.Link

namespace AutoRegion.Joint.Closure.IssuedRun.Tests
open Surface Yuta.Term Yuta.Term.Expr
private abbrev many : YutaUsage.Mode := .pass .reuse
private def B := fam "Bit" []
private def bit (n : Nat) := intro "Bit" n []
private def base := (default : Kernel).push
  (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)

-- No initial store is supplied. A linear declaration of a borrowed root
-- must not acquire the grant merely by giving that root another name.
private def reverse (mode : YutaUsage.Mode) (borrow : Bool) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let d ← base
  let ty := sigma lin lin B B
  let make := Expr.pack ty (bit 0) (bit 1)
  let d ← if borrow then d.push (.const "shared" ⟨many,ty⟩ (some make)) else some d
  let d ← d.push (.const "p" ⟨mode,ty⟩ (some (if borrow then .global "shared" else make)))
  let d ← d.push (.const "unused" ⟨many,B⟩ (some (bit 1)))
  let c ← d.compileCall (Expr.split (.global "p") ty (Expr.pack ty (.var 0) (.var 1))) ty
  -- Only p is demanded directly. A borrowed p can itself depend on shared.
  guard (!c.roots.getD 0 false && c.roots.getD 1 false && !c.roots.getD 2 false)
  if h : d.isClosed then
    let (some p,s) := runClosed c (d.isClosed_iff.mp h) | none
    let .pair true true (some x) (some y) ← s[p]? | none
    let .pair true true (some a) (some b) ← s[2]? | none
    return (p,s.size,x,y,a,b)
  else none

#guard reverse lin false == some (2,3,1,0,1,0)
#guard reverse many false == some (3,4,1,0,0,1)
#guard reverse lin true == some (3,4,1,0,0,1)

private def captured : Option Bool := do
  let d ← base
  let fn := pi .many many B B
  let d ← d.push (.const "keep" ⟨many,pi .many many B fn⟩
    (some (Expr.lam .many many B (Expr.lam .many many B (.var 1)))))
  let d ← d.push (.const "held" ⟨many,fn⟩ (some (Expr.app (.global "keep") (bit 1))))
  let d ← d.push (.const "id" ⟨many,fn⟩ (some (Expr.lam .many many B (.var 0))))
  let c ← d.compileCall (Expr.app (.global "id") (Expr.app (.global "held") (bit 0))) B
  if h : d.isClosed then
    let (some p,s) := runClosed c (d.isClosed_iff.mp h) | none
    let .node key 1 [] ← s[p]? | none
    guard (d.entry (bit 1) == .intro key 1 [])
    return true
  else none

#guard captured == some true

private def noEntries : Option Bool := do
  let d ← base
  let c ← d.compileCall (bit 0) B
  if h : d.isClosed then
    let (some 0,s) := runClosed c (d.isClosed_iff.mp h) | none
    return s.size == 1
  else none

#guard noEntries == some true
-- Check the client once, then supply two different pairs. Read back
-- both fields, so reusing the previous implementation cannot pass.
private def refill (mode : YutaUsage.Mode) (expected : Nat) : Option Bool := do
  let d ← base
  let T := d.log.tabled.table.2
  let ty := sigma lin lin B B
  let client := Expr.split (.var 0) ty (Expr.pack ty (.var 0) (.var 1))
  let xs : List Yuta.Admission.Item := [⟨mode,d.entry ty,none⟩]
  let src ← _root_.Tests.Witnesses.checked T.ready xs
  let start := (Yuta.Admission.Module.empty (D := d.fams)).checkpoint
  match hit : Machine.Direct.checked T.ready src.known (d.entry client) (d.entry ty) with
  | none => none
  | some q => do
    for i in [0,1] do
      let body := d.entry (Expr.pack ty (bit i) (bit (1-i)))
      match edit : start.revise T xs src.toPrepared [some body] with
      | none => failure
      | some l =>
        if w : l.out.items.all (·.body.isSome) then
          have ok := (revise_reuse_iff T start xs src.toPrepared hit edit).mpr
            (by intro j m bad; cases j <;> cases bad)
          let (some p,s) := runReused l.out (Yuta.Admission.along start.ren xs) q ok
            (List.all_eq_true.mp w) | none
          let .pair true true (some x) (some y) ← s[p]? | none
          let .node _ a [] ← s[x]? | none
          let .node _ b [] ← s[y]? | none
          guard (p == expected && s.size == expected+1 && a == 1-i && b == i)
        else failure
    return true

#guard refill lin 2 == some true
#guard refill many 3 == some true
end AutoRegion.Joint.Closure.IssuedRun.Tests
