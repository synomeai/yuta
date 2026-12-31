import Tests.Witnesses

/-! A single checked counter interface, two different fillings and one
invalid one. The client contains three applications of the abstract step. -/
namespace Tests.Reuse
open Yuta.Term Yuta.Metatheory Yuta.Admission ContextExchange Witnesses

private def counter : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let ok := T.ready
  let c ← checked ok items
  let .isTrue old := termR ok c.known client B | none
  let base := Module.empty (D := D)
  let install := base.install T .copied (.univ 0) (items.take 3) c.toPrepared
  if (install (.univ 0)).isSome then return false
  let left ← install B
  let right ← install (.fam "Q" [])
  let test := fun (l : Linked D items) =>
    let t := run l.ren.sub client
    let a := run l.ren.sub B
    @decide _ (l.ext.recheck ok l.out.known old) &&
    @decide _ (termR ok l.out.known t a)
  return test left && test right &&
    left.out.scope.sub 3 == B && right.out.scope.sub 3 == .fam "Q" []

#guard counter == some true

-- Weakening preserves the subterm bill even if the *whole* term must
-- now fail for leaving a required input unused.
private def weaken (mode : YutaUsage.Mode) : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let ok := T.ready
  let base := Module.empty (D := D)
  let t := tag "B" 0
  let .isTrue old := termR ok base.known t B | none
  let i : Item := ⟨mode,B,none⟩
  let .isTrue valid := itemR ok base.known i | none
  let next := base.grow ok i valid (noBody i rfl)
  have ext : Extends D .fresh base.scope next.scope := by
    unfold next
    rw [Module.growScope]
    exact Extends.fresh T (is := []) .nil (i := i) valid
  let fast := @decide _ (ext.recheck ok next.known old)
  let full := @decide _ (termR ok next.known (run Ren.fresh.sub t) (run Ren.fresh.sub B))
  guard (fast == full)
  return fast

#guard weaken .index == some true
#guard weaken (.pass .reuse) == some true
#guard weaken (.pass .linear) == some false
#guard weaken (.pass .erased) == some false

-- Different Known values for the same logical scope can be compared
-- without equating their private implementations or their lazy functions.
example {D : Fams} {S : Scope} (ok : Yuta.Typing.Ready D.sig) (m n : Known D S)
    {t live u} (h : (walk ok m t).bill live = some u) :
    (sharedWalk ok n t).bill live = some u := by
  have e := Extends.refl n.formed (D := D) (S := S)
  have k := e.bill ok h (sharedWalk ok n (run Ren.same.sub t))
  have idSub : run Ren.same.sub = id := idRun
  rw [idSub] at k
  exact k

-- The body has zero usage in all three scopes. Its expected type depends
-- on the hole. A negative decision for the open interface can turn positive.
private def conversion : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let base := Module.empty (D := D)
  let hole : Item := ⟨.index,.univ 2,none⟩
  let c ← checked T.ready [hole]
  let plug := base.install T .index (.univ 2) [] c.toPrepared
  let yes ← plug (.univ 1)
  let no ← plug (.pi .once .index (.univ 1) (.univ 1))
  let check := fun {S : Scope} (n : Known D S) => @decide _ (termR T.ready n (.univ 0) (.var 0))
  return !check c.known && check yes.out.known && !check no.out.known

#guard conversion == some true
end Tests.Reuse
