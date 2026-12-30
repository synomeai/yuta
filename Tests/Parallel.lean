import Yuta.Surface.Parallel
import Yuta.Kernel.OneContext.Topological

namespace Tests.Parallel
open OneContext Dependency

-- Two independent providers and their common client.
private def depends (x y : Nat) := x < 2 ∧ y = 2

private theorem path {x y} : Relation.TransGen depends x y ↔ depends x y := by
  refine ⟨fun h => ?_,Relation.TransGen.single⟩
  induction h with
  | single e => exact e
  | tail _ e ih => exact ⟨ih.1,e.2⟩

example : Swaps depends [0,1,2] [1,0,2] := by
  apply Topological.swaps _ _ (List.Perm.swap 1 0 [2])
  all_goals simp [Topological,Before,path,depends,List.pairwise_cons]

-- Even a permutation cannot put the client before its provider.
example : ¬ Swaps depends [0,1,2] [0,2,1] := by
  intro s
  have h : Topological depends [0,1,2] := by
    simp [Topological,Before,path,depends,List.pairwise_cons]
  have bad := s.preserves h
  simp [Topological,Before,path,depends,List.pairwise_cons] at bad

-- A path through a third declaration is enough to forbid a swap.
example : ¬ Independent (fun x y : Nat => y = x+1) 0 2 := by
  intro h
  exact h.2.2 (.tail (.single (b := 1) rfl) rfl)

-- Moving two definitions without moving the client's reference captures
-- the wrong definition. With the exchange renaming it expands as before.
private def low : Item := ⟨.index,.univ 1,some (.univ 0)⟩
private def high : Item := ⟨.index,.univ 2,some (.univ 1)⟩
#guard (scope (pairOver [] low high)).at_ (.var 0) == .univ 0
#guard (scope (pairOver [] high low)).at_ (.var 0) == .univ 1
#guard (scope (pairOver [] high low)).at_ (UK3.run Ren.exchange.sub (.var 0)) == .univ 0

open Surface

-- Distinct positions still matter when inputs repeat.
#eval show IO Unit from do
  for s in [Schedule.forward,Schedule.reverse] do
    for xs in [[],[1],[3,2,3,0,1]] do
      unless s.parallelMap Nat.succ xs == xs.map Nat.succ do
        throw (IO.userError "changed output order")

#print axioms Topological.iff_swaps
#print axioms Topological.built_iff
#print axioms Schedule.parallelMap_eq
end Tests.Parallel

open Surface
#eval show IO Unit from do
  let src := fun v => [("s","Spec S { data B { L; H; } fn x:B { " ++ v ++ " } fn y:B { H } fn z:B { x } }")]
  let jobs ← IO.ofExcept (Recheck.declarations [] (src "L"))
  let old := (Recheck.update [] jobs).map Recheck.Report.judgment
  for text in ["H","missing"] do
    let next ← IO.ofExcept (Recheck.declarations old (src text))
    let observe := fun (r : Recheck.Report) => (r.name, r.judgment.checked.isOk)
    let expected := (Recheck.update [] next).map observe
    unless (expected.all Prod.snd) == (text == "H") do throw (IO.userError "invalid fixture")
    for s in [Schedule.forward,Schedule.reverse] do
      for widths in [[],[1,1,1,1],[0,2,1,0,2],[20]] do
        let saved := fun (js : List Recheck.Job) => if js.length == 1 then old.reverse else []
        let result := Recheck.parallel s (.cut widths) saved next
        unless result.map observe == expected do throw (IO.userError s!"changed result for {widths}")

#print axioms Surface.Recheck.parallel_independent
