import Yuta.Surface_Derivation
import Yuta.Kernel_Topological

namespace Tests.Parallel
open Yuta.Admission Dependency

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
#guard (scope (pairOver [] high low)).at_ (Yuta.Metatheory.run Ren.exchange.sub (.var 0)) == .univ 0

open Surface Surface.Recheck

private def source := "Spec S { data B { L; H; } fn a:B { L } fn b:B { H } " ++
  "fn x:B { a } law p:x == L { refl } law q:b == H { refl } }"

private def observe (r : Err World) : Bool × String :=
  match r.bind (·.run "S.x" []) with
  | .ok value => (true,value)
  | .error msg => (false,msg)

def main : IO Unit := do
  let first ← IO.ofExcept (edit [] [("s",source)])
  let bad := (source.replace "a:B { L }" "a:B { H }").replace "b:B { H }" "b:B { L }"
  -- Selecting the first failure in completion order would be observable.
  let wrong ← IO.ofExcept (parse "s" bad)
  let errors := ((splitJob [] ⟨"S",wrong⟩).map (derive [])).filterMap fun r =>
    match r.judgment.result with
    | .error msg => some (r.name,msg)
    | .ok _ => none
  let [("S.p",p),("S.q",q)] := errors | throw (IO.userError "expected two errors")
  unless p != q do throw (IO.userError "distinct locations collapsed")
  let changed := bad.replace "x == L" "x == H" |>.replace "b == H" "b == L"
  for text in [source,bad,changed] do
    let ms ← IO.ofExcept (parse "s" text)
    let expected := observe ((resume [] ms).map Session.restore)
    if text == bad then
      unless !expected.1 && expected.2.contains "two sides differ" do throw (IO.userError expected.2)
    else
      unless expected == (true,if text == source then "L" else "H") do throw (IO.userError expected.2)
    for s in [Schedule.forward,Schedule.reverse] do
      for widths in [[],[1,1,1,1,1],[0,2,1,0,2],[10]] do
        let saved := fun (js : List Job) => if js.length == 1 then first.2.history else []
        let result := parallel s (.cut widths) saved first.2.history.reverse ms
        unless observe result == expected do throw (IO.userError s!"changed result for {widths}")

#eval main
#print axioms Topological.iff_swaps
#print axioms Topological.built_iff
#print axioms Schedule.parallelMap_eq
#print axioms parallel_independent
end Tests.Parallel
