import Yuta.Surface_Minimal

namespace Tests.Minimal
open Surface Surface.Recheck Surface.Recheck.Minimal

-- Even for all boolean inputs there is no least sufficient set:
-- either true input suffices for OR, their intersection does not.
private def bit (w : Bool × Bool) (side : Bool) := if side then w.1 else w.2
private def either (w : Bool × Bool) := w.1 || w.2
private def table := [(false,false),(false,true),(true,false),(true,true)]
#guard supports table [true,false] bit either == [[false],[true]]
#guard forced table [true,false] bit either == []
#guard supports table [true,false] bit (fun w => w.1 && w.2) == [[true,false]]
#guard forced table [true,false] bit (fun w => w.1 && w.2) == [true,false]
#guard supports table [] bit either == []
-- Irrelevant tests are eliminated before constructing subsets.
#guard supports [false,true] (List.range 100) (fun w k => w || k != 42) id == [[42]]

-- This is a semantic counterexample over the entire domain, independent
-- of list order, the enumeration algorithm and the surface evaluator.
theorem noLeast :
    let ok := Sufficient (fun _ => True) (fun w x => bit w x = true)
      (fun w => either w = true)
    ¬ ∃ xs, ok xs ∧ ∀ ys, ok ys → xs ⊆ ys := by
  intro ok
  rintro ⟨xs,safe,least⟩
  have left : ok [true] := by
    intro w _ pass
    have h : w.1 = true := pass true (by simp)
    simp [either,h]
  have right : ok [false] := by
    intro w _ pass
    have h : w.2 = true := pass false (by simp)
    simp [either,h]
  have bad := safe (false,false) trivial (by
    intro x hx
    have a := List.mem_singleton.mp (least _ left hx)
    have b := List.mem_singleton.mp (least _ right hx)
    simp [a] at b)
  contradiction

-- Single deletions can get stuck at a nonminimal answer when success
-- is not monotone. Removing both extras leaves a valid proof again.
#guard search [1,2,3] (fun xs => xs == [1] || xs == [1,2,3]) == [[1]]

private def src (f g : String) : Sources := [("s","Spec S { data B { L; H; }
 fn f: B { " ++ f ++ " } fn g: B { " ++ g ++ " }
 fn either: B { match f { L => g; H => H; } }
 fn k(b: B): B { H } fn ignore: B { k(f) } }")]
private def alt := [src "L" "H", src "H" "L", src "L" "L"]
private def f := Premise.answer ⟨"S.f",[]⟩
private def g := Premise.answer ⟨"S.g",[]⟩

private def observations : Err Bool := do
  let a ← edit [] (src "H" "H")
  let watch := [Call.mk "S.either" []]
  let (rows,sets) ← analyse a.2 alt ["S.f","S.g"] watch
  unless sets.length == 4 && sets.contains [f] && sets.contains [g] &&
      sets.contains [.definition "S.f"] && sets.contains [.definition "S.g"] do return false
  if (analyse a.2 alt ["S.f"] watch).isOk then return false
  unless answers rows [f,g] == [[g],[f]] &&
      (counterexample rows [f] f).map (·.index) == some 2 do return false
  -- Single edits alone miss the joint failure.
  let partialRows ← explore a.2 (alt.take 2) [f,g] watch
  unless answers partialRows [f,g] == [[]] do return false
  let (_,ignore) ← analyse a.2 alt ["S.f","S.g"] [⟨"S.ignore",[]⟩]
  unless ignore == [[]] do return false
  -- A different definition may have the same answer.
  let same ← explore a.2 [src "k(H)" "L"] [.definition "S.f",f] [⟨"S.f",[]⟩]
  unless same.head?.any (fun r => r.agreed == [f] && r.preserves) do return false
  return !(explore a.2 alt [f] [⟨"S.missing",[]⟩]).isOk &&
    !(explore a.2 [src "Z" "L"] [f] watch).isOk

#guard observations.toOption == some true

private def law (x y : String) : Sources := [("s","Spec S { data B { L; H; }
 fn f: B { " ++ x ++ " } fn g: B { " ++ y ++ " }
 law p: f == H { refl } law q: g == H { refl } law r: f == f { refl } }")]

private def checksNeeded : Err Bool := do
  let base := law "H" "H"
  let edits := [base,law "L" "H",law "H" "L",law "L" "L"]
  let saved := (← recheck [] base .declarations).map Report.event
  let jobs ← plan .declarations base
  let some p := jobs.find? (·.name == "S.p") | return false
  let some r := jobs.find? (·.name == "S.r") | return false
  let roots := ["S.p","S.q","S.r"]
  let cold ← checkEdits [] edits roots
  let hot ← checkEdits saved edits roots
  let correlated ← checkEdits saved [base,law "L" "L"] roots
  return correlated == [["S.q"],["S.p"]] && cold == [["S.p","S.q"]] && hot == cold &&
    contexts saved p == [["S.f"]] && contexts [] p == contexts saved p &&
    bodies r == ["S.f"] && contexts saved r == [[]] &&
    (← declaration saved base "S.r") == [[]] &&
    (← declaration saved base "S.p") == [["S.f"]] &&
    (← checkEdits saved edits ["S.r"]) == [[]]

#guard checksNeeded.toOption == some true

private def ident (b : String) : Sources :=
  [("s","Spec S { data B { L; H; } fn id(x: B): B { " ++ b ++ " } }")]

private def alternatives : Err Bool := do
  let a ← edit [] (ident "x")
  let (c,_) ← a.2.compareEdit (ident "match x { L => L; H => H; }") ["S.id"] ["S.id"]
  let provider := fun k => parse "p" ("Spec " ++ k ++
    " -> Exchange { use S; law id_same(x) { match x { L => refl; H => refl; } } }")
  let extra := (← provider "P") ++ (← provider "Q")
  -- Each works alone. Both together supply the same proof twice.
  return c.pending == ["id_same"] && proofs c [] == [] &&
    proofs c extra == [["Q"],["P"]] && !(c.finish extra).isOk

#guard alternatives.toOption == some true

#print axioms noLeast
#print axioms search_iff
#print axioms supports_iff
#print axioms least_iff
#print axioms transfer
#print axioms finite_basis
#print axioms witnesses_iff
#print axioms contexts_iff
#print axioms rechecks_iff
#print axioms proofs_iff
#print axioms answers_iff
#print axioms compare_sound
#print axioms counterexample_exists
end Tests.Minimal
