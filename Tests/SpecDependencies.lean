import Yuta.Surface.Dependencies
import Yuta.Surface.Recheck

namespace SpecDependencies
open Surface Yuta.Term

private def project (a : Expr) : Option (Nat × List Nat) := do
  let d ← (default : Surface.Kernel).push (.const "A" ⟨.index,.univ 0⟩ none)
  let d ← d.push (.const "X" ⟨.index,.univ 0⟩ none)
  let d ← d.push (.const "x" ⟨.pass .reuse,.global "A"⟩ none)
  let d ← d.push (.const "Y" ⟨.index,.univ 0⟩ none)
  let z ← d.project? (.global "x") a
  return (z.direct,z.positions)

-- Placement contracts the redex, but checking its argument still needs X.
#guard project (.global "A") == some (10,[1,3])
#guard project (.app (.lam .many .index (.univ 0) (.global "A")) (.global "X")) == some (14,[1,3])
#guard (project (.app (.lam .many .index (.univ 0) (.global "A")) (.global "missing"))).isNone
#guard (project (.global "X")).isNone

-- The term alone requests position 0. Its type requests 2, whose type requests 3.
#guard Yuta.Typing.dependencies [⟨.index,.var 1⟩,⟨.index,.univ 0⟩,⟨.index,.var 0⟩,⟨.index,.univ 1⟩] 1 == [0,2,3]

private def probe (src : String) : Err String := do
  let ms ← parse "test" src
  let pr ← Choose.decided ms
  let b ← accept pr
  b.core.run "C.read" []

private def expect (src result : String) (error := false) : IO Unit := do
  match probe src with
  | .ok s => unless !error && s == result do throw (IO.userError s!"unexpected result {s} for {src}")
  | .error e => unless error && e.contains result do throw (IO.userError s!"{e} for {src}")

#eval show IO Unit from do
  let s := "Spec S { data B { L; H; } fn f: B; law ok: f == L; } "
  let c := "Spec C { use S; fn read: B { f } }"
  let pair := "Spec (I,P) -> S { fn f { L } law ok { refl } } "
  let separate := "Spec I -> S { fn f { L } } Spec P -> S(I) { law ok { refl } } "
  expect (s ++ pair ++ c) "L"
  expect (s ++ separate ++ c) "L"
  expect (s ++ pair.replace "{ L }" "{ H }" ++ c) "two sides differ" true
  expect (s ++ pair ++ c.replace "{ f }" "{ f } law guess: f == L { refl }") "two sides differ" true
  let q := "Spec Q -> S(I) { law ok { refl } } "
  expect (s ++ pair ++ q ++ c) "or (I, Q)" true
  expect (s.replace "Spec S" "Spec (I,Q) : S" ++ pair ++ q ++ c) "L"
  expect (s.replace "Spec S" "Spec (J,P) : S" ++ pair ++ "Spec J -> S { fn f { L } } " ++ c)
    "expected S(J)" true
  expect ("Spec T { data D { V; } law a: V == V; } Spec R -> T() { law a { refl } } " ++ s ++ pair ++ c) "L"
  let imports := "Spec D { data B { L; H; } } Spec A { use D; fn x: B { L } } Spec Z { use D; fn x: B { H } } Spec S { use D; fn f: B; law ok: f == f; } "
  expect (imports ++ "Spec I -> S { use A; fn f { x } } Spec P -> S(I) { use Z; law ok { refl } } " ++ c) "L"
  let both := "Spec (I,P) -> S { use A; use Z; fn f { x } law ok { refl } } "
  expect (imports ++ both ++ c) "declared in A and in Z" true
  expect (imports ++ both.replace "{ x }" "{ A.x }" ++ c) "L"

-- With a stable abstract interface, both answers type-check. Only the
-- implementation and its evidence share a changed input.
#eval show IO Unit from do
  let files := fun x => [("s","Spec S { data B { L; H; } fn f: B; law ok: f == f; }"),
    ("i","Spec (I,P) -> S { fn f { " ++ x ++ " } law ok { refl } }"),
    ("c","Spec C { use S; fn read: B { f } }")]
  let old ← IO.ofExcept (Recheck.recheck [] (files "L"))
  let cache := old.map Recheck.Report.event
  let jobs ← IO.ofExcept (Recheck.plan .modules (files "H"))
  let prior := jobs.map (Recheck.check cache)
  let new ← IO.ofExcept (Recheck.recheck cache (files "H"))
  unless (old ++ new).all (·.judgment.checked.isOk) &&
      (prior.filter (·.reused)).map (·.name) == ["S","C"] &&
      -- P now sees a longer path than I, so both inputs change.
      (new.filter (·.reused)).map (·.name) == ["S","C"] do
    throw (IO.userError (reprStr (new.map fun r => (r.name,r.reused,r.judgment.checked.isOk))))

#print axioms Surface.Kernel.project_ok
#print axioms Surface.Kernel.project_iff
#print axioms Surface.Kernel.project_selected
#print axioms Yuta.Admission.Linked.exchange
#print axioms Yuta.Admission.Filling.trans
end SpecDependencies
