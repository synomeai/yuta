import Yuta.Surface.Change

namespace Tests.Change
open Surface Surface.Recheck

private def src := "Spec S { data B { L; H; } fn f: B { L } fn g: B { f }
  fn fixed: B { H } law p: f == f { refl } fn k(x: B): B { L } fn y: B { k(f) } }"

private def compare (s t : String) (keys obs : List String) : Err Recheck.Change := do
  let a ← edit [] [("x",s)]
  return (← a.2.compareEdit [("x",t)] keys obs).1

private def examples : Err Bool := do
  let t := src.replace "f: B { L }" "f: B { H }"
  let inspect := fun k => compare src t ["S.f"] [k]
  -- Type reuse cannot justify equality of results.
  let g ← inspect "S.g"
  unless g.rechecked == ["S.f"] && g.pending == ["g_same"] && !g.finish.isOk &&
      g.before.inside == ["S.g","S.f"] && g.before.imports == ["S.B"] do return false
  -- A used argument need not affect the result.
  let y ← inspect "S.y"
  unless y.after.inside.contains "S.f" && y.after.imports.contains "S.k" &&
      y.comparison.isSome && y.pending.isEmpty && y.finish.isOk do return false
  let p ← inspect "S.p"
  let fixed ← inspect "S.fixed"
  unless p.comparison.isNone && p.finish.isOk && fixed.before.inside.isEmpty &&
      fixed.comparison.isNone do return false
  let cut ← compare src (src.replace "g: B { f }" "g: B { H }") ["S.g"] ["S.g"]
  unless cut.before.imports.contains "S.f" && !cut.after.imports.contains "S.f" do return false
  let part := "Spec S { data B { L; H; } fn f: B; } Spec I -> S { fn f { L } }"
  let pub ← compare part (part.replace "{ L }" "{ H }") ["S.f"] ["S.f"]
  unless pub.pending == ["f_same"] && pub.after.inside.contains "I.f" do return false
  let state := "Spec S { data B { L; H; } type A; fn start: A; fn see(a: A): B;
    fn g: B { see(start) } } Spec I -> S { type A { F; G; } fn start { F }
    fn see(a) { match a { F => L; G => L; } } }"
  let moved := state.replace "{ F }" "{ G }"
  let hidden ← compare state moved ["S.start"] ["S.g"]
  let visible ← compare state moved ["S.start"] ["S.start"]
  unless hidden.pending.isEmpty && hidden.finish.isOk && visible.pending.contains "moveA" &&
      visible.pending.contains "start_same" && !visible.finish.isOk do return false
  let poly := "Spec S { data B { L; H; } fn f: B { L } fn id[T](x: T): T { x }
    fn g: B { id(f) } }"
  let generic ← compare poly (poly.replace "{ L }" "{ H }") ["S.f"] ["S.g"]
  unless generic.pending == ["g_same"] && generic.before.imports.contains "S.id" do return false
  let assumed := "Spec S { data B { L; H; } fn f: B { L } law p: f == f; }"
  if (compare assumed (assumed.replace "{ L }" "{ H }") ["S.f"] ["S.p"]).isOk then return false
  let strong := src.replace "f == f" "f == L"
  let broken := t.replace "f == f" "f == L"
  -- Both programs in the second pair check, but the property changed.
  return !(compare strong broken ["S.f"] ["S.p"]).isOk &&
    !(compare strong (t.replace "f == f" "f == H") ["S.f","S.p"] ["S.p"]).isOk &&
    !(compare src t [] ["S.g"]).isOk && !(inspect "S.unknown").isOk

#guard examples.toOption == some true

-- Two independently filled operations, all pairs of tables and all
-- observation subsets. An unrelated changed answer must not leak in.
#eval show IO Unit from do
  let table := fun f g => "Spec S { data B { L; H; } fn f: B; fn g: B; }
    Spec I -> S { fn f { " ++ f ++ " } fn g { " ++ g ++ " } }
    Spec C { use S; fn see: B { f } }"
  let bits := ["L","H"]
  for a in bits do
    for b in bits do
      let old ← IO.ofExcept (edit [] [("x",table a b)])
      for x in bits do
        for y in bits do
          let next ← IO.ofExcept (old.2.advance [("x",table x y)])
          let keys := (if a != x then ["I.f"] else []) ++ (if b != y then ["I.g"] else [])
          for obs in [[],["C.see"],["S.g"],["C.see","S.g"]] do
            let c ← IO.ofExcept (old.2.change next.2 keys obs)
            let want := (if b != y && obs.contains "S.g" then ["g_same"] else []) ++
              (if a != x && obs.contains "C.see" then ["see_same"] else [])
            unless c.pending == want && c.finish.isOk == want.isEmpty &&
                (c.before.inside.contains "I.f" == (a != x && obs.contains "C.see")) do
              throw (IO.userError (reprStr (a,b,x,y,obs,c.before,c.pending,want,c.finish.isOk)))

#print axioms Versions.observationTypes_iff
#print axioms Boundary.slice_iff
#print axioms Boundary.imports_least
#print axioms Boundary.imports_stable
#print axioms Session.rechecked_iff
#print axioms Session.cold
#print axioms Recheck.Change.finish_iff
end Tests.Change
