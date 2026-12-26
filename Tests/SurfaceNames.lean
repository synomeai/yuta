import Yuta.Surface.Meaning
import Yuta.Surface.Versions

/-! Exhaust the 3-vertex graphs, including loops and cycles. The oracle
enumerates simple paths of length at most two, and uses no resolver. -/
namespace Tests.SurfaceNames
open Surface

private def labels := ["A","B","C"]

private def graph (edges defs : Nat) : List Module :=
  labels.zipIdx.map fun (m,i) =>
    let uses := labels.zipIdx.filterMap fun (n,j) =>
      if edges.testBit (3*i+j) then some (Item.use {} n) else none
    let f : FnDecl := {pos := {}, name := "f", law := false, out := none, body := some (.name {} "Z" [])}
    {pos := {}, role := .library, name := m, items := uses ++ if defs.testBit i then [.fn f] else []}

private def checkGraph (edges defs : Nat) : Bool := Id.run do
  let ms := graph edges defs
  for (m,i) in ms.zipIdx do
    let edge := fun (a b : Nat) => edges.testBit (3*a+b)
    let seen := fun j => i == j || edge i j || (List.range 3).any fun k => edge i k && edge k j
    let choices := labels.zipIdx.filterMap fun (x,j) =>
      if seen j && defs.testBit j then some x else none
    let winners := if defs.testBit i then [m.name] else choices
    let want := match winners with | [x] => some x | _ => none
    for all in [ms,ms.reverse] do
      let sight := visible all m
      if !decide sight.Nodup || !(labels.zipIdx.all fun (x,j) => sight.contains x == seen j) then return false
      if (settled all m {} "test" ["f"]).isOk != decide (winners.length ≤ 1) then return false
      if declares all m "f" != want.map (· ++ ".f") then return false
      if (Meaning.body all m.name "f").map Prod.fst != want then return false
  return true

private def allGraphs : Bool :=
  (List.range 512).all fun edges => (List.range 8).all fun defs => checkGraph edges defs

#guard allGraphs

private def calls (f : String) (src : String) : Option Nat := do
  let e ← (parseTerm src).toOption
  return (e.callsOf f []).length

#guard calls "f" "fn(f, y: T(f)) { f(y) }" == some 0
#guard calls "f" "fn(y: T(f), f) { f(y) }" == some 1
#guard calls "f" "match n as f { S(x) => f; Z => f; }" == some 0
#guard calls "f" "match n { S(f) => f; Z => f; }" == some 1
#guard calls "f" "{ let f = f(Z); f }" == some 1
#guard calls "f" "f(f(Z))" == some 2

-- A repeated path does not create a second declaration. A real second
-- provider must be ambiguous even if the first provider is closer.
private def owner (source : String) : Option (Option String × Option String) := do
  let ms ← (parse "test" source).toOption
  let m ← ms.find? (·.name == "M")
  return (declares ms m "f", (Meaning.body ms "M" "f").map Prod.fst)

#guard owner "Library A { fn f: N { Z } } Library B { use A; } Library C { use A; }
  Library M { use B; use C; }" == some (some "A.f", some "A")
#guard owner "Spec A { fn f: N; } Impl B : A { fn f { Z } }
  Library M { use A; use B; }" == some (some "B.f", some "B")
#guard owner "Spec A { fn f: N; } Impl B : A { fn f { Z } } Impl C : A { fn f { S(Z) } }
  Library M { use A; use B; use C; }" == some (none,none)
#guard owner "Spec A { fn f: N; } Impl B : A { fn f { Z } }
  Proof M : A for B { }" == some (some "B.f",some "B")
#guard owner "Library A { fn f: N { Z } } Library B { use A; fn f: N { S(Z) } }
  Library M { use B; }" == some (none,none)
#guard Surface.Names.walk (fun _ => []) (List.replicate 4096 "x" ++ ["y"]) ["x","y"] == ["x","y"]

theorem source_binder (a : Param) : Meaning.paramName a = a.asBinder.name := by
  obtain ⟨p,u,n,t⟩ := a
  by_cases h : n = ""
  · subst n
    cases t with
    | none => rfl
    | some t =>
      cases t <;> try rfl
      rename_i xs
      cases xs <;> rfl
  · simp [Meaning.paramName, Param.asBinder, h, Param.name]

#print axioms Surface.Names.call_lookup
#print axioms Surface.Syn.call_iff
#print axioms Surface.Names.correct
#print axioms Surface.Names.lookup
#print axioms Surface.Names.reorder
#print axioms Surface.visible_iff
#print axioms Surface.Syn.call_is_free
end Tests.SurfaceNames
