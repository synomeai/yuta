import Yuta.Surface.AfterNames
import Yuta.Surface.Reread

namespace Tests.AfterNames
open Surface

/-- Compare actual checked kernel bodies, not the source printer. Missing
bodies or two failed translations never count as equal. -/
private def program (src : String) : Err World := do
  let all ← parse "names" src
  let b ← build all
  unless b.owed.isEmpty do throw "unfinished"
  Reread.everything all b
  return b.world

private def code (src : String) : Err UK2.Expr := do
  let w ← program ("Library A { data N { Z; S(N); } " ++ src ++ " }")
  let some e := w.env.globals.find? (·.name == "A.f") | throw "missing f"
  let .definition t := e.source | throw "no body"
  return t

private def compare (a b : String) (equal := true) : Bool :=
  match code a,code b with
  | .ok x,.ok y => (x == y) == equal
  | _,_ => false

#guard compare "fn f(x: N): N { x }" "fn f(f: N): N { f }"
#guard compare "fn f(x: N): N { let y = S(x); y }" "fn f(a: N): N { let a = S(a); a }"
#guard compare "fn f(x: N): N -> N { fn(y) { x } }" "fn f(a: N): N -> N { fn(b) { a } }"
#guard compare "fn f(x: N): N -> N { fn(y) { x } }" "fn f(x: N): N -> N { fn(x) { x } }" false
#guard compare "fn f(n: N): N { match n { Z => Z; S(k) => f(k); } }"
  "fn f(a: N): N { match a { Z => Z; S(b) => f(b); } }"
#guard compare "fn f(x: N, y: N): N { x }" "fn f(x: N, y: N): N { y }" false

-- Renaming an applied local through a special spelling in different scopes.
private def checkShadow (x : String) : Bool :=
  compare "fn f(g: N -> N): N { g(Z) }"
    ("fn f(" ++ x ++ ": N -> N): N { " ++ x ++ "(Z) }") &&
  compare "fn f(n: N): N { match n { Z => Z; S(k) => k; } }"
    ("fn f(n: N): N { match n { Z => Z; S(" ++ x ++ ") => " ++ x ++ "; } }") &&
  compare "fn f(n: N): N { let k = S(n); k }"
    ("fn f(n: N): N { let " ++ x ++ " = S(n); " ++ x ++ " }")

#guard ["f","n"].all checkShadow

-- A public reference is observable. A helper can change spelling
-- when every reference to it is changed as well.
private def result (helper body entry : String) : Err String := do
  let w ← program ("Library A { data N { Z; } fn " ++ helper ++ ": N { Z } fn f: N { " ++ body ++ " } }")
  run w entry []

#guard (result "inner" "inner" "A.f").toOption == some "Z"
#guard (result "other" "other" "A.f").toOption == some "Z"
#guard (result "other" "inner" "A.f").isOk == false
#guard (result "other" "other" "A.inner").isOk == false

-- Dispatch consumes the tag even though it ignores the family label.
private def branch (k : String) (j : Nat) : Option Nat := do
  let c := Machine.Code.elim [[],[]] [.node "R" 1 [], .node "R" 0 []] (.node k j [])
  let .node _ answer _ ← (Machine.evalAt 4 [] c).toOption | none
  some answer

#guard branch "A" 0 == some 1
#guard branch "B" 0 == some 1
#guard branch "" 1 == some 0

-- Renaming a module is invisible to this closed client after updating its
-- import, but the old spelling of its exported entry no longer works.
private def client (provider imported entry : String) : Option String := do
  let w ← (program ("Library " ++ provider ++ " { data N { Z; } fn zero: N { Z } } " ++
    "Library Client { use " ++ imported ++ "; fn f: N { zero } }")).toOption
  (run w entry []).toOption

#guard client "Before" "Before" "Client.f" == some "Z"
#guard client "After" "After" "Client.f" == some "Z"
#guard client "After" "Before" "Client.f" == none
#guard client "Before" "Before" "Before.zero" == some "Z"
#guard client "After" "After" "Before.zero" == none

-- Every combination of four bindings over a three-letter alphabet,
-- including shadowing, missed lookups and a non-injective change of names.
private def exhaustive : Bool := Id.run do
  let alphabet := ["a","b","c"]
  for a in alphabet do
    for b in alphabet do
      for c in alphabet do
        for d in alphabet do
          let ns := [a,b,c,d]
          let vs := ns.zip [2,4,6,8]
          for x in alphabet ++ ["missing"] do
            if vs.lookup x != Names.readAt [2,4,6,8] (Names.position x ns) then return false
            let f := fun y => if y == x then "target" else "other"
            if Names.position (f x) (ns.map f) != Names.position x ns then return false
  return true

#guard exhaustive
#guard Names.position "a" ["a","b"] != Names.position "a" ["b","a"]
#guard Names.position "b" ["a","b"] != Names.position "_" ["_","_"]

#print axioms Names.position_exact
#print axioms Names.by_position
#print axioms Names.position_map
#print axioms Names.no_collision
#print axioms Names.anonymous_gap
#print axioms Names.resolve_map
#print axioms Machine.eval_relabel
#print axioms Machine.no_universal_view
end Tests.AfterNames
