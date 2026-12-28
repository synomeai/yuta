import Tests.SourceProof.Meaning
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
      if (settled all m {} "test" ((Syn.name {} "f" []).resolve (.at all m)).names).isOk != decide (winners.length ≤ 1) then return false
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
-- The label of a pair binds nothing. Only a type `(x: A, B)` has a variable.
#guard calls "f" "(f: Z, f(Z))" == some 1
#guard calls "f" "(f: f(Z), f(Z))" == some 2
#guard calls "f" "fn(y: (f: T, U(f))) { f(y) }" == some 1
#guard calls "f" "{ let p: (f: T, U(f(Z))) = Z; p }" == some 0
-- A name with type arguments is a declaration, whatever variables there are.
#guard calls "f" "{ let f = Z; f[T](f) }" == some 1
#guard calls "f" "{ let f = Z; f(f[T]) }" == some 1

private def depends (x src : String) : Option Bool := do return (← (parseTerm src).toOption).dependsOn x
#guard depends "x" "(x: A, B(x))" == some false
#guard depends "x" "(y: A, B(x))" == some true
#guard depends "x" "(y: A, B((x: Z, x)))" == some true
#guard depends "N" "(n: N, N)" == some false

/-! A declaration is the same as what is printed for it, wherever that is written. -/
private def again (src : String) : Bool :=
  let items := fun (s : String) => ((parse "" s).toOption.getD []).flatMap (·.items)
  let xs := items s!"Library M {"{"} {src} {"}"}"
  let ys := items ("\n\n" ++ (Module.text {pos := {}, role := .library, name := "M", items := xs}))
  !xs.isEmpty && xs.length == ys.length && (xs.zip ys).all fun (a,b) => a.same b
#guard again "data N { 0; S(N) = 1; } data B { A = 0; B(x: N) = 2; } type D[T](n: N) { C(once x: T, x == x): D[T](Z); }"
#guard again "fn f[T](g: type (x: T) -> (T, T), ghost n: N): (a: N, a == n) { let once (a, _) = g(n); rewrite <- h; match a as e { S(k) => (x: k, fn(y, _) { y }); _ => ?q; } } law l;"
#guard !((parse "" "Library M { data N { A = 0; B = 1; } data N { A = 1; B = 0; } }").toOption.getD []).any fun m =>
  match m.items with | [a,b] => a.same b | _ => true

/-! What a declaration means does not depend on the names of its variables, and
writing the meaning gives back what was read. -/
private def both (f g : String) : Option (Resolved × Resolved × Bool) := do
  let [m] ← (parse "" ("Library M { data N { Z; S(N); } fn h(n: N): N { n } " ++ f ++ " " ++ g ++ " }")).toOption | none
  let s := Place.at [m] m
  let [a,b] := m.items.drop 2 | none
  return (a.resolve s,b.resolve s,(oneName [m]).all fun n => (n.items.zip m.items).all fun (i,j) => i.text == j.text)
private def alike (f g : String) : Option (Bool × Bool) := (both f g).map fun (a,b,back) => (a.item.same (b.item.called a.item.name),back)
#guard alike "fn f(x: N): (a: N, a == x) { match x { S(k) => (h(k), refl); y => (y, refl); } }"
  "fn g(y: N): (x: N, x == y) { match y { S(x) => (h(x), refl); k => (k, refl); } }" == some (true,true)
#guard alike "fn f(x: N, y: N): N { x }" "fn g(x: N, y: N): N { y }" == some (false,true)
#guard alike "fn f(x: N): (N, N) { (x: h(x), x) }" "fn g(y: N): (N, N) { (k: h(y), y) }" == some (true,true)
#guard alike "fn f[T](x: T): N { h(Z) }" "fn g[N](x: N): N { h(Z) }" == some (false,true)
#guard alike "fn f(h: N): N { h }" "fn g(h: N): N { M.h(h) }" == some (false,false)

/-! What `refs` leaves out does not matter to what an expression computes. All
expressions of two levels from the ones below, at two values for each variable. -/
private def names := ["a","b"]
private def var (x : String) : Syn := .name {} x []
private def level (xs ys : List Syn) : List Syn := xs.flatMap fun x => ys.flatMap fun y =>
  (["","a","b"].map fun l => Syn.tuple {} (.mk {} none l (some x)) y) ++
  names.flatMap fun n =>
    [.bind {} none (.var {} n) none x y,.call {} (.lam {} [.mk {} none n none] y) [x],
      .cases {} x n [(.ctor {} "S" [.var {} "a"],y),(.wild {},y)],
      .cases {} x "" [(.tuple {} (.var {} n) (.wild {}),y),(.var {} n,y)],
      .rewrite {} false x y]
private def small : List Syn := [var "a",var "b",.name {} "Z" []]
private partial def same : Meaning.Val → Meaning.Val → Bool
  | .con c xs,.con d ys => c == d && xs.length == ys.length && (xs.zip ys).all fun (x,y) => same x y
  | .pair x y,.pair z w => same x z && same y w
  | .proof,.proof => true
  | _,_ => false
private def values : List Meaning.Val := [.con "Z" [],.con "S" [.con "Z" []],.pair (.con "Z" []) (.con "Z" [])]
private def steady (e : Syn) : Bool := names.all fun n => (e.refs []).contains n || names.all fun m => m == n || values.all fun w =>
  let run := fun v => Meaning.evalAt [] 9 "" [(n,v),(m,w)] e
  match values.map run with
  | r::rs => rs.all fun q => match r,q with | some x,some y => same x y | none,none => true | _,_ => false
  | [] => true
private def two := level small small
#guard two.all steady
#guard (level two small ++ level small two).all steady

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
  Proof M : A(B) { }" == some (some "B.f",some "B")
#guard owner "Library A { fn f: N { Z } } Library B { use A; fn f: N { S(Z) } }
  Library M { use B; }" == some (none,none)
#guard Surface.Names.walk (fun _ => []) (List.replicate 4096 "x" ++ ["y"]) ["x","y"] == ["x","y"]

-- What is written out is read back as the same program.
private def back (e : String) : Bool := Id.run do
  let .ok ms := parse "test" ("Library L { fn f: " ++ e ++ " { match " ++ e ++ " as h { _ => x; } } }") | return false
  let .ok ns := parse "test" ("\n".intercalate (ms.map Module.text)) | return false
  return ms.length == ns.length && (ms.zip ns).all fun (m,n) => m.same n
#guard ["(A)","(A, B)","((A, B), C)","((A, B) -> C)","((A) -> C)","(type (a: A, B) -> C)","(x == y)","(x == (a, b))",
  "(x == (A -> B))","(x == ((A, B) -> C))","((x == y) -> z == w)","((A -> B) -> C)","f(x, (A, B) -> C)"].all back

#print axioms Surface.Names.call_lookup
#print axioms Surface.Syn.call_iff
#print axioms Surface.Names.correct
#print axioms Surface.Names.lookup
#print axioms Surface.Names.reorder
#print axioms Surface.visible_iff
#print axioms Surface.Syn.call_is_free
end Tests.SurfaceNames
