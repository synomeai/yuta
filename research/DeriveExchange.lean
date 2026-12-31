import Yuta.Surface.Closed
import Yuta.Surface.Choose
import Yuta.Surface.Exchange

/-! Derive a migration from a shared public model. Only the input Spec is
used to propose code. Check both implementations and the resulting joint
program before returning any source. -/
open Surface

private def args (xs : List String) := ", ".intercalate xs
private def call (f : String) (xs : List String) :=
  if xs.isEmpty then f else f ++ "(" ++ args xs ++ ")"

private def propose (spec : Surface.Spec) : Err String := do
  let fs := spec.items.filterMap fun | .fn f => some f | _ => none
  let ds := spec.items.filterMap fun | .data d => some d | _ => none
  let some (loaded,view,load,model) := fs.findSome? fun f => do
    guard f.law
    let [p] := f.params | none
    let some (.name _ model []) := p.ty | none
    let some (.same _ (.call _ (.name _ v []) [.call _ (.name _ l []) [.name _ x []]]) (.name _ y [])) := f.out | none
    guard (p.name == x && x == y)
    return (f.name,v,l,model)
    | throw "expected a round-trip law view(load(d)) == d"
  let some loader := fs.find? (·.name == load) | throw "missing loader"
  let some (.name _ state []) := loader.out | throw "expected a simple state type"
  let some dataType := ds.find? (·.name == model) | throw "expected a public data type"
  let some ctors := dataType.ctors | throw "model must have public constructors"
  let rel := "Same" ++ state
  let move := "move" ++ state
  let mut branches := ""
  let mut cases_ := ""
  for k in ctors do
    let pat := call k.name ((List.range k.fields.length).map fun i => s!"x{i}")
    branches := branches ++ s!"{pat} => {load}@2({pat}); "
    cases_ := cases_ ++ s!"{pat} => rewrite {loaded}@2({pat}); refl; "
  let mut laws := ""
  for f in fs do
    if f.law || f.body.isSome || f.name == load || f.name == view then continue
    let some law := fs.find? (fun g => g.law && match g.out with
      | some (.same _ (.call _ (.name _ v []) [.call _ (.name _ op []) _]) _) =>
        v == view && op == f.name
      | _ => false)
      | throw s!"no model equation for {f.name}"
    let rest := (List.range (f.params.length - 1)).map fun i => s!"a{i}"
    let l := "s" :: rest
    let r := "t" :: rest
    laws := laws ++ s!"  law {f.name}_same({args (["s","t","h"] ++ rest)}) \{
    Seen({call f.name l}, {call (f.name ++ "@2") r}, \{
      rewrite {call law.name l}; rewrite {call (law.name ++ "@2") r};
      rewrite {view}_same(s, t, h); refl
    })
  }\n"
  return s!"Impl Move : Exchange \{
  use {spec.name}; use {spec.name}@2;
  data {rel}(a: {state}, b: {state}@2) \{
    Seen(index a: {state}, index b: {state}@2, {view}(a) == {view}@2(b)): {rel}(a, b);
  }
  fn {move}(s) \{ match {view}(s) \{ {branches}} }
}
Proof Moved : Exchange(Move) \{
  law moved{state}(s) \{
    Seen(s, {move}(s), \{ match {view}(s) \{ {cases_}} })
  }
  law {load}_same(d) \{ Seen({load}(d), {load}@2(d), \{ rewrite {loaded}(d); rewrite {loaded}@2(d); refl }) }
  law {view}_same(s, t, h) \{ match h \{ Seen(a, b, e) => e; } }
{laws}}
Spec Live \{
  use Exchange;
  fn swap(d: {model}): {model} \{ {view}@2({move}({load}(d))) }
  law preserved(d: {model}): swap(d) == d \{
    rewrite <- {view}_same({load}(d), {move}({load}(d)), moved{state}({load}(d)));
    {loaded}(d)
  }
}"

private def derive (spec old new : List Surface.Spec) : Err String := do
  let [m] := spec | throw "expected one Spec"
  unless m.of.isNone do throw "expected a Spec"
  let source ← propose m
  let extra ← parse "generated" source
  let checked := fun (part : List Surface.Spec) => do
    let all ← Choose.decided (spec ++ part) true
    return (release (← certify build all)).readable
  let v ← sideBySide (← checked old) (← checked new) false
  let exchange ← v.exchange
  unfilled v.all extra "belongs to a version"
  let all := oneName (← Choose.decided (v.all ++ [exchange] ++ extra))
  discard <| (release (← certify allAtOnce all)).close
  return source

def main (args : List String) : IO UInt32 := do
  let [s,a,b] := args | IO.eprintln "usage: lake env lean --run research/DeriveExchange.lean SPEC OLD NEW"; return 2
  let read := fun (p : String) => do return parse p (← IO.FS.readFile p)
  match deriveResult (← read s) (← read a) (← read b) with
  | .ok src => IO.println src; return 0
  | .error e => IO.eprintln e; return 1
where
  deriveResult (s a b : Err (List Surface.Spec)) : Err String := do derive (← s) (← a) (← b)
