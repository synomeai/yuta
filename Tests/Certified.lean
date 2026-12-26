import Surface.Certify

/-! **The premises of `Program.right` can be met.** `certify` is run on programs
that `yuta` builds. What it returns is a proof of all the premises, so each
`#guard` here is a program for which the theorem says something. -/
namespace Tests.Certified
open Surface UK2 UK3 Reread

def sourcesOf (all : List Module) (b : World) (w : World) : List Module := sources all w (mapOf b.env.kernel) (eqsOf b.env.kernel w)
def load (text : String) : Option (List Module × World) := do
  let all ← (parse "program" text).toOption
  let b ← (build all).toOption
  some (all,b.world)

/-- Data, data with a type argument, functions that call each other and a law
about them. `two` and `lengths` have no parameters, so they have values. -/
def small : String := "Library M { data N { Z; S(N); } data List[T] { Nil; Cons(T, List[T]); }
  fn add(reuse a: N, reuse b: N): N { match a { Z => b; S(k) => S(add(k, b)); } }
  fn length(l: List[N]): N { match l { Nil => Z; Cons(x, r) => add(S(Z), length(r)); } }
  fn two(): N { add(S(Z), S(Z)) }
  fn lengths(): N { match two() { Z => Z; S(k) => length(Cons(k, Cons(two(), Nil))); } }
  law zero(a: N): add(a, Z) == a { match a { Z => refl; S(k) => { rewrite zero(k); refl } } } }"

def isTwo : Meaning.Val → Bool | .con "S" [.con "S" [.con "Z" []]] => true | _ => false

#guard ((load small).map fun (all,b) => (certify all b (sourcesOf all b)).isSome) == some true
/-! The values of the source, each with a proof that the kernel's term stands for it. -/
#guard ((load small).bind fun (all,b) => (answer? all b (sourcesOf all b) 30 "M" "two").map (isTwo ·.val)) == some true
#guard ((load small).bind fun (all,b) => (answer? all b (sourcesOf all b) 30 "M" "lengths").map (isTwo ·.val)) == some true
/-! `Reread.compared` for one function, whose body splits a value. -/
#guard ((load small).map fun (all,b) => (compared? all b (sourcesOf all b) "M" "lengths").isSome) == some true

/-! `Program.total`: the functions that have a value at all arguments, by a proof.
In `applied?` the arguments are there too, so no premise is left open. -/
#guard ((load small).map fun (all,b) => ["add","length","two","lengths","zero"].map fun x => (total? all b (sourcesOf all b) "M" x).map (·.val.2)) ==
  some [some 2,some 1,some 0,some 0,some 1]
#guard ((load small).map fun (all,b) => (applied? all b (sourcesOf all b) "M" "add" ["two","lengths"]).isSome) == some true
#guard ((load small).map fun (all,b) => (applied? all b (sourcesOf all b) "M" "add" ["two"]).isSome) == some false

/-- What is not structural is outside of the plan, also where `yuta` accepts it:
a function that is a parameter is called, and an argument is put together again. -/
def outside : String := "Library M { data N { Z; S(N); }
  fn at(f: (n: N) -> N, n: N): N { f(n) }
  fn half(reuse n: N): N { match n { Z => Z; S(k) => match k { Z => Z; S(j) => S(half(j)); } } }
  fn again(reuse n: N): N { match n { Z => Z; S(k) => match k { Z => Z; S(j) => again(S(j)); } } }
  fn after(n: N): N { again(half(n)) } }"
#guard ((load outside).map fun (all,b) => ["at","half","again","after"].map fun x => (total? all b (sourcesOf all b) "M" x).isSome) == some [false,true,false,false]

/-- Not every program: a `fn(...)` that is read before its type is known is outside. -/
def waiting : String := "Library M { data N { Z; S(N); } fn at(f: (n: N) -> N, n: N): N { f(n) } fn use_(n: N): N { at(fn(x) { x }, n) } }"
#guard (load waiting).isSome
#guard ((load waiting).map fun (all,b) => (certify all b (sourcesOf all b)).isSome) == some false

/-- A law with `inject` is not read. The theorem has no value for what takes one
from it (`took`), and still speaks of the rest (`one`). -/
def injected : String := "Library M { data N { Z; S(N); }
  law some(index a: N, index b: N, e: S(a) == S(b), n: N): (m: N, a == b) { (n, inject(e)) }
  fn took(): N { let (m, e) = some(Z, Z, refl, Z); m } fn one(): N { S(Z) } }"
#guard ((load injected).map fun (all,b) => (certify all b (sourcesOf all b)).isSome) == some true
#guard ((load injected).map fun (all,b) => ((answer? all b (sourcesOf all b) 30 "M" "took").isSome,(answer? all b (sourcesOf all b) 30 "M" "one").isSome)) == some (false,true)

/-- The examples, without those that have a `fn(...)`. -/
def examples : List (List String) := [["Words"],["Laws"],["Count"],["Large"],["Deep"],["Indexed"],
  ["Pairs"],["Guarded"],["Desk"],["Compiler"],["Box/Spec","Box/Twice","Box/Client"],["Frame/Spec","Frame/Direct"],
  ["Queue/Spec","Queue/Chain","Queue/Client"],["Machine/Spec","Machine/Counter"],["Policy/Spec","Policy/Recent"],
  ["Lending/Shelf"],["Sort/Spec","Sort/Direct"]]
/-- The functions and laws with a body, and whether that body is `refl`. -/
def bodies (all : List Module) : List (String × Bool × Bool) := all.flatMap fun m => m.items.filterMap fun
  | .fn d => d.body.map fun b => (m.name ++ "." ++ d.name,d.law,isRefl b)
  | _ => none
/-! The theorem reads the sources that `sources` gives. There a law that the
reader does not compare has the body `refl` or none, so of such a law it says
only that the kernel has a proof of the statement, not that the proof is the one
that was written. The numbers say how many laws that is. -/
#eval show IO Unit from do
  let mut fns := 0
  let mut lost : List String := []
  let mut laws := 0
  let mut kept : List String := []
  let mut open_ : List String := []
  for ps in examples do
    let all := (← ps.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/One/{p}.yuta"))).flatten
    let b := (← IO.ofExcept (build all)).world
    unless (certify all b (sourcesOf all b)).isSome do throw (.userError s!"{ps}: a premise does not hold")
    let old := bodies all
    let new := bodies (sourcesOf all b {b with defs := running b})
    fns := fns + (old.filter (!·.2.1)).length
    laws := laws + (old.filter (·.2.1)).length
    lost := lost ++ ((old.filter fun d => !d.2.1 && !new.any (·.1 == d.1)).map (·.1))
    let src := sourcesOf all b {b with defs := running b}
    let plan := Structural.findPlan src
    unless Structural.structured src plan do throw (.userError s!"{ps}: the plan is not structured")
    open_ := open_ ++ src.flatMap fun m => m.items.filterMap fun
      | .fn d => if d.body.isSome && (plan m.name d.name).isNone then some (m.name ++ "." ++ d.name) else none
      | _ => none
    kept := kept ++ ((new.filter fun d => d.2.1 && !d.2.2).map (·.1))
  unless lost.isEmpty do throw (.userError s!"functions that the theorem does not read: {lost}")
  IO.println s!"{examples.length} programs, {fns} functions, all read; {laws} laws, {kept.length} read as written: {kept}; values not shown for {open_}"
end Tests.Certified
