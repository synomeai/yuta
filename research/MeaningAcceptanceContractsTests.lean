import research.MeaningAcceptanceCoverage
import research.MeaningAcceptanceLaw
import research.MeaningAcceptanceTests

namespace Tests.C3Contracts
open Surface Tests.Certified Tests.C3 Yuta.Computation.Contracts
open Yuta.Computation.Original

def via (builder : Builder) (text : String) (f : World → List Module → Err Bool) : Err Bool := do
  let a ← parse "C3" text
  let c := release (← Surface.certify builder a)
  f c.world (← c.world.written a)

def functions (w : World) (full : List Module) : Err Bool := do
  let id := Yuta.Computation.Contracts.entry? w full "M" "identity" _ (identity? full)
  let use := Yuta.Computation.Contracts.entry? w full "M" "force" _ (force? full)
  return id.isSome && use.isSome

#guard (via build higherArg functions).toOption == some true
#guard (via build higherArg functions).toOption == some true

open Yuta.Computation.Mixed

/-- This particular test quantifies over *all* raw values, including values
which could never be proofs. The second arm makes it total on those too. -/
def totalLaw := (injected "").replace "refl => refl;" "refl => refl; _ => refl;"
/-- Another body of the law. -/
def changed := (injected "").replace "(n, match" "(S(n), match"

/-- A function took the first part of what this law gives, so another body of
the law gave another answer to an accepted program. Both programs are refused
now: a function takes no value from a law. -/
def taking := injected "fn took: N { let (m, e) = some(Z, Z, refl, Z); m }"

def refusal (text : String) : Option String :=
  match parse "C3" text with
  | .error _ => none
  | .ok a => match Surface.certify build a with | .error m => some (toString m) | .ok _ => none

#guard [taking,taking.replace "(n, match" "(S(n), match"].all fun s =>
  ((refusal s).map fun m => (m.splitOn "which gives a value").length == 2) == some true

def law (w : World) (full : List Module) : Err Bool :=
  return (mixed? w full).isSome

/-- Without that function the two bodies of the law stay apart as well. -/
def swap (builder : Builder) : Err Bool := do
  let a ← parse "C3" (injected "")
  let c ← parse "C3" changed
  let d ← Surface.certify builder c
  return !(Reread.everything a d.val).isOk && (← d.val.world.run "M.one" []) == "S(Z)" &&
    (basis? d.val.world.env.kernel (parts d.val.world (← d.val.world.written a)) (← d.val.world.written a)).isNone &&
    (mixed? d.val.world (← d.val.world.written a)).isNone

#guard (via build totalLaw law).toOption == some true
#guard (swap build).toOption == some true

def unfilled := "Spec Q { data N { Z; S(N); } fn get: N; fn use_: N { get } fn own: N { Z } }"

def checkOpen (w : World) (full : List Module) : Err Bool := do
  return (Meaning.body full "Q" "get").isNone && !(w.run "Q.use_" []).isOk &&
    (w.run "Q.own" []).toOption == some "Z" && !(w.env.kernel.module.items.all (·.body.isSome))
#guard (via build unfilled checkOpen).toOption == some true

/-- Neither an unsupported body nor an unresolved request counts as success. -/
def general (text : String) : Err Bool := do
  let a ← parse "C3" text
  let c := release (← Surface.certify build a)
  return (cover? c).isSome
#guard (general lambda).toOption == some true
#guard (general (injected "")).toOption == some true
#guard (general small).toOption == some true
#guard (general nested).toOption == some true

def renamed := "Spec Renamed { data T { A; B(T); }
  fn apply_(g: (item: T) -> T, val: T): T { g(val) }
  fn go(arg: T): T { apply_(fn(inner) { inner }, arg) }
  law pair(index left: T, index right: T, proof: B(left) == B(right), value: T):
    (z: T, left == right); }
Proof ByRenamed : Renamed {  law pair(index left: T, index right: T, proof: B(left) == B(right), value: T):
    (z: T, left == right) { (value, match proof { refl => refl; }) } }"
#guard (general renamed).toOption == some true
#guard (general changed).toOption == some true
#guard (general (changed.replace "S(n), match" "S(S(S(n))), match")).toOption == some true
#guard (general (renamed.replace "(value, match" "(B(B(value)), match")).toOption == some true
#guard (trial changed ⟨"M","one",[]⟩).toOption == some true

/-- A same-typed target is still not the declaration selected by the name. -/
def falseLink (w : World) (full : List Module) : Err Bool := do
  let good : Root := ⟨"M","two","M.two","M.two"⟩
  let other := {good with target := "M.one"}
  let both := {other with lookup := "M.one"}
  return (resolve? w full good).isSome && (resolve? w full other).isNone &&
    (resolve? w full both).isNone
#guard (via build (injected "fn two: N { Z }") falseLink).toOption == some true
#guard (general higherArg).toOption == some true
#guard (general unfilled).toOption == some false

/-- The higher-order example has an answer without a run of the composite
expression as a premise. -/
theorem concrete (a : List Module) (p q r i : Pos) :
    ∃ o, Meaning.Comp.gives (Meaning.applyAt a · (Yuta.Computation.C3.force p q r)
      [Yuta.Computation.Contracts.identity i]) o ∧ o = zero := by
  have value := idLive a (fun _ => True) i zero trivial
  have cl : Client a (Arrow a (fun f => Returns a f zero (AtValue zero))
      (fun _ => AtValue zero)) [Yuta.Computation.Contracts.identity i] (AtValue zero) :=
    .cons value .nil
  exact cl.progress forceLive

#eval show IO Unit from do
  let mut old := 0
  let mut new := 0
  let mut resolved := 0
  let mut generic := 0
  let mut totalKeys := 0
  let mut specialized := 0
  let mut aliases := 0
  let mut laws := 0
  let mut fns := 0
  for ps in examples do
    let a := (← ps.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta"))).flatten
    let c := release (← IO.ofExcept (Surface.certify build a))
    let full ← IO.ofExcept (c.world.written a)
    if (Reread.certify c.world.env.kernel (Reread.wholeOf full c.world) full).isSome then old := old + 1
    let roots := instances c.world
    totalKeys := totalKeys + roots.length
    specialized := specialized + (roots.filter fun r => r.lookup.contains '[').length
    aliases := aliases + (roots.filter fun r => r.lookup != r.target).length
    unless (cover? c).isSome do
      for r in entries c.world full do
        unless (resolve? c.world full r).isSome do throw (.userError s!"unresolved {r.lookup} -> {r.target}")
      throw (.userError s!"missing proof for {ps}")
    new := new+1
    for m in full do
      for i in m.items do
        let .fn f := i | continue
        unless f.body.isSome do continue
        if f.law then laws := laws+1 else fns := fns+1
        unless (Meaning.body full m.name f.name).isSome do throw (.userError f.name)
        if !f.tparams.isEmpty then
          generic := generic+1
          continue
        let some ⟨(p,g),_⟩ := Reread.meant? (pieces c.world full) m.name f.name
          | throw (.userError s!"unresolved {m.name}.{f.name}")
        let d := c.world.env.kernel
        unless (Reread.entry? d p g).isSome do throw (.userError s!"no entry: {g.key}")
        resolved := resolved+1
  unless totalKeys == 245 && specialized == 29 && aliases == 88 && new == 17 && resolved == 136 && generic == 23 && laws == 54 && fns == 105 do
    throw (.userError s!"検査した宣言が変わった {totalKeys} {specialized} {aliases} {new} {resolved} {generic} {laws} {fns}")
  IO.println s!"{old} -> {new} of {examples.length}, {fns} functions, {laws} laws, {generic} generic, {resolved} linked"
  IO.println s!"{totalKeys} linked keys, {specialized} specializations, {aliases} aliases"

#print axioms Basis.calls
#print axioms cover?
#print axioms Covered.allCalls
#print axioms Covered.totalCalls
#print axioms assemble
#print axioms force_iff
#print axioms mixed?
end Tests.C3Contracts
