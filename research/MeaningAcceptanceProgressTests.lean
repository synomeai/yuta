import research.MeaningAcceptanceClients
import research.MeaningAcceptanceContractsTests
namespace Tests.C3Progress
open Surface Tests.Certified Tests.C3 Tests.C3Contracts Yuta.Computation.Original

def closedRec := "Library M { data N { Z; S(N); }
  fn add(reuse a: N, reuse b: N): N { match a { Z => b; S(k) => S(add(k,b)); } }
  fn two: N { add(S(Z),S(Z)) } }"

def fills (body : String) := unfilled ++ " Impl I : Q { fn get { " ++ body ++ " } }"
def capturing := "Library M { data N { Z; S(N); }
  fn at(f: (n: N) -> N, n: N): N { f(n) }
  fn go(y: N): N { at(fn(x) { y }, Z) }
  fn took: N { go(S(Z)) } }"

def inspectAll (a : List Module) : Err Bool := do
  let c := release (← Surface.certify build a)
  return (all? c).isSome

def check (s : String) := (parse "C3" s >>= inspectAll).toOption

/-- `counter?` speaks of a call of `get` with no arguments. The source has no
empty lists any more, so the tree is made here. -/
def calling (m : Module) : Module := {m with items := m.items.map fun
  | .fn d => .fn {d with body := d.body.map fun
    | .name p "get" [] => .call p (.name p "get" []) []
    | b => b}
  | i => i}

def refuted (builder : Builder) (s : String) :=
  (parse "C3" s).toOption.map fun a => (counter? builder (a.map calling) "Q").isSome

#guard [build].all fun b =>
  refuted b unfilled == some true && refuted b (fills "Z") == some false
#guard [closedRec,small,lex,nested,injected "",changed,byNumber,byLibrary,fills "Z",fills "S(Z)"].all fun s => check s == some true
#guard [higherArg,capturing,unfilled,byItself].all fun s =>
  check s == some false
#guard (trial capturing ⟨"M","took",[]⟩).toOption == some true
#guard ["Z","S(Z)"].all fun s =>
  (trial (fills s) ⟨"Q","use_",[]⟩).toOption == some true &&
  (via build (fills s) (fun w _ => return (← w.run "Q.use_" []) == s)).toOption == some true

#eval show IO Unit from do
  let mut total := 0
  let mut keys := 0
  for ps in examples do
    let a := (← ps.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta"))).flatten
    let c := release (← IO.ofExcept (Surface.certify build a))
    let w := c.world
    let full ← IO.ofExcept (w.written a)
    if (all? c).isSome then
      total := total + 1
      keys := keys + (instances w).length
      IO.println s!"total {ps}"
    else
      let cert := (Reread.certify w.env.kernel (parts w full) full).isSome
      let plan := Structural.findPlan full
      let missing := (entries w full).filter fun r => match Meaning.body full r.home r.name with
        | none => true
        | some (m,d) => (plan m d.name).isNone
      IO.println s!"partial {ps} certified={cert} outside plan={(missing.map (·.lookup)).eraseDups}"
  -- Pairs now has a complete comparison as well. Only Deep is outside the plan.
  unless total == 16 && keys == 221 do throw (.userError s!"宣言をすべて覆う証明の数が変わった {total} {keys}")
  IO.println s!"{total} of {examples.length} all-entry certificates, {keys} linked keys"
#guard [build].all fun b =>
  ((parse "C3" higherArg).toOption.map fun a => (closedCounter? b a).isSome) == some true
#print axioms Covered.exactDemand
#print axioms demand_iff
#print axioms closedCounter?
#print axioms all?
#print axioms counter?
#print axioms closure_iff
#print axioms closureAt
#print axioms Extends.source
#print axioms Covered.afterLink
end Tests.C3Progress
