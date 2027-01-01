import Yuta.Surface_Versions
import Yuta.Surface_Reread
import Yuta.Kernel_ProgramDependencies
import Yuta.Kernel_MachineAgreement
import Yuta.Kernel_SlotAllocation
import Yuta.Kernel_ProjectExecution
import Yuta.Kernel_ParameterizedRenaming

/-! The caches of `ProgramIncrement` and `IncrementalProject` over programs in yuta.
Which text changes make a cache miss, and that a hit never skips a check. -/
namespace Tests.OneIncrement
open Yuta.Term hiding Source
open Yuta.Term.Expr Yuta.ProjectChecking Yuta.ProgramEvaluation.Increment

private def lower {α : Type} : Surface.Err α → E α
  | .ok a => .ok a
  | .error e => .error e

/-- The command's own acceptance. Every function of the Impl that takes one
argument is offered to others, except those the Spec does not name. -/
def verify (s : Source) : E Project := lower do
  let spec ← Surface.parse "Spec" s.spec
  let impl ← Surface.parse "Impl" s.impl
  let proof ← match s.proof with | some p => Surface.parse "Proof" p | none => pure []
  let b ← Surface.accept (spec ++ impl ++ proof)
  let some i := impl.head? | throw "no Impl"
  let some c := spec.head? | throw "no Spec"
  let names := c.items.filterMap fun | .fn d => if d.law then none else some s!"{i.name}.{d.name}" | _ => none
  Project.of c.name i.name b.core.env names

abbrev Stored := Yuta.ProgramEvaluation.Increment.Stored verify

private def source : Source := ⟨"Spec S {
  data Bit { O; I; }
  fn id(once x: Bit): Bit;
  fn keep(once x: Bit): Bit;
  law z: id(O) == O;
  law s: id(I) == I;
  law a: keep(O) == O;
}", "Impl P : S {
  fn id(x) { inner(x) }
  fn inner(once x: Bit): Bit { x }
  fn keep(x) { x }
}", some "Proof Q : S(P) { law z { refl } law s { refl } law a { refl } }"⟩

private def turned := ": Bit { match x { O => I; I => O; } }"

private def bit (i : Nat) := Yuta.Observation.View.node "S.Bit" i []

def caches : E Unit := do
  let r : Receiver Allocation.Problem := ⟨"S","P",Allocation.check Allocation.distinct⟩
  let go := fun (old : Cache verify Yuta.ProgramEvaluation.compile) s r (fuel : Nat) =>
    incremental Yuta.ProgramEvaluation.compile old s r fuel
  let cold ← (go {} source r 64).mapError reprStr
  let warm ← (go cold.cache source r 64).mapError reprStr
  unless (reuse source cold.cache.source).isSome && cold.report.hits == 0 &&
      warm.report.hits == 2 do throw "cache"
  let .error (.link .collision) := go warm.cache source
    {r with link := Allocation.check Allocation.shared} 64 | throw "alias"
  let .error .provider := go warm.cache source {r with provider := "Other"} 64 | throw "provider"
  let changed := {source with impl := source.impl.replace "inner(once x: Bit): Bit { x }" ("inner(once x: Bit)" ++ turned)}
  let law := {source with spec := source.spec.replace "id(O) == O" "id(O) == I"}
  let stale := {source with proof := source.proof.map (·.replace "S(P)" "S(Old)")}
  let open_ := {source with proof := none}
  for bad in [changed,law,stale,open_] do
    if (reuse bad warm.cache.source).isSome then throw "stale verification"
    let .error (.source _) := go warm.cache bad r 64 | throw "stale"
  let next := {changed with spec := law.spec.replace "id(I) == I" "id(I) == O"}
  let result ← (go warm.cache next r 64).mapError reprStr
  unless result.report.hits == 1 do throw s!"wrong helper invalidation {result.report.hits}"
  let some code := result.report.entries.find? (·.key.name == "P.id") | throw "missing code"
  unless (← Yuta.ProgramEvaluation.run code.code 64 (bit 0)) == bit 1 do throw "bad output"
  -- Add a public operation over an unrelated family. The conservative
  -- whole-table cache misses, but both previous programs are still valid.
  let extra : Source := ⟨next.spec.replace "fn id" "data One { U; } fn unit(once x: One): One; fn id",
    next.impl.replace "fn id" "fn unit(x) { x } fn id",next.proof⟩
  let broad ← (go result.cache extra r 64).mapError reprStr
  let narrow := adapt result.cache extra 64
  let fine ← (go narrow extra r 64).mapError reprStr
  unless broad.report.hits == 0 && fine.report.hits == 2 do
    throw s!"unexpected family invalidation {broad.report.hits}/{fine.report.hits}"
  let .error (.link .collision) := go narrow extra
    {r with link := Allocation.check Allocation.shared} 64 | throw "partial hit bypassed link"
  let some old := result.report.entries.find? (·.key.name == "P.id") | throw "missing dependency"
  if (retarget old {old.key with families := []}).isSome then throw "removed family"
  let last ← (go result.cache next r 0).mapError reprStr
  let [(_, .error "compilation budget"),(_, .error "compilation budget")] := last.report.results
    | throw "wrong diagnostic"
  unless last.report.entries.isEmpty do throw "retained failures"

#eval caches
#guard caches.isOk

/-! Finding `sort` in a list of modules. -/

private def moduleFor (provider : String) (flip : Bool) : E Stored := do
  let spec := "Spec Sort { data Bit { O; I; } fn sort(once x: Bit): Bit; law first: sort(O) == O; }"
  let spec := if flip then spec.replace "== O" "== I" else spec
  let impl := s!"Impl {provider} : Sort \{ fn sort(x) \{ " ++
    (if flip then "match x { O => I; I => O; }" else "x") ++ " } }"
  let src : Source := ⟨spec,impl,some s!"Proof Q : Sort({provider}) \{ law first \{ refl } }"⟩
  return ⟨src,← resolve src none⟩

/-- An index names what an export is called outside its module. -/
private def look (db : Index verify) (fuel : Nat) := db.read fuel

-- Deliberately unsound comparison, confined to this counterexample.
private def ignoresMissing {name : String} (s : Q.Saved (query name)) (db : Index verify) :=
  s.result.2.all fun (k,v) => v.isNone || decide (look db 64 k = v)

def shadowing : E Unit := do
  -- Both modules are called Mine, so both offer Mine.sort.
  let std ← moduleFor "Mine" false
  let loc ← moduleFor "Mine" true
  let q := query "Mine.sort"
  let base : Index verify := ⟨1,["local","standard"],[("standard",std)]⟩
  let added := {base with modules := ("local",loc)::base.modules}
  let first := Q.start q (look base 64)
  let .ok ("standard",a) := first.result.1 | throw "standard.sort not resolved"
  unless ignoresMissing first added && !Q.hit first (look added 64) do
    throw "negative dependency missing"
  let second := Q.refresh first (look added 64)
  let .ok ("local",b) := second.result.1 | throw "local.sort not resolved"
  let z := Yuta.Observation.View.node "Sort.Bit" 0 []
  unless (← Yuta.ProgramEvaluation.run a 64 z) == z && (← Yuta.ProgramEvaluation.run b 64 z) == .node "Sort.Bit" 1 [] do
    throw "counterexample ineffective"
  let priority := {added with order := ["standard","local"]}
  if Q.hit second (look priority 64) then throw "stale priority"
  let .ok ("standard",_) := (Q.refresh second (look priority 64)).result.1 | throw "order"
  if Q.hit first (look {base with revision := 2} 64) then throw "stale rules"
  if Q.hit first (look base 0) then throw "stale fuel"
  let unrelated := {base with modules := ("other",loc)::base.modules}
  unless Q.hit first (look unrelated 64) do throw "unobserved edit caused miss"
  let failed := Q.refresh second (look {base with modules := []} 64)
  let .error "unknown function Mine.sort" := failed.result.1 | throw "missing lookup"
  if Q.hit failed (look base 64) then throw "reused failure after insertion"
  let .ok ("standard",_) := (Q.refresh failed (look base 64)).result.1 | throw "recovery"

#eval shadowing
#guard shadowing.isOk

/-! Running a compiled function, and the cache that does not depend on `Yuta.ProgramEvaluation`. -/

def programs : E Unit := do
  let p ← verify source
  let a ← Yuta.ProgramEvaluation.prepare p "P.id"
  for i in [0,1] do
    let x := intro "S.Bit" i []
    unless (← a.invoke x) == bit i do throw "wrong answer"
    let r ← p.apply "P.id" x
    unless (← Yuta.Observation.observe p.env r.part.expected r.part.term) == bit i do throw "wrong reduction"
  if (Yuta.ProgramEvaluation.prepare p "P.inner").isOk then throw "private function offered"
  let .error "compilation budget" := Yuta.ProgramEvaluation.prepare p "P.id" 0 | throw "masked compilation error"
  let .error "execution budget exhausted" := a.invoke (intro "S.Bit" 0 []) 0 | throw "masked machine error"
  let .error "expected a closed constructor tree" := a.invoke (.global "P.id") | throw "open argument"
  let .error _ := a.invoke (intro "S.Bit" 2 []) | throw "ill-typed argument"
  let x ← p.apply "P.id" (intro "S.Bit" 0 [])
  let jobs : List Incremental.Job := [⟨"id",x.part.expected,x.part.term,64,p.impl,0,[x.part.term],[]⟩]
  let fresh := fun _ : Unit => Allocation.check Allocation.distinct
  let .ok cold := Incremental.afterLink fresh ([] : List (Incremental.Row p.env)) p.env jobs | throw "receiver"
  let .ok warm := Incremental.afterLink fresh cold p.env jobs | throw "warm receiver"
  unless warm.map (·.reused) == [true] do throw "expected cache hit"
  let .error .collision := Incremental.afterLink (fun _ => Allocation.check Allocation.shared) warm p.env jobs
    | throw "reused against a conflicting allocation"

#eval programs
#guard programs.isOk

/-! A law proved by running, carried to a later version of the program. -/

private def refuse {α : Type} (x : Except Execution.Failure α) (why : Execution.Failure) : E Unit := do
  let .error e := x | throw "unexpected success"
  unless e == why do throw s!"wrong failure: {repr e}"

def laws : E Unit := do
  let p ← verify source
  let input := intro "S.Bit" 0 []
  let other := intro "S.Bit" 1 []
  let c ← p.apply "P.id" input
  let r ← (Execution.run c.checked c.budget 64 64).mapError reprStr
  unless r.dynamic do throw "not compiled"
  let law ← (r.prove input).mapError reprStr
  refuse (r.prove other) .law
  refuse (Execution.run c.checked c.budget 0 64) (.budget "compilation budget")
  refuse (Execution.run c.checked c.budget 64 0) (.budget conversionExhausted)
  discard ((law.reuse p.env).mapError reprStr)
  let q ← verify {source with
    spec := (source.spec.replace "id(O) == O" "id(O) == I").replace "id(I) == I" "id(I) == O"
    impl := source.impl.replace "inner(once x: Bit): Bit { x }" ("inner(once x: Bit)" ++ turned)}
  unless (compareTables p.env q.env).isSome == false do throw "the laws are in the environment"
  refuse (law.reuse q.env) .stale
  let .dynamic code := r.backend | throw "unreachable"
  if (code.hit q.env).isSome then throw "stale code"
  let y ← q.apply "P.id" input
  let z ← (Execution.run y.checked y.budget 64 64).mapError reprStr
  if z.dynamic then throw "an unsupported elimination was compiled"
  unless (← z.execute) == bit 1 && (← r.execute) == bit 0 do throw "wrong result"
  refuse (z.prove input) .law
  discard ((z.prove other).mapError reprStr)

#eval laws
#guard laws.isOk
end Tests.OneIncrement
