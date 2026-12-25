import Tests.Link
import research.UK35.Reuse
import research.UK2.Tests

namespace UK35.Tests
open UK2 UK3 Expr
open UK2.Tests (reject)

private def one : Part := ⟨.univ 1,.var 0⟩
private def other : Part := ⟨.univ 1,.var 1⟩
private def token : Binder := ⟨lin,.univ 1⟩

-- Local success is neither sufficient nor necessary for a successful joint check.
def composition : E Unit := do
  let g := [token]
  Request.check ⟨g,one.expected⟩ {} one.term
  let x ← inspect {} g one
  reject (x.single.append x.single).settle "binder usage"
  reject (checkBatch {} g [one,one]) "binder usage"
  let h := [token,token]
  reject (Request.check ⟨h,one.expected⟩ {} one.term) "binder usage"
  reject (Request.check ⟨h,other.expected⟩ {} other.term) "binder usage"
  let a ← inspect {} h one
  let b ← inspect {} h other
  discard (a.single.append b.single).settle
  discard (checkBatch {} h [one,other])
  reject (empty {} h).settle "empty batch"

private def bit := fam "Bit" []
private def value (i : Nat) := intro "Bit" i []
private def target := Expr.global "alias"
private def q := Request.mk [] bit
private def entry (k : String) (body : Expr) : Entry :=
  ⟨k,⟨.pass .reuse,bit⟩,.definition body⟩

private def moduleOf (base unused : Nat) : E Env := do
  let d ← declareData {} "Bit" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let d ← d.extend (entry "base" (value base))
  let d ← d.extend (entry "alias" (.global "base"))
  d.extend (entry "unused" (value unused))

private def build (d : Env) : E (Artifact d bit target 16) := do
  match h : q.check d target with
  | .error err => throw err
  | .ok _ => emit (d := d) (a := bit) ⟨target,h⟩ 16

def changes : E Unit := do
  let a ← moduleOf 0 0
  let b ← moduleOf 1 0
  let c ← moduleOf 0 1
  let x ← build a
  let receipt : Receipt := ⟨a,q,⟨target,x.source⟩⟩
  reject (receipt.replay c q) "stale dependency or goal"
  unless (compareTables a b).isSome do throw "same signature not recognized"
  q.check b target
  let old ← UK25.observe a bit target 16
  let changed ← UK25.observe b bit target 16
  unless old == .node "Bit" 0 [] && changed == .node "Bit" 1 [] do throw "missing counterexample"
  unless (← Dynamic.execute x.block 16) == old do throw "bad initial artifact"
  if current a b target || (x.hit b).isSome then throw "reused indirect change"
  unless (← Dynamic.execute (← incremental x b) 16) == changed do throw "stale VM code"
  let some hit := x.hit c | throw "missed independent edit"
  unless (← Dynamic.execute hit.block 16) == old do throw "changed independent result"
  let forged := {a with globals := entry "unused" (.var 0) :: a.globals.drop 1}
  unless current a forged target && (compareTables a forged).isSome do throw "weak audit fixture"
  if (x.hit forged).isSome || (incremental x forged).isOk then throw "bypassed fresh audit"
  let flipped := {a with globals := a.globals.reverse}
  if (compareTables a flipped).isSome then throw "lost slot order"
  let mode := {a with globals :=
    [⟨"unused",⟨lin,bit⟩,.definition (value 0)⟩] ++ a.globals.drop 1}
  mode.audit true
  if (compareTables a mode).isSome then throw "lost resource mode"
  reject (incremental x mode) "binder usage"

-- A well-typed value need not be observable as first-order data.
def boundary : E Unit := do
  let a := Expr.pi .once lin (.univ 1) (.univ 1)
  let f := Expr.lam .once lin (.univ 1) (.var 0)
  Request.check ⟨[],a⟩ {} f
  reject (Dynamic.compile {} a f 16) "outside dynamic fragment"
  reject (UK25.observe {} a f 16) "expected first-order data"
  let d ← moduleOf 0 0
  q.check d target
  reject (Dynamic.compile d bit target 0) "compilation budget"
  discard (Dynamic.compile d bit target 16)

#eval composition
#eval changes
#eval boundary
#guard composition.isOk
#guard changes.isOk
#guard boundary.isOk
end UK35.Tests

namespace UK35.Tests
open YutaLink.Tests

-- Fix the entire symbolic program, provider choice, revisions and bodies.
-- Any predicate of this static input is constant as the allocation varies.
theorem externalAllocationMatters :
    ¬ ∃ verdict : Option YutaLink.Problem, ∀ alloc, status (aliases alloc) = verdict := by
  rintro ⟨v,h⟩
  have distinct : status (aliases (fun i => some ⟨0,i⟩)) = none := by rfl
  have same : status (aliases (fun _ => some ⟨0,0⟩)) = some .collision := by rfl
  rw [h] at distinct same
  cases distinct
  contradiction

#print axioms externalAllocationMatters
end UK35.Tests
