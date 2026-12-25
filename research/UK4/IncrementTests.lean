import research.UK4.Dependencies
import research.UK4.Increment
import research.UK4.Machine
import Tests.Link

namespace UK4.Increment.Tests
open YutaLink.Tests

private def source : Source := ⟨"Spec S {
  inductive Bit { O; I; }
  fn reuse id(linear x: Bit): Bit;
  fn reuse keep(linear x: Bit): Bit;
  law z : id(O) = O;
  law s : id(I) = I;
  law a : keep(O) = O;
  law b : keep(I) = I;
}", "Impl P : Spec.S {
  fn id(x) { inner(x) }
  fn reuse inner(linear x: Bit): Bit { x }
  fn keep(x) { x }
}", some "Proof Q : Spec.S for Impl.P {
  fn z { fields O; }
  fn s { fields I; }
  fn a { fields O; }
  fn b { fields I; }
}"⟩

def check : UK2.E Unit := do
  let sig := YutaCore.Term.sigma (n := 2) lin lin (.univ 1) (.univ 1)
  let c ← (YutaLink.prepare 0 slots (.pack sig (.var 1) (.var 0)) sig).mapError reprStr
  let r : Receiver := ⟨"S","P",2,0,c,store,choose 1 2,fun i => some ⟨0,i⟩⟩
  let cold ← (incremental UK4.compile {} source r 64).mapError reprStr
  let warm ← (incremental UK4.compile cold.cache source r 64).mapError reprStr
  unless (reuse source cold.cache.source).isSome && cold.report.hits == 0 &&
      warm.report.hits == 2 do throw "cache"
  let .error (.link .collision) := incremental UK4.compile warm.cache source
    {r with allocation := fun _ => some ⟨0,0⟩} 64 | throw "alias"
  let .error .provider := incremental UK4.compile warm.cache source
    {r with provider := "Other"} 64 | throw "provider"
  let changed := {source with impl := source.impl.replace ": Bit { x }" ": Bit { case x { O => I; I => O; } }"}
  let law := {source with spec := source.spec.replace "id(O) = O" "id(O) = I"}
  let stale := {source with proof := source.proof.map (·.replace "Impl.P" "Impl.Old")}
  for bad in [changed,law,stale] do
    if (reuse bad warm.cache.source).isSome then throw "stale verification"
    let .error (.source _) := incremental UK4.compile warm.cache bad r 64 | throw "stale"
  let next := {changed with spec := law.spec.replace "id(I) = I" "id(I) = O"}
  let result ← (incremental UK4.compile warm.cache next r 64).mapError reprStr
  unless result.report.hits == 1 do throw "wrong helper invalidation"
  let some code := result.report.entries.find? (·.key.name == "id") | throw "missing code"
  unless (← UK4.run code.code 64 (.node "S.Bit" 0 [])) == .node "S.Bit" 1 [] do throw "bad output"
  -- Add a public operation over an unrelated family. The conservative
  -- whole-table cache misses, but both previous programs are still valid.
  let extra : Source := ⟨(next.spec.replace "fn reuse id" "inductive Unit { U; }
    fn reuse unit(linear x: Unit): Unit; fn reuse id").replace "law z" "law single : unit(U) = U; law z",
    next.impl.replace "fn id" "fn unit(x) { x } fn id",none⟩
  let broad ← (incremental UK4.compile result.cache extra r 64).mapError reprStr
  let narrow := adapt result.cache extra 64
  let fine ← (incremental UK4.compile narrow extra r 64).mapError reprStr
  unless broad.report.hits == 0 && fine.report.hits == 2 do
    throw s!"unexpected family invalidation {broad.report.hits}/{fine.report.hits}"
  let .error (.link .collision) := incremental UK4.compile narrow extra
    {r with allocation := fun _ => some ⟨0,0⟩} 64 | throw "partial hit bypassed link"
  let some old := result.report.entries.find? (·.key.name == "id") | throw "missing dependency"
  if (retarget old {old.key with families := []}).isSome then throw "removed family"
  let last ← (incremental UK4.compile result.cache next r 0).mapError reprStr
  let [(_, .error "compilation budget"),(_, .error "compilation budget")] := last.report.results
    | throw "wrong diagnostic"
  unless last.report.entries.isEmpty do throw "retained failures"

#eval check
#guard check.isOk
end UK4.Increment.Tests
