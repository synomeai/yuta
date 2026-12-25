import research.UK35.Bridge
import research.UK2.Tests

namespace UK35.Bridge.Tests
open UK2 Expr
open UK2.Tests (reject)
open YutaLang.Rows (parseRows)

private def source := "Spec Transport {
  inductive Bit { Off; On; }
  inductive Mark { A; B; }
  inductive Box(T) { Pack(T); }
  fn reuse copy(linear x: Box(Bit)): Box(Bit);
  fn reuse other(linear x: Box(Mark)): Box(Mark);
}
Impl Send : Spec.Transport {
  fn reuse inner(linear x: Box(Bit)): Box(Bit) { x }
  fn copy(x) { inner(inner(x)) }
  fn other(x) { x }
}"

def keys : E Unit := do
  let p ← compile (← parseRows source)
  let x := intro "Transport.Box(Bit)" 0 [intro "Transport.Bit" 1 []]
  let y := intro "Transport.Box(Mark)" 0 [intro "Transport.Mark" 1 []]
  let a ← p.apply "copy" x
  let b ← p.apply "other" y
  let check ← evaluate p.env ⟨[],a.part.expected⟩ a.part.term 64
  same check.term x
  same b.part.expected (fam "Transport.Box(Mark)" [])
  reject (p.apply "other" x) "type mismatch"
  reject (p.apply "inner" x) "unknown export"
  reject (p.apply "copy" (.app (.global "inner") x)) "expected a closed constructor tree"
  reject (p.apply "copy" (.intro "Transport.Box(Bit)" 0 [.global "inner"])) "expected a closed constructor tree"
  let some op := p.exports.find? (·.name == "copy") | throw "missing export"
  let k := op.input
  let foreign := {k with owner := "Another"}
  reject (verifyLayout p.env p.keys foreign) "wrong source key"
  let changed := {k with root := {k.root with ctors := ["Different"]}}
  reject (verifyLayout p.env p.keys changed) "wrong source key"
  if (parseRows (source.replace "linear x" "reuse x")).isOk then throw "accepted unsupported mode"

private def mutation (d : Env) (key : String) (f : Family) : Env :=
  {d with families := d.families.map fun item =>
    if item.1 == key then (key,item.2.1,f) else item}

def routes : E Unit := do
  let f ← parseRows (include_str "../../Examples/B26/Convert.yuta")
  let p ← compile f
  let some op := p.exports.head? | throw "missing convert"
  let k := op.input
  let decl ← family p.env k.label
  let [nilRow,consRow] := decl.rows | throw "missing constructors"
  let [first,last] := consRow.fields | throw "missing data"
  let test := fun fs =>
    verifyLayout (mutation p.env k.label {decl with rows := [nilRow,⟨fs,[]⟩]}) p.keys k
  reject (test [last,first]) "constructor layout mismatch"
  let .stored b := first | throw "expected payload"
  reject (test [.stored {b with mode := .pass .erased},last]) "constructor layout mismatch"
  reject (verifyLayout (mutation p.env k.label {decl with indices := [.univ 0]}) p.keys k)
    "unexpected indices"
  reject (branchScope k.label consRow [true,false] (.univ 0)) "recursion on stored field"
  let bit := intro "Sequence.Bit" 1 []
  let data := intro k.label 1 [bit,intro k.label 0 []]
  let x ← p.apply "convert" data
  let normal ← evaluate p.env ⟨[],x.part.expected⟩ x.part.term 96
  same normal.term (.intro op.output.label 1 [.intro op.output.label 0 [],bit])
  let result ← YutaLang.Rows.invoke 256 256 p.product "convert" "Cons(On,Nil)"
  unless result == "Push(Empty, On)" do throw s!"product returned {result}"

#eval keys
#eval routes
#guard keys.isOk
#guard routes.isOk
end UK35.Bridge.Tests

namespace UK35.Bridge.Tests
open UK2
open UK2.Tests (reject)

-- Identical type and representation: changing the law result must still
-- suppress both the executable project and any extra interpretation.
def pending : E Unit := do
  let spec := "Spec Light {
    inductive Color { Dark; Bright; }
    fn reuse keep(linear x: Color): Color;
    law low : keep(Dark) = Dark;
    law high : keep(Bright) = Bright;
  }"
  let impl := "Impl Lamp : Spec.Light { fn keep(x) { x } }"
  let _ ← verify spec impl none
  let bad := spec.replace "= Dark;" "= Bright;"
  let .openGoals _ _ [_] ← YutaLang.Laws.verifyAuto bad impl | throw "expected one outstanding law"
  reject (verify bad impl none) "unresolved laws"
  let proof := "Proof P : Spec.Light for Impl.Lamp {
    fn low { fields Dark; }
    fn high { fields Bright; }
  }"
  let _ ← verify spec impl (some proof)
  reject (verify bad impl (some proof)) "low: symbolic result violates law"

#eval pending
#guard pending.isOk
end UK35.Bridge.Tests
