import research.UK0.Schema
import research.B61.Tests

namespace UK0
open YutaLang.Rows
open Std.Internal.Parsec Std.Internal.Parsec.String

-- Compare the candidate with the actual product branch scopes. This
-- checks field counts and plans, not the soundness of an arbitrary VM.
def slotType : Slot Ref → Option Ref
  | .source b a => if b.live then some a else none
  | .result a => some a

def revisit (c : Construction) (out : Ref) : BodyTerm → List Ref → List Ref → Except String Nat
  | .result whole r,todo,bound => do
    unless todo.isEmpty do throw "unconsumed patterns"
    let locals := if whole then [Ref.mk out.environment c.stage.dom] else bound
    unless r.n == c.slots.length + locals.length do throw "scope"
    let names := List.replicate locals.length "_" ++ c.slots
    unless r.expected == (← YutaLang.lower [] names r.n out.key.expr) do throw "result type"
    for i in List.finRange r.n do
      if i.val < locals.length then
        let some x := locals[i.val]? | throw "field index"
        let expected ← YutaLang.lower [] names r.n x.key.expr
        unless YutaCore.lookup r.g i == expected do throw "field type"
        unless YutaCore.modes r.g i == .pass .linear do throw "field mode"
        unless r.plan.val.reads i do throw "unread runtime field"
    return 1
  | .bindField t,todo,bound => do
    let x::xs := todo | throw "empty scope"
    revisit c out t xs (x::bound)
  | .elim k routes arms,todo,bound => do
    let x::xs := todo | throw "missing subject"
    let subject : Ref := ⟨out.environment,k⟩
    unless x = subject do throw "nominal subject mismatch"
    let mut total := 0
    for j in List.finRange k.root.decl.shape.rows.length do
      let fs ← subject.row j
      let some slots := derive subject out fs (routes j) | throw "invalid route"
      total := total + (← revisit c out (arms j) (slots.filterMap slotType ++ xs) bound)
    return total

def observe (f : File) : Except String Nat := do
  let (_,cs) ← inspectProject 256 f
  let mut total := 0
  for c in cs do
    total := total + (← revisit c ⟨7,c.stage.cod⟩ c.body [⟨7,c.stage.dom⟩] [])
  return total

def samples : Except String (List Nat) := do
  let spec ← YutaLang.Laws.readSpec B61.spec
  let ring ← (YutaLang.Laws.implP spec <* eof).run B61.impl
  let ns ← [B61.natural,B61.lists,B61.trees].mapM fun src => do observe (← parseRows src)
  return ns ++ [← observe ring]

def counterexamples : Except String Unit := do
  let (_,cs) ← inspectProject 256 (← parseRows B61.lists)
  let (_,ds) ← inspectProject 256 (← parseRows (B61.lists.replace "Bit" "Flag"))
  let a : Ref := ⟨1,(← B61.find cs "mark").stage.dom⟩
  let b : Ref := ⟨1,(← B61.find ds "mark").stage.dom⟩
  if a = b then throw "nominal alias"
  let fields := fun (x : Ref) => do
    let j::[] := (List.finRange x.key.root.decl.shape.rows.length).drop 1 | throw "list"
    x.row j
  if (← fields a) = (← fields b) then throw "parameter lost"
  let spec ← YutaLang.Laws.readSpec B61.spec
  let (_,rs) ← inspectProject 256 (← (YutaLang.Laws.implP spec <* eof).run B61.impl)
  let req : Ref := ⟨2,(← B61.find rs "step").stage.dom⟩
  let j::_ := List.finRange req.key.root.decl.shape.rows.length | throw "tag"
  let [.stored _ r,.stored _ p] ← req.row j | throw "request layout"
  if r = p || r.key.root.name != "Ring" || p.key.root.name != "Page" then throw "payload"
  let none := derive req req (← req.row j) [true,false] | throw "recursion on payload"
  let none := derive req req (← req.row j) [false] | throw "missing bit"
  let none := derive req req (← req.row j) [false,false,true] | throw "extra bit"
  return ()

-- Two programs with the same ordinary branch variable type, usage,
-- and erasure, but different meanings on S(S(Z)).
def ambiguous : Except String Unit := do
  let src := "Spec N { inductive Nat { Z; S(Nat); } fn reuse f(linear n: Nat): Nat; }
    Impl I : Spec.N { fn f(n) { case n { Z => Z; S(x) => x; } } }"
  for (code,want) in [(src,"S(Z)"),(src.replace "case n" "fold n","Z")] do
    let (p,cs) ← inspectProject 256 (← parseRows code)
    unless (← invoke 256 10 p "f" "S(S(Z))") == want do throw "wrong recursion"
    let c ← B61.find cs "f"
    let .elim k routes arms := c.body | throw "elimination"
    let [_,j] := List.finRange k.root.decl.shape.rows.length | throw "tag"
    let .bindField (.result false r) := arms j | throw "branch"
    let .field 0 ← B61.decode c r 1 | throw "not identity"
    let some slots := derive 0 0 [.child] (routes j) | throw "plan"
    unless presence slots == [true] do
      throw "unexpected projection"

open InductiveReview _root_.Tests.Direct
def zeroTree : Tree natD Unit :=
  .roll z (fun _ => ()) (fun i => Fin.elim0 i.val)
def nextTree (t : Tree natD Unit) : Tree natD Unit := .roll s (fun _ => ()) (fun _ => t)
def sampleTree := nextTree (nextTree zeroTree)
#guard visits (all false) sampleTree == 1
#guard visits (all true) sampleTree == 3
#eval samples
#guard (samples.toOption == some [7,6,6,12])
#guard counterexamples.isOk
#guard ambiguous.isOk
end UK0
