import YutaRun.Case

namespace Tests.Case
open YutaCore YutaUsage YutaCore.Family YutaCore.Case YutaCheck.Case ModuleBoundary
open YutaRun YutaRun.Case

def lin := Mode.pass .linear
def reply : Decl := ⟨1,0,Fin.elim0,[
  ⟨2,.snoc .base lin (.var 0),Fin.elim0⟩,
  ⟨3,.snoc (.snoc .base lin (.var 0)) lin (.var 1),Fin.elim0⟩]⟩

def pairA (i : Fin n) : Term n := .sigma lin lin (.var i) (.var i.succ)
def tripleA (i : Fin n) : Term n := .sigma lin lin (.var i) (pairA i.succ)
def result := [Clause.mk 0 3 (pairA 2),Clause.mk 1 4 (tripleA 3)]
def ok := Clause.mk 0 3 (.pack (pairA 2) (.var 0) (.var 1))
def refuse := Clause.mk 1 4 (.pack (tripleA 3) (.var 1) (.pack (pairA 3) (.var 0) (.var 2)))
def wrong := Clause.mk 1 4 (.pack (tripleA 3) (.var 1) (.pack (pairA 3) (.var 0) (.var 1)))

def header : E (Σ t : Table, Header t) := do
  let t ← (YutaCheck.Family.buildTable 32 [reply,reply]).mapError reprStr
  let a ← (YutaCheck.Family.resolve t 0 0).mapError reprStr
  if e : (decl a.family).parameters = 1 then
    let g : Fields (decl a.family).parameters 2 := e.symm ▸
      (Fields.snoc (.base (p := 1)) lin (.var 0))
    return ⟨t,⟨a.family,2,g⟩⟩
  throw "parameters"

def detect (mode : Mode) (ms bs : List Clause) : E (Option YutaCheck.Case.Error) := do
  let ⟨_,h⟩ ← header
  let M ← (motive h ms).mapError reprStr
  match check 32 mode M bs with
  | .error x => return some x
  | .ok _ => return none

def runReply : E Bool := do
  let ⟨_,h⟩ ← header
  let M ← (motive h result).mapError reprStr
  let e ← (check 32 lin M [ok,refuse]).mapError reprStr
  let prog ← compile e
  let k := Clause.mk 0 4 (.split (.var 0) (pairA 4)
    (.pack (pairA 5) (.var 0) (.var 1)))
  let next ← (continueWith 32 e M [k,⟨1,5,.var 0⟩]).mapError reprStr
  let post ← compile next
  let badK := Clause.mk 0 4 (.split (.var 0) (tripleA 4)
    (.pack (tripleA 5) (.var 4) (.pack (pairA 5) (.var 0) (.var 1))))
  let N ← (motive h [⟨0,3,tripleA 2⟩,⟨1,4,tripleA 3⟩]).mapError reprStr
  let .error (.branch 0 (.rejected .budget)) := continueWith 32 e N [badK,⟨1,5,.var 0⟩]
    | throw "recapture"
  -- Both arms are compiled before the input tag is supplied.
  let g := Ctx.bind (.bind (params 1) lin (.var 0)) lin (.var 1)
  let u ← YutaCheck.context 32 g |>.mapError reprStr
  let I : Interface := ⟨3,g,u.down.1,u.down.2⟩
  let yes ← (ModuleBoundary.Case.bind 32 I e 0 0 [.var 2,.var 1] [.var 0]).mapError reprStr
  let r := Ctx.bind g lin (.var 2)
  let v ← (YutaCheck.context 32 r).mapError reprStr
  let J : Interface := ⟨4,r,v.down.1,v.down.2⟩
  let no ← (ModuleBoundary.Case.bind 32 J e 0 1 [.var 3,.var 2] [.var 1,.var 0]).mapError reprStr
  let .error .origin := ModuleBoundary.Case.bind 32 I e 1 0 [.var 2,.var 1] [.var 0]
    | throw "wrong family"
  let .error .slot := ModuleBoundary.Case.bind 32 I e 0 2 [.var 2,.var 1] [.var 0]
    | throw "invalid slot"
  let .error .arity := ModuleBoundary.Case.bind 32 I e 0 0 [.var 2,.var 1] []
    | throw "missing field"
  let .error (.frame (.checker (.rejected .budget))) :=
    ModuleBoundary.Case.bind 32 I e 0 0 [.var 2,.var 1] [.var 1] | throw "alias"
  let env := [Value.atom .left 9,.atom .request 77,.absent]
  let packet ← prepare 32 env yes
  let .pair (.atom .request 77) (.atom .left 9) ← dispatch 32 post packet | throw "continuation"
  let .pair (.atom .left 9) (.atom .request 77) ← run 32 prog env yes | throw "success"
  let .pair (.atom .left 9) (.pair (.atom .right 6) (.atom .request 77)) ←
    run 32 prog (.atom .right 6 :: env) no | throw "refusal"
  let some folded := emit no.plan | throw "iota"
  let .pair (.atom .left 9) (.pair (.atom .right 6) (.atom .request 77)) ←
    eval 32 (.atom .right 6 :: env) folded | throw "reduced"
  return yes.output == pairA 2 && no.output == tripleA 3

#guard runReply.toOption == some true
#guard (detect lin result [ok,refuse]).toOption == some none
#guard (detect lin result [ok]).toOption == some (some .coverage)
#guard (detect lin result [ok,ok]).toOption == some (some .coverage)
#guard (detect lin result [ok,refuse,refuse]).toOption == some (some .coverage)
#guard (detect lin result [ok,⟨1,3,.var 0⟩]).toOption == some (some (.scope 1))
#guard (detect (.pass .erased) result [ok,refuse]).toOption == some (some .mode)
#guard (detect .index result [ok,refuse]).toOption == some (some .mode)
#guard (detect lin result [ok,wrong]).toOption == some (some (.branch 1 (.rejected .budget)))
#guard (detect lin [⟨0,3,.var 2⟩,⟨1,4,tripleA 3⟩] [⟨0,3,.var 0⟩,refuse]).toOption ==
  some (some (.branch 0 (.rejected .budget)))
#guard (detect lin result [ok,⟨1,4,.var 0⟩]).toOption ==
  some (some (.branch 1 (.rejected .mismatch)))

-- An actual index-dependent result P(x). P is abstract: conversion
-- cannot unfold it. Each row mentions its own constructor field.
def indexed : Decl := ⟨1,1,fun _ => .var 0,[
  ⟨2,.snoc .base lin (.var 0),fun _ => .var 0⟩,
  ⟨2,.snoc .base lin (.var 0),fun _ => .var 0⟩]⟩

def dependent : E Bool := do
  let t ← (YutaCheck.Family.buildTable 32 [indexed]).mapError reprStr
  let a ← (YutaCheck.Family.resolve t 0 0).mapError reprStr
  if eq : (decl a.family).parameters = 1 then
    let familyTy : Term 1 := .pi .many .index (.var 0) (.univ 0)
    let fnTy : Term 2 := .pi .once lin (.var 1) (.app (.var 1) (.var 0))
    let cap : Fields 1 3 := .snoc (.snoc .base .index familyTy) lin fnTy
    let h : Header t := ⟨a.family,3,eq.symm ▸ cap⟩
    -- motive alias 0 = declared result index; P is slot 3 under it.
    let row : Term 5 := .app (.var 3) (.var 0)
    let body : Term 4 := .app (.var 1) (.var 0)
    let M ← (motive h [⟨0,5,row⟩,⟨1,5,row⟩]).mapError reprStr
    let e ← (check 32 lin M [⟨0,4,body⟩,⟨1,4,body⟩]).mapError reprStr
    let prog ← compile e
    let g := Ctx.bind cap.ctx lin (.var 2)
    let u ← (YutaCheck.context 32 g).mapError reprStr
    let I : Interface := ⟨4,g,u.down.1,u.down.2⟩
    let x ← (ModuleBoundary.Case.bind 32 I e 0 1 [.var 3,.var 2,.var 1] [.var 0]).mapError reprStr
    let env := [Value.atom .left 41,.closure true (.slot 0) [],.absent,.absent]
    let .atom .left 41 ← run 32 prog env x | throw "index"
    return x.output == .app (.var 2) (.var 0)
  throw "parameter count"

#guard dependent.toOption == some true

-- Logical consumption remains mandatory even when the field is erased.
def ticket : Decl := ⟨1,0,Fin.elim0,[
  ⟨3,.snoc (.snoc .base (.pass .erased) (.var 0)) lin (.var 1),Fin.elim0⟩]⟩

def erasedField : E Bool := do
  let t ← (YutaCheck.Family.buildTable 32 [ticket,ticket]).mapError reprStr
  let a ← (YutaCheck.Family.resolve t 0 0).mapError reprStr
  let h : Header t := ⟨a.family,(decl a.family).parameters,.base⟩
  let ty : Term 3 := .sigma (.pass .erased) lin (.var 2) (.var 3)
  let M ← (motive h [⟨0,3,ty⟩]).mapError reprStr
  let e ← (check 32 lin M [⟨0,3,.pack ty (.var 1) (.var 0)⟩]).mapError reprStr
  let prog ← compile e
  let bad ← (motive h [⟨0,3,.var 2⟩]).mapError reprStr
  let .error (.branch 0 (.rejected .budget)) := check 32 lin bad [⟨0,3,.var 0⟩]
    | throw "discarded erased ticket"
  let g := Ctx.bind (.bind (params 1) (.pass .erased) (.var 0)) lin (.var 1)
  let u ← (YutaCheck.context 32 g).mapError reprStr
  let I : Interface := ⟨3,g,u.down.1,u.down.2⟩
  let x ← (YutaCheck.Family.introduce 32 t g 0 0 [.var 2,.var 1,.var 0]).mapError reprStr
  let other ← (YutaCheck.Family.introduce 32 t g 1 0 [.var 2,.var 1,.var 0]).mapError reprStr
  let .error .origin := ModuleBoundary.Case.bindIntro 32 I e other [] | throw "aliased family"
  let call ← (ModuleBoundary.Case.bindIntro 32 I e x []).mapError reprStr
  let _ ← (YutaCheck.Family.compare 32 call.input x.type).mapError reprStr
  let pkt ← prepare 32 [.atom .right 101,.absent,.absent] call
  let [.atom .right 101,.absent,.absent] := pkt.frame | throw "erased slot"
  let .pair .absent (.atom .right 101) ← dispatch 32 prog pkt | throw "ticket"
  return call.output == ty

#guard erasedField.toOption == some true
end Tests.Case
