import YutaLink.Family

namespace Tests.Family
open YutaCore YutaUsage YutaCore.Family YutaCheck.Family

def lin := Mode.pass .linear
def erased := Mode.pass .erased
def ctor (f : Fields p n) : Constructor p 0 := ⟨n,f,Fin.elim0⟩
def boolD : Decl := ⟨0,0,Fin.elim0,[ctor .base,ctor .base]⟩
def optionD : Decl := ⟨1,0,Fin.elim0,[ctor .base,ctor (.snoc .base lin (.var 0))]⟩
def resultD : Decl := ⟨2,0,Fin.elim0,[
  ctor (.snoc .base lin (.var 1)),ctor (.snoc .base lin (.var 0))]⟩
def indexed : Decl := ⟨1,1,fun _ => .var 0,[
  ⟨2,.snoc .base lin (.var 0),fun _ => .var 0⟩]⟩
def doubleD : Decl := ⟨1,0,Fin.elim0,[
  ctor (.snoc (.snoc .base lin (.var 0)) lin (.var 1))]⟩
def ghostD : Decl := ⟨1,0,Fin.elim0,[ctor (.snoc .base erased (.var 0))]⟩
-- Second field mentions the first through a type-level application.
-- The result index selects the first, not the last, value.
def dependentD : Decl := ⟨1,1,fun _ => .var 0,[
  ⟨3,.snoc (.snoc .base lin (.var 0)) lin
    (.app (.lam .once .index (.var 1) (.var 2)) (.var 0)),fun _ => .var 1⟩]⟩
def table := buildTable 32 [boolD,optionD,resultD,boolD,indexed,doubleD,ghostD,dependentD]

def single := Ctx.bind (params 1) lin (.var 0)
def left := Ctx.bind (params 2) lin (.var 1)
def right := Ctx.bind (params 2) lin (.var 0)
def two := Ctx.bind single lin (.var 1)
def ghost := Ctx.bind (params 1) erased (.var 0)

def make (g : Ctx n) (i j : Nat) (args : List (Term n)) : Checked Unit := do
  let t ← table
  let _ ← introduce 32 t g i j args
  return ()

def err (r : Checked α) : Option YutaCheck.Family.Error :=
  match r with | .ok _ => none | .error e => some e

#guard (make .nil 0 0 []).toOption.isSome
#guard (make .nil 0 1 []).toOption.isSome
#guard (make (params 1) 1 0 [.var 0]).toOption.isSome
#guard (make single 1 1 [.var 1,.var 0]).toOption.isSome
#guard (make left 2 0 [.var 2,.var 1,.var 0]).toOption.isSome
#guard (make right 2 1 [.var 2,.var 1,.var 0]).toOption.isSome
#guard (make two 5 0 [.var 2,.var 1,.var 0]).toOption.isSome
#guard err (make left 2 1 [.var 2,.var 1,.var 0]) == some (.core (.rejected .mismatch))
#guard err (make single 5 0 [.var 1,.var 0,.var 0]) == some (.core (.rejected .budget))
#guard err (make single 1 0 [.var 1]) == some (.core (.rejected .budget))
#guard err (make ghost 1 1 [.var 1,.var 0]) == some (.core (.rejected .budget))
#guard err (make single 6 0 [.var 1,.var 0]) == some (.core (.rejected .budget))
#guard err (make .nil 8 0 []) == some .family
#guard err (make .nil 0 2 []) == some .constructor
#guard err (make .nil 0 1 [.univ 0]) == some .arity
#guard err (make single 1 1 [.var 1]) == some .arity
#guard err (make .nil 1 0 [.univ 0]) == some (.core (.rejected .mismatch))

def layout : Checked Bool := do
  let t ← table
  let v ← introduce 32 t single 1 1 [.var 1,.var 0]
  let e ← introduce 32 t ghost 6 0 [.var 1,.var 0]
  let i ← introduce 32 t single 4 0 [.var 1,.var 0]
  let slots := fun (x : Intro t single) => (List.finRange x.tag.ctor.arity).map (live x.tag x.plans)
  return slots v == [some (.var 0),none] &&
    ((List.finRange e.tag.ctor.arity).map (live e.tag e.plans)) == [none,none] &&
    (List.finRange (decl i.type.family).indices).map i.type.index == [.var 0] &&
    (List.finRange (decl i.type.family).parameters).map i.type.parameter == [.var 1]

#guard layout.toOption == some true

def same (g : Ctx n) (x y : Nat × Nat × List (Term n)) (fuel := 32) : Checked Unit := do
  let t ← table
  let a ← introduce 32 t g x.1 x.2.1 x.2.2
  let b ← introduce 32 t g y.1 y.2.1 y.2.2
  let _ ← YutaCheck.Family.compare fuel a.type b.type
  return ()

#guard (same .nil (0,0,[]) (0,1,[])).toOption.isSome
#guard err (same .nil (0,0,[]) (3,0,[])) == some .origin
#guard err (same (params 2) (1,0,[.var 0]) (1,0,[.var 1])) == some (.core (.rejected .mismatch))
def betaA : Term 1 := .app (.lam .once .index (.univ 0) (.var 0)) (.var 0)
#guard (same (params 1) (1,0,[betaA]) (1,0,[.var 0])).toOption.isSome
#guard err (same (params 1) (1,0,[betaA]) (1,0,[.var 0]) 0) == some (.core .unknown)

def emptyD : Decl := ⟨0,0,Fin.elim0,[]⟩
def badLarge : Decl := ⟨0,0,Fin.elim0,[ctor (.snoc .base lin (.univ 0))]⟩
def badShare : Decl := ⟨1,0,Fin.elim0,[ctor (.snoc .base (.pass .reuse) (.var 0))]⟩
def badIndex : Decl := ⟨1,1,fun _ => .var 0,[⟨1,.base,fun _ => .var 0⟩]⟩
#guard err (buildTable 32 [boolD,emptyD]) == some .emptyFamily
#guard err (buildTable 32 [badLarge]) == some (.core (.rejected .mismatch))
#guard err (buildTable 32 [badShare]) == some (.core (.rejected .sharing))
#guard err (buildTable 32 [badIndex]) == some (.core (.rejected .mismatch))

#guard err (same two (7,0,[.var 2,.var 1,.var 0]) (7,0,[.var 2,.var 0,.var 1])) ==
  some (.core (.rejected .mismatch))
#guard (same two (7,0,[.var 2,.var 1,.var 0]) (7,0,[.var 2,.var 1,.var 0])).toOption.isSome

-- A non-identity B0 substitution permutes two live fields, including
-- the one used in the result index. The parameter stays type-only.
def linked : Except String Bool := do
  let t ← table.mapError reprStr
  let x ← (introduce 32 t two 7 0 [.var 2,.var 1,.var 0]).mapError reprStr
  let w ← (YutaCheck.context 32 two).mapError reprStr
  let face : ModuleBoundary.Interface := ⟨3,two,w.down.1,w.down.2⟩
  let f ← (ModuleBoundary.certify 32 face face
    (fun i => if i == 0 then .var 1 else if i == 1 then .var 0 else .var 2)).mapError reprStr
  let y := f.fillIntro x
  let z ← (introduce 32 t two 7 0 [.var 2,.var 0,.var 1]).mapError reprStr
  let _ ← (YutaCheck.Family.compare 32 y.type z.type).mapError reprStr
  return (List.finRange y.tag.ctor.arity).map (live y.tag y.plans) ==
    [some (.var 1),some (.var 0),none] &&
    (List.finRange (decl y.type.family).indices).map y.type.index == [.var 0]

#guard linked.toOption == some true

end Tests.Family
