import YutaRun.Join
import Tests.Case

namespace Tests.Join
open YutaCore YutaUsage YutaCore.Family YutaCore.Case YutaCheck.Case ModuleBoundary ModuleBoundary.Join
open YutaRun YutaRun.Join

#guard checkedCaller.toOption == some (.lam true (.lam true (.lam true
  (.app (.slot 1) (.app (.slot 2) (.slot 0))))))
#guard (YutaCheck.certify 32 (params 3) (applyBoth (.app (.var 1) (.var 0))) signature).isOk == false

def er := Mode.pass .erased
def fields : Fields 1 4 :=
  .snoc (.snoc (.snoc .base er (.var 0)) lin (.var 1)) lin (.var 2)
def choice : Decl := ⟨1,1,fun _ => .var 0,[
  ⟨4,fields,fun _ => .var 1⟩,⟨4,fields,fun _ => .var 0⟩]⟩

-- A, P, f, erased ticket, x, y. The result depends on the declared index.
def row : Term 7 := .sigma er lin (.var 6)
  (.sigma lin lin (.var 7) (.app (.var 7) (.var 2)))
def result (i : Fin 6) : Term 6 := .sigma er lin (.var 5)
  (.sigma lin lin (.var 6) (.app (.var 6) (.var i.succ.succ)))
def arm (i other : Fin 6) : Term 6 :=
  .pack (result i) (.var 2)
    (.pack (.sigma lin lin (.var 5) (.app (.var 5) (.var i.succ)))
      (.var other) (.app (.var 3) (.var i)))

def vars (n : Nat) (xs : List Nat) : List (Term n) :=
  xs.filterMap fun i => if h : i < n then some (.var ⟨i,h⟩) else none

def observe : Value → Option (UInt8 × UInt8)
  | .pair .absent (.pair (.atom _ x) (.atom _ y)) => some (x,y)
  | _ => none

def experiment : E Bool := do
  let t ← (YutaCheck.Family.buildTable 32 [choice,choice]).mapError reprStr
  let a ← (YutaCheck.Family.resolve t 0 0).mapError reprStr
  if eq : (decl a.family).parameters = 1 then
    let familyTy : Term 1 := .pi .many .index (.var 0) (.univ 0)
    let fnTy : Term 2 := .pi .once lin (.var 1) (.app (.var 1) (.var 0))
    let cap : Fields 1 3 := .snoc (.snoc .base .index familyTy) lin fnTy
    let h : Header t := ⟨a.family,3,eq.symm ▸ cap⟩
    let M ← (motive h [⟨0,7,row⟩,⟨1,7,row⟩]).mapError reprStr
    let e ← (check 64 lin M [⟨0,6,arm 1 0⟩,⟨1,6,arm 0 1⟩]).mapError reprStr
    let .error (.branch 1 (.rejected .mismatch)) :=
      check 64 lin M [⟨0,6,arm 1 0⟩,⟨1,6,arm 1 0⟩] | throw "wrong index"
    let p := port e
    let same := [5,4,3,2,1,0]
    let swap := [5,4,3,2,0,1]
    let flip ← (build 64 p p fun j => (1-j.val,vars _ same)).mapError reprStr
    if (checkShape 64 flip).isOk then throw "tag alone changed the index"
    let both ← (build 64 p p fun j => (1-j.val,vars _ swap)).mapError reprStr
    let _ ← (checkShape 64 both).mapError reprStr
    let _ ← (checkShape 64 (compose flip flip)).mapError reprStr
    let change ← (build 64 p p fun j =>
      (j.val,vars _ (if j.val == 0 then swap else same))).mapError reprStr
    -- Malformed second row must fail even when only the first row will run.
    for bad in [[5,4,3,2,1,1],[5,4,3,1,2,0],[5,4,3,2,0]] do
      if (build 64 p p fun j => (j.val,vars _ (if j.val == 0 then same else bad))).isOk then
        throw "unchecked branch"
    if (build 64 p p fun _ => (2,vars _ same)).isOk then throw "tag"
    let g := Ctx.bind (.bind (.bind cap.ctx er (.var 2)) lin (.var 3)) lin (.var 4)
    let u ← (YutaCheck.context 32 g).mapError reprStr
    let I : Interface := ⟨6,g,u.down.1,u.down.2⟩
    let path := Path.step flip (.step change (.done p))
    let prog ← compile e path
    let joined ← compile e (.step (compose flip change) (.done p))
    for j in [0,1] do
      let a ← (ModuleBoundary.Case.bind 64 I e 0 j [.var 5,.var 4,.var 3]
        [.var 2,.var 1,.var 0]).mapError reprStr
      let c := exitAt e (path.follow (enter a))
      let some code := emit c.plan | throw "projection"
      -- Both inputs select y after routing. Only the tag and the frame together determine it.
      unless c.output == result 0 && c.slot.val == 1-j do throw "substitution"
      for ticket in [Value.absent,.atom .request 255] do
        let env := [Value.atom .right 2,.atom .left 1,ticket,.closure true (.slot 0) [],.absent,.absent]
        let expected := some (1,2)
        unless observe (← eval 96 env code) == expected &&
          observe (← run 96 prog env a) == expected &&
          observe (← run 96 joined env a) == expected do throw "VM disagreement"
    -- All two-stage tables. Each source row chooses (target tag, permutation).
    let tables ← (List.range 16).mapM fun n => do
      let f ← (build 64 p p fun j =>
        let b := if j.val == 0 then n % 4 else n / 4
        (b % 2,vars _ (if b < 2 then same else swap))).mapError reprStr
      return (n,f)
    let env := [Value.atom .right 2,.atom .left 1,.absent,.closure true (.slot 0) [],.absent,.absent]
    for (m,f) in tables do
      for (n,b) in tables do
        let route := Path.step f (.step b (.done p))
        let vm ← compile e route
        for j in [0,1] do
          let src ← (ModuleBoundary.Case.bind 64 I e 0 j [.var 5,.var 4,.var 3]
            [.var 2,.var 1,.var 0]).mapError reprStr
          let dst := exitAt e (route.follow (enter src))
          let some c := emit dst.plan | throw "no plan"
          let i := m / (4 ^ j) % 4
          let k := n / (4 ^ (i % 2)) % 4
          let y := (i / 2 + k / 2 + k % 2) % 2 == 1
          let expected := if y then some (1,2) else some (2,1)
          unless dst.slot.val == k % 2 && dst.output == result (if y then 0 else 1) &&
              observe (← eval 96 env c) == expected &&
              observe (← run 96 vm env src) == expected do
            throw s!"table {m} then {n}, input {j}"
    return true
  throw "parameters"

#guard experiment.toOption == some true

-- A single shared receiver, two different telescopes. Unselected arms
-- must stay suspended. The second arm needs a field absent from the first.
def uneven : E Bool := do
  let ⟨_,h⟩ ← Tests.Case.header
  let M ← (motive h Tests.Case.result).mapError reprStr
  let e ← (check 32 lin M [Tests.Case.ok,Tests.Case.refuse]).mapError reprStr
  let p := port e
  let f : Switch p p := fun j => ⟨j,ident _⟩
  let prog ← compile e (.step f (.done p))
  let g := Ctx.bind (.bind (params 1) lin (.var 0)) lin (.var 1)
  let u ← (YutaCheck.context 32 g).mapError reprStr
  let I : Interface := ⟨3,g,u.down.1,u.down.2⟩
  let a ← (ModuleBoundary.Case.bind 32 I e 0 0 [.var 2,.var 1] [.var 0]).mapError reprStr
  let r := Ctx.bind g lin (.var 2)
  let v ← (YutaCheck.context 32 r).mapError reprStr
  let J : Interface := ⟨4,r,v.down.1,v.down.2⟩
  let b ← (ModuleBoundary.Case.bind 32 J e 0 1 [.var 3,.var 2] [.var 1,.var 0]).mapError reprStr
  let env := [Value.atom .left 9,.atom .request 77,.absent]
  let .pair (.atom .left 9) (.atom .request 77) ← run 96 prog env a | throw "short"
  let .pair (.atom .left 9) (.pair (.atom .right 6) (.atom .request 77)) ←
    run 96 prog (.atom .right 6 :: env) b | throw "long"
  return true

#guard uneven.toOption == some true
end Tests.Join
