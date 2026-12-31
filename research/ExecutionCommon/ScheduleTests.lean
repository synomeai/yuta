import Schedule
import JointTests

namespace Schedule.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Flow.Tests

structure Input (k : Surface.Kernel) where
  term : Expr
  ok : Checked k.fams term

def input (k : Surface.Kernel) (t a : Expr) : Option (Input k) :=
  match h : Fused.compile k t a with
  | none => none
  | some _ =>
    have cert := Fused.certified h
    some ⟨Generate.Entry k t,(Generate.atCut cert.2.1 cert.1 .refl).1⟩

def batch (k : Surface.Kernel) (ms : List YutaUsage.Grant) (xs : List (Input k)) :=
  emit k.log.tabled ms (xs.map Input.term) (by
    intro t mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact i.ok)

#guard Id.run do
  let some i := input d U A | return false
  return modes.all fun m => modes.all fun n =>
    match execute d.fams.sig (batch d [m,n] [i,i]) 16 with
    | some ⟨_,vs,[]⟩ => vs.length == ([m,n].filter YutaUsage.Grant.live).length
    | _ => false

def checkOrders (depth : Nat) : Bool := Id.run do
  let some k := mixedK | return false
  let some a := input k (.intro "Bit" 0 []) bit | return false
  let some b := input k (.intro "Bit" 1 []) bit | return false
  let some c := input k (foldN depth) nty | return false
  let .intro bn _ _ := a.term | return false
  let .intro nn _ _ := Generate.Entry k z | return false
  let x := (a,(bn,0))
  let y := (b,(bn,1))
  let z := (c,(nn,0))
  return [[x,y,z],[x,z,y],[y,x,z],[y,z,x],[z,x,y],[z,y,x]].all fun ys => Id.run do
    let p := batch k [linear,linear,linear] (ys.map Prod.fst)
    let some ⟨s,vs,[]⟩ := execute k.fams.sig p 8192 | return false
    let keys := vs.map fun v => do
      let .ptr i := v.val | none
      let (.node name tag,_) ← Arena.Pop.get s.rows i | none
      return (name,tag)
    return keys == ys.map (fun y => some y.2)
#guard [0,1,5,16].all checkOrders

def firstTag (a b : Nat) (fix : Bool) : Option Nat := do
  let p : Program := ⟨[.intro "Bit" a [],.intro "Bit" b []] ++
    (if fix then [.swap] else []) ++ [.pack linear linear],[]⟩
  let (s,.ptr i) ← CommonStep.Machine.run Arena.Pop.idle p 8 | none
  let (.pair,fs) ← Arena.Pop.get s.rows i | none
  let [.ptr j,_] := Model.vals fs | none
  let (.node _ tag,_) ← Arena.Pop.get s.rows j | none
  return tag

theorem positionMatters : firstTag 1 0 false = some 0 ∧
    firstTag 0 1 false = some 1 ∧ firstTag 0 1 true = some 0 :=
  ⟨rfl,rfl,rfl⟩

-- The sole input must remain available until load moves it.
def move (ops : List Op) :=
  (CommonStep.Machine.run Arena.Pop.idle ⟨.unit :: ops,[]⟩ 4).isSome

theorem useBeforeDrop : move [.load 0,.drop 1] = true ∧
    move [.drop 0,.load 0] = false := ⟨rfl,rfl⟩

end Schedule.Tests
