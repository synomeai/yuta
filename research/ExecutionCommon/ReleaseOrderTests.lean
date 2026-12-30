import ReleaseOrder
import ConserveTests
import ScheduleTests

namespace ReleaseOrder.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests
open Arena.Transfer.Tests Arena.Bare.Tests Arena.Conserve.Tests
open PhysicalSub (execute blank)

def replay (p : Program) (xs : List Act) :=
  execute (blocks p.blocks) ⟨blank,fun _ => ([],p.entry)⟩ xs

def report (k : Surface.Kernel) (x a : Expr) := do
  let o ← Fused.compile k x a
  let xs ← actions o.program 4096
  let m ← replay o.program xs
  let ([⟨_,v⟩],[]) := m.ctrl () | none
  let (s,w) ← o.runOwned 4096
  guard (v == w && s.next == m.mem.next && s.rows.map Prod.fst == m.mem.rows.map Prod.fst)
  let n := (xs.filterMap PhysicalSub.selected).length
  guard ((actions o.program (n-1)).isNone && (actions o.program n).isSome)
  let ids := frees xs
  guard (ids.eraseDups == ids && ids.length + m.mem.rows.length == m.mem.next)
  return (m.mem.next,ids,m.mem.rows.map Prod.fst)

#guard modes.all fun m => (report d (pairV m) (pairTy m)).isSome &&
  (report d (.split (pairV m) (pairTy m) (.pack (pairTy m) (.var 1) (.var 0))) (pairTy m)).isSome

def bitReport (x : Expr) := bitD.bind fun k => report k x pair
#guard [twins,oneCall,unused,twiceCall,twiceSplit,twiceCapture,higherReuse,aliasTerm].all
  (fun t => (bitReport t).isSome)
#guard (bitD.bind fun k => report k closure (.pi .once .index A bit)).isSome
#guard [0,1,2,5,16].all fun n => (mixedK.bind fun k => report k (mix n) mixTy).isSome
#guard (report d (.lam .once linear A U) (.pi .once linear A A)).isNone

-- The shared child survives even after the original binder disappears.
#guard bitReport twins == some (3,[1],[2,0])
#guard bitReport oneCall == some (6,[1,0,3],[5,4,2])
#guard bitReport unused == some (5,[1,0],[4,3,2])
#guard bitReport twiceCall == some (5,[1],[4,3,2,0])
#guard Id.run do
  let some (53,ids,[52,51,0]) := mixedK.bind fun k => report k (mix 16) mixTy | return false
  return ids.length == 50

open Schedule.Tests in
def batches (n : Nat) : Bool := Id.run do
  let some k := mixedK | return false
  let some a := input k off bit | return false
  let some b := input k onBit bit | return false
  let some c := input k (foldN n) nty | return false
  let x := (a,0)
  let y := (b,1)
  let z := (c,0)
  return [[x,y,z],[x,z,y],[y,x,z],[y,z,x],[z,x,y],[z,y,x]].all fun order => Id.run do
    let p := batch k [linear,linear,linear] (order.map Prod.fst)
    let some xs := actions p 4096 | return false
    let some m := replay p xs | return false
    let (stack,[]) := m.ctrl () | return false
    let tags := stack.map fun slot => do
      let .ptr i := slot.val | none
      let (.node _ tag,_) ← Arena.Pop.get m.mem.rows i | none
      return tag
    return tags == order.map (fun j => some j.2) && (n == 0 || !(frees xs).isEmpty)
#guard [0,1,5,16].all batches
end ReleaseOrder.Tests
