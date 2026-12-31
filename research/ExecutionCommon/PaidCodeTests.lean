import PaidCode
import ConserveTests
import ShapeCutTests

namespace PaidCode.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests
open Arena.Transfer.Tests Arena.Bare.Tests Arena.Conserve.Tests
open Arena.ShapeCut.Tests (branch)

def compare (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some p := compile k x a | return false
  let some o := Fused.compile k x a | return false
  let some (_,v) := evaluate p 4096 | return false
  let some (_,w) := Fused.evaluate k (some o) 4096 | return false
  if v != w then return false
  return [0,1,2,3,5,8,15,16,32,4096].all fun n =>
    let observe := fun (z : Arena.Pop.Store × Value) => (z.1.next,z.1.rows.map Prod.fst,z.2)
    (evaluate p n).map observe == (Arena.PortCut.execute k x a n 0).map observe

#guard modes.all fun m => compare d (pairV m) (pairTy m) &&
  compare d (.split (pairV m) (pairTy m) (.pack (pairTy m) (.var 1) (.var 0))) (pairTy m)

#guard Id.run do
  let some k := bitD | return false
  return [oneCall,unused,twiceCall,twiceSplit,twiceCapture,higherReuse,aliasTerm,twins].all
    (fun t => compare k t pair) && compare k closure (.pi .once .index A bit)

#guard Id.run do
  let some k := mixedK | return false
  return [0,1,2,5,16].all fun n =>
    compare k (mix n) mixTy && [off,onBit].all (fun v => compare k (branch n v) mixTy)

#guard (compile d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard (compile d U U).isNone

def sites (p : Image) :=
  (p.entry ++ p.blocks.flatten).filterMap fun i =>
    match i.op with
    | .split .. => some ("split",i.after)
    | .app => some ("app",i.after)
    | .elim k _ => some (k,i.after)
    | _ => none

def inspect (x : Expr) := do
  let k ← bitD
  let p ← compile k x pair
  let (s,_) ← evaluate p 4096
  return (sites p,s.next,s.rows.map Prod.fst)


#guard match inspect oneCall with
  | some ([("split",.freeTop),("app",.freeTop),(_,.keep)],6,[5,4,3,2]) => true
  | _ => false
#guard inspect twiceCall == some ([("split",.keep),("app",.keep),("app",.keep)],5,[4,3,2,0])
#guard inspect twiceCapture == some ([("split",.keep),("split",.keep),("app",.keep),("app",.keep)],5,[4,3,2,0])
#guard Id.run do
  let some k := mixedK | return false
  let some p := compile k (mix 16) mixTy | return false
  let some (s,_) := evaluate p 4096 | return false
  return s.next == 53 && s.rows.map Prod.fst == [52,51,0] &&
    (sites p).map Prod.snd == [.keep,.freeTop,.freeTop,.freeTop,.freeTop]

-- An ordinary shared Bit is still accessible through both fields.
#guard Id.run do
  let some k := bitD | return false
  let some p := compile k twins pair | return false
  let some (s,.ptr i) := evaluate p 4096 | return false
  let some (.pair,fs) := Arena.Pop.get s.rows i | return false
  return Model.vals fs == [.ptr 0,.ptr 0] && s.rows.map Prod.fst == [2,0]

-- Overriding the generated call policy makes the second use fail.
def unsafeCalls (p : Image) : Image :=
  let force := List.map fun i : Instr =>
    match i.op with
    | .app => {i with after := .freeTop}
    | _ => i
  ⟨force p.entry,p.blocks.map force⟩
#guard Id.run do
  let some k := bitD | return false
  let some p := compile k twiceCall pair | return false
  return (evaluate p 128).isSome && (evaluate (unsafeCalls p) 128).isNone
end PaidCode.Tests
