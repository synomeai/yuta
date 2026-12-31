import LocalRelease
import PaidCodeTests

namespace LocalRelease.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests
open Arena.Transfer.Tests Arena.Bare.Tests Arena.Conserve.Tests PaidCode
open Arena.ShapeCut.Tests (branch)

def both := Expr.pack (.sigma linear linear pair pair) oneCall twiceCall
def inspect (t a : Expr) := do
  let k ← bitD
  let p ← compileLocal k t a
  let old ← PaidCode.compile k t a
  let (s,_) ← PaidCode.evaluate p 4096
  return (PaidCode.Tests.sites p,PaidCode.Tests.sites old,s.rows.map Prod.fst)


def compare (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some p := compileLocal k x a | return false
  let some o := Fused.compile k x a | return false
  let some (s,v) := PaidCode.evaluate p 4096 | return false
  let some (_,w) := Fused.evaluate k (some o) 4096 | return false
  return v == w && match v with
    | .ptr i => s.rows.any (·.1 == i)
    | _ => true

#guard modes.all fun m => compare d (pairV m) (pairTy m) &&
  compare d (.split (pairV m) (pairTy m) (.pack (pairTy m) (.var 1) (.var 0))) (pairTy m)

#guard Id.run do
  let some k := bitD | return false
  return [oneCall,unused,twiceCall,twiceSplit,twiceCapture,higherReuse,aliasTerm,twins].all
    (fun t => compare k t pair) && compare k closure (.pi .once .index A bit) &&
    compare k both (.sigma linear linear pair pair)

#guard Id.run do
  let some k := mixedK | return false
  return [0,1,2,5,16].all fun n =>
    compare k (mix n) mixTy && [off,onBit].all (fun v => compare k (branch n v) mixTy)

#guard (compileLocal d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard (compileLocal d U U).isNone

-- Same function, same unused parameter. The second caller still needs it.
def ignoreBit := Expr.lam .once reuse bit onBit
def callIgnore (arg : Expr) := Expr.split
  (.pack (.sigma linear .index (.pi .once reuse bit bit) A) ignoreBit U) bit
  (.app (.var 1) arg)
def fresh := callIgnore off
def borrowed := usingBit pair (.pack pair (.var 1) (callIgnore (.var 3)))

def probe (t a : Expr) (n : Nat) := do
  let k ← bitD
  let p ← compileLocal k t a
  let y ← PaidCode.run p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ n
  let ⟨.drop 1,_⟩::_ := y.code | none
  let _::⟨_,.ptr i⟩::tail := y.stack | none
  let z ← PaidCode.run p.blocks {y with mem := Arena.Live.release y.mem i} 4096
  let [⟨_,.ptr j⟩] := z.stack | none
  let row ← Arena.Pop.get z.mem.rows j
  return (i,tail.map Yuta.Memory.Slot.val,row.2.map Yuta.Memory.Slot.val,z.mem.rows.map Prod.fst)
#guard probe fresh bit 7 == some (2,[.moved (some 0)],[],[3])
#guard probe borrowed pair 10 == some (0,[.moved (some 2),.ptr 0],[.ptr 0,.ptr 4],[5,4])
#guard Id.run do
  let some k := bitD | return false
  let some p := compileLocal k borrowed pair | return false
  let some (s,.ptr j) := PaidCode.evaluate p 4096 | return false
  let some row := Arena.Pop.get s.rows j | return false
  return compare k fresh bit && compare k borrowed pair &&
    row.2.map Yuta.Memory.Slot.val == [.ptr 0,.ptr 4] && (Arena.Pop.get s.rows 0).isSome

#guard match inspect both (.sigma linear linear pair pair) with
  | some ([("split",.keep),("app",.keep),("app",.keep),("split",.freeTop),
      ("app",.freeTop),(_,.keep)],old,rows) =>
    old.all (·.2 == .keep) && rows.length == 9
  | _ => false
-- Split the same checked result at several depths, retaining the
-- annotations inside each child (including code in nested blocks).
deriving instance BEq for Op
def sameImage (p q : Image) : Bool :=
  let line := fun (c : PaidCode.Code) => c.map fun i => (i.op,decide (i.after = .freeTop))
  line p.entry == line q.entry && p.blocks.map line == q.blocks.map line

#guard Id.run do
  let some k := bitD | return false
  let some p := compilePlan k both (.sigma linear linear pair pair) | return false
  let some full := compileLocal k both (.sigma linear linear pair pair) | return false
  let some l := compileLocal k oneCall pair | return false
  let some r := compileLocal k twiceCall pair | return false
  let [whole] := p.lanes 0 | return false
  let [left,right] := p.lanes 1 | return false
  let job := fun i : Bool => if i then right else left
  let alt := List.flatten (List.replicate 64 [false,true])
  let serial := List.replicate 64 true ++ List.replicate 64 false
  let done := fun ids => [false,true].all fun i => Id.run do
    let some s := Issued.drive job ids i | return false
    let some (_,v) := PaidCode.evaluate (job i) 64 | return false
    let [z] := s.stack | return false
    return s.code.isEmpty && z.val == v
  return [alt,alt.reverse,serial,serial.reverse].all done &&
    sameImage whole full && sameImage left l && sameImage right r &&
    [right,left].all (fun job => (PaidCode.evaluate job 4096).isSome)

#guard modes.all fun b => modes.all fun c => Id.run do
  let ty := Expr.sigma b c A A
  let some p := compilePlan d (.pack ty U U) ty | return false
  let [l,r] := p.lanes 8 | return false
  return l.entry.length == (if b.live then 1 else 0) &&
    r.entry.length == (if c.live then 1 else 0)

end LocalRelease.Tests
