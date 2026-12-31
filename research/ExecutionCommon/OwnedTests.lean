import Owned
import ContextTests

namespace Arena.OwnedTests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests
open Arena.Transfer.Tests Arena.Bare.Tests
open Arena.ContextRun.Tests (calls chain closure)

-- Compile once. Compare values across policies, never the full stores.
def check (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some o := Fused.compile k x a | return false
  let some (_,v) := o.runOwned 8192 | return false
  let .ok nf := o.compute 4096 | return false
  if nf != o.normalize () then return false
  return [0,1,2,3,4,6,7,8,9,10,11,12,32,8192].all fun n =>
    let actual := (o.runOwned n).map Prod.snd
    actual == (o.run k n).map Prod.snd && (actual.isNone || actual == some v)

#guard modes.all fun m => check d (pairV m) (pairTy m) &&
  check d (.split (pairV m) (pairTy m) (.pack (pairTy m) (.var 1) (.var 0))) (pairTy m)
#guard Id.run do
  let some k := bitD | return false
  return [oneCall,unused,twiceCall,twiceSplit,twiceCapture,higherReuse,aliasTerm,
    calls 8,calls 32,chain 16].all (fun t => check k t pair) &&
    check k closure (.pi .once .index A bit)
#guard Id.run do
  let some k := mixedK | return false
  return [0,1,5,16].all fun n => check k (mix n) mixTy

-- Same value and allocation history length. The new machine removes
-- the consumed closure and argument before returning the pair.
#guard Id.run do
  let some k := bitD | return false
  let some o := Fused.compile k oneCall pair | return false
  let some (old,.ptr 5) := o.run k 128 | return false
  let some (cur,.ptr 5) := o.runOwned 128 | return false
  let some (.pair,fs) := Arena.Pop.get cur.rows 5 | return false
  return old.next == 6 && cur.next == 6 && old.rows.map Prod.fst == [5,4,3,2,0] &&
    cur.rows.map Prod.fst == [5,4,2] && Model.vals fs == [.ptr 4,.ptr 2]

-- A module variable may disappear on expansion. Reuse the prepared output.
#guard Id.run do
  let some k := d.push (.const "v" ⟨linear,A⟩ (some U)) | return false
  if h : k.module.items.all (·.body.isSome) then
    let some o := Fused.compileWith k (Fused.init k (List.all_eq_true.mp h)) (.global "v") A
      | return false
    return (o.runOwned 0).isNone && (o.runOwned 1).map Prod.snd == some .unit &&
      o.normalize () == U
  return false

#guard (Fused.executeOwned d (.lam .once linear A U) (.pi .once linear A A) 64).isNone
#guard (Fused.executeOwned d U U 64).isNone
#guard Id.run do
  let some k := bitD | return false
  return (Fused.executeOwned k (.split (.pack (.sigma linear .index bit A) off U)
    pair (.pack pair (.var 1) (.var 1))) pair 128).isNone
end Arena.OwnedTests
