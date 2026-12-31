import RegionRun
import ContextTests

namespace Arena.RegionRun.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests Arena.Transfer.Tests Arena.Bare.Tests

def run (x ty : Expr) (depth := 0) := bitD.bind fun k => RegionRun.execute k x ty 8192 depth
def rows (x : Expr) (depth := 0) :=
  (run x pair depth).map fun (s,v) => (s.next,s.rows.map Prod.fst,v)
open Arena.ContextRun.Tests (calls chain ident rebuild observe via closure)
def tags (x : Expr) : Option (List Nat) := do
  let (s,.ptr i) ← run x pair | none
  let (.pair,fs) ← Pop.get s.rows i | none
  (Model.vals fs).mapM fun (v : Value) => do
    let .ptr j := v | none
    let (.node _ tag,[]) ← Pop.get s.rows j | none
    return tag

#guard tags oneCall == some [1,0]
#guard tags (via ident) == some [0,0]
#guard tags (via observe) == some [1,0]
#guard tags twiceCall == some [0,0]
#guard tags twiceSplit == some [1,1]
#guard tags twiceCapture == some [0,0]
#guard tags higherReuse == some [0,0]
#guard tags aliasTerm == some [0,1]
#guard tags unused == some [1,1]
#guard modes.all fun m => (RegionRun.execute d (pairV m) (pairTy m) 64).isSome
#guard (run (.split (.pack (.sigma linear .index bit A) off U)
  pair (.pack pair (.var 1) (.var 1))) pair).isNone
#guard [0,1,2,4,16].all fun n => Id.run do
  let some k := mixedK | return false
  let some (s,.ptr i) := RegionRun.execute k (mix n) mixTy 8192 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr j,.ptr 0] := Model.vals fs | return false
  let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
  let some (.node _ 0,[]) := Pop.get s.rows j | return false
  return j != 0
#guard tags (calls 32) == some [0,0]
#guard tags (via rebuild) == some [0,0]
#guard [ident,rebuild].all fun fn => Id.run do
  let some (s,.ptr i) := run (via fn) pair | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr a,.ptr b] := Model.vals fs | return false
  return (a == b) == (fn == ident)



#guard rows oneCall == some (6,[5,4,2],.ptr 5)
#guard rows unused == some (5,[4,3,2],.ptr 4)
#guard rows twiceCapture == some (5,[4,2,0],.ptr 4)
#guard [0,1,2,4,8,16,32].all fun n =>
  rows (calls n) == some (2*n+3,[2*n+2,0],.ptr (2*n+2)) &&
  rows (chain n) == some (n+3,[n+2,0],.ptr (n+2))
#guard Id.run do
  let some (s,.ptr 2) := run closure (.pi .once .index A bit) | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

def before (x : Expr) (n : Nat) := do
  let k ← bitD
  let p ← Returning.compile k x pair 0
  let f ← RegionRun.loop p.blocks ⟨(⟨0,[]⟩,[]),[],p.entry⟩ n
  return (f.code.head?,f.store.1.rows.map Prod.fst,f.store.2,Model.vals f.stack)

-- App consumes the oldest cell first. Drop also works beneath a newer pair.
#guard match before oneCall 6, before oneCall 7 with
  | some (some .app,[3,2,0],[],.ptr 0 :: _), some (_, [3,2],[],.ptr 3 :: _) => true
  | _,_ => false
#guard match before unused 6, before unused 7 with
  | some (some (.drop 1),[4,3,2,0],[],_), some (none,[4,3,2],[],_) => true
  | _,_ => false

-- Regression limit. Neither the borrowed pair nor its Bit is a result
-- field. Both remain in the shared region even after the last observation.
#guard Id.run do
  let some (s,.ptr 5) := run twiceSplit pair | return false
  let some (.pair,fs) := Pop.get s.rows 5 | return false
  return s.rows.map Prod.fst == [5,4,3,1,0] && Model.vals fs == [.ptr 4,.ptr 3]

end Arena.RegionRun.Tests
