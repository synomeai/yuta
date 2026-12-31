import DependencyRun
import ContextTests

namespace Arena.DependencyTests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests
open Arena.Transfer.Tests Arena.Bare.Tests
open Arena.ContextRun.Tests (calls chain closure)

def run (t a : Expr) := do
  let k ← bitD
  let o ← Fused.compile k t a
  o.runRegions 8192

def rows (x : Expr) := (run x pair).map fun (s,v) => (s.next,s.rows.map Prod.fst,v)

def atFuel (t : Expr) (fuel : Nat) := do
  let k ← bitD
  let o ← Fused.compile k t pair
  let p := o.program
  let st ← DependencyRun.loop p.blocks ⟨⟨0,[]⟩,∅,0,[],p.entry⟩ fuel
  return (st.code.head?,st.cursor,st.store.rows.map Prod.fst,st.table.size)

-- After the first split the borrower is still needed. The final drop
-- releases both the shared parent and its child in the same transition.
#guard match atFuel twiceSplit 6,atFuel twiceSplit 17,atFuel twiceSplit 18 with
  | some (_,0,[1,0],2),some (some (.drop 1),0,[5,4,3,1,0],5),some (none,3,[5,4,3],3) => true
  | _,_,_ => false

#guard rows twiceSplit == some (6,[5,4,3],.ptr 5)
#guard rows oneCall == some (6,[5,4,2],.ptr 5)
#guard rows twiceCall == some (5,[4,3,2],.ptr 4)
#guard rows twiceCapture == some (5,[4,0],.ptr 4)
#guard rows higherReuse == some (5,[4,3,2],.ptr 4)
#guard rows unused == some (5,[4,3,2],.ptr 4)
#guard [0,1,2,4,8,16,32].all fun n =>
  rows (calls n) == some (2*n+3,[2*n+2,0],.ptr (2*n+2)) &&
  rows (chain n) == some (n+3,[n+2,0],.ptr (n+2))

-- Compare both machines on the same compiled output, including early
-- exhaustion. Read back both fields so that a stale child fails the test.
def tags (s : Pop.Store) (v : Value) : Option (List Nat) := do
  let .ptr i := v | none
  let (.pair,fs) ← Pop.get s.rows i | none
  (Model.vals fs).mapM fun (v : Value) => do
    let .ptr j := v | none
    let (.node _ tag,[]) ← Pop.get s.rows j | none
    return tag

def check (t : Expr) (want : List Nat) : Bool := Id.run do
  let some k := bitD | return false
  let some o := Fused.compile k t pair | return false
  let some (s,v) := o.runRegions 8192 | return false
  if tags s v != some want then return false
  return [0,1,2,4,8,12,16,17,18,32,64,8192].all fun n =>
    (o.runRegions n).map Prod.snd == (o.runOwned n).map Prod.snd

#guard check oneCall [1,0] && check twiceSplit [1,1] && check twiceCall [0,0]
#guard check twiceCapture [0,0] && check aliasTerm [0,1] && check (calls 32) [0,0]
#guard Id.run do
  let some (s,.ptr 2) := run closure (.pi .once .index A bit) | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]
#guard modes.all fun mode => Id.run do
  let some o := Fused.compile d (pairV mode) (pairTy mode) | return false
  return (o.runRegions 64).isSome
#guard [0,1,2,4,8,16,32].all fun n => Id.run do
  let some k := mixedK | return false
  let some o := Fused.compile k (mix n) mixTy | return false
  let some (s,.ptr i) := o.runRegions 8192 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr j,.ptr 0] := Model.vals fs | return false
  let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
  let some (.node _ 0,[]) := Pop.get s.rows j | return false
  return j != 0 && s.rows.map Prod.fst == [i,j,0]
#guard (run (.split (.pack (.sigma linear .index bit A) off U)
  pair (.pack pair (.var 1) (.var 1))) pair).isNone

-- A nested, overlapping interval can hide an obsolete cell. The outer
-- shell sees 5 and 0. The inner shell sees only 1. Cell 3 is retained.
def nestedPair := Expr.sigma linear linear pair bit
#guard Id.run do
  let some (s,.ptr 6) := run (.pack nestedPair twiceCapture onBit) nestedPair | return false
  let some (.pair,outer) := Pop.get s.rows 6 | return false
  let some (.pair,inner) := Pop.get s.rows 5 | return false
  return s.rows.map Prod.fst == [6,5,3,1,0] &&
    Model.vals outer == [.ptr 5,.ptr 0] && Model.vals inner == [.ptr 1,.ptr 1]
end Arena.DependencyTests
