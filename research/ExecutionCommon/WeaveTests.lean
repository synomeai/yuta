import Weave
import ScheduleTests

namespace Weave.Tests
open UK2 Yuta.Memory Generate.Tests Schedule.Tests Arena.Flow.Tests

-- All shuffles of two two-instruction chains.
abbrev two (_ : Bool) := 2
def a : Event two := ⟨false,0⟩
def b : Event two := ⟨false,1⟩
def c : Event two := ⟨true,0⟩
def d' : Event two := ⟨true,1⟩

def valid (w : List (Event two)) : Bool :=
  [false,true].all fun i => project i w == [0,1]

def orders := [[a,b,c,d'],[a,c,b,d'],[a,c,d',b],[c,a,b,d'],[c,a,d',b],[c,d',a,b]]
#guard orders.all valid
#guard !valid [b,a,c,d'] && !valid [a,a,c,d'] && !valid [a,b,c]

def own (i : Bool) : Program := ⟨[.intro "Bit" i.toNat [],.bind linear],[]⟩
def tag (s : State) : Option Nat := do
  let [⟨_,.ptr i⟩] := s.stack | none
  let (.node _ j,_) ← Arena.Pop.get s.store.rows i | none
  return j

#guard orders.all fun w =>
  [false,true].all fun i => ((play Arena.Pop.idle own w i).bind tag) == some i.toNat

-- Interleaving A1 B1 A2 B2 with a single stack binds B twice.
def modesOf (ops : List Op) := do
  let s ← CommonStep.Machine.loop Arena.Pop.idle [] ⟨⟨0,[]⟩,[],ops⟩ 4
  return s.stack.map Slot.mode

theorem stackHazard :
    modesOf [.unit,.bind reuse,.unit,.bind linear] = some [linear,reuse] ∧
    modesOf [.unit,.unit,.bind reuse,.bind linear] = some [linear,linear] :=
  ⟨rfl,rfl⟩

-- Build two checked programs with different lengths. Compute counts only
-- in the test harness. The scheduler never needs a bound for either lane.
def length? (cut : Arena.Pop.Cut) (p : Program) (s : State) : Nat → Option Nat
  | 0 => none
  | n+1 => if s.code.isEmpty then some 0 else do
    let t ← tick cut p.blocks s
    return (← length? cut p t n) + 1

def check (depth : Nat) : Bool := Id.run do
  let some k := mixedK | return false
  let some x := input k (foldN depth) nty | return false
  let some y := input k flipBit bit | return false
  let cut := Arena.Live.retire k.fams.sig
  let px := batch k [linear] [x]
  let py := batch k [linear] [y]
  let p := fun i : Bool => if i then py else px
  let some n := length? cut (p false) (init (p false)) 4096 | return false
  let some m := length? cut (p true) (init (p true)) 4096 | return false
  let xs := List.replicate n false
  let ys := List.replicate m true
  let alt := (List.range (max n m)).flatMap fun i =>
    (if i < n then [false] else []) ++ (if i < m then [true] else [])
  return [xs ++ ys,ys ++ xs,alt,alt.reverse].all fun ids =>
    [false,true].all fun i => Id.run do
      let some s := drive cut p ids i | return false
      return s.code.isEmpty && tag s == some i.toNat

#guard [0,1,5,16].all check
end Weave.Tests
