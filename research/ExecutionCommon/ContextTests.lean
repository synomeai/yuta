import ContextRun
import BareTests

namespace Arena.ContextRun.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests Arena.Transfer.Tests Arena.Bare.Tests

def run (x ty : Expr) (depth := 0) := bitD.bind fun k => ContextRun.execute k x ty 8192 depth
def rows (x : Expr) (depth := 0) :=
  (run x pair depth).map fun (s,v) => (s.next,s.rows.map Prod.fst,v)
def nested : Nat → Expr
  | 0 => .var 1
  | n+1 => .split (.pack (.sigma reuse .index bit A) (nested n) U) bit (.var 1)
def chain (n : Nat) := usingBit pair (.pack pair (nested n) (.var 1))
def old (x : Expr) := (bitD.bind fun k => Returning.execute k x pair 8192 0).map fun (s,v) =>
  (s.next,s.rows.map Prod.fst,v)
def nest : Nat → Expr
  | 0 => .var 0
  | n+1 => .split (.pack (.sigma linear .index (.pi .once linear bit bit) A)
    (.lam .once linear bit (nest n)) U) bit (.app (.var 1) (.var 2))
def calls (n : Nat) := usingBit pair (.pack pair (.app (.lam .once linear bit (nest n)) (.var 1)) (.var 1))

-- Both fields are loans of the same Bit. Do not count them as two owners.
#guard old (calls 8) == some (19, ((List.range 17).reverse.map (· + 2)) ++ [0],.ptr 18)
#guard [0,1,2,4,8,16,32].all fun n =>
  rows (calls n) == some (2*n+3,[2*n+2,0],.ptr (2*n+2)) &&
  rows (chain n) == some (n+3,[n+2,0],.ptr (n+2))
#guard rows twiceCapture == some (5,[4,2,0],.ptr 4)
#guard old oneCall == some (6,[5,4,3,2,0],.ptr 5)
#guard rows oneCall == some (6,[5,4,2,0],.ptr 5)
#guard rows oneCall 4 == some (3,[2,1,0],.ptr 2)
def twins := usingBit pair (.pack pair (.var 1) (.var 1))
def closure := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
def observe := Expr.lam .once linear bit (invert (.var 0))
def rebuild := Expr.lam .once linear bit
  (.elim "Bit" [[],[]] (.lam .many .index bit bit) [off,onBit] (.var 0))
def ident := Expr.lam .once linear bit (.var 0)
def via (fn : Expr) := usingBit pair
  (.pack pair (.app fn (.var 1)) (.var 1))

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
#guard modes.all fun m => (ContextRun.execute d (pairV m) (pairTy m) 64).isSome
#guard (run (.split (.pack (.sigma linear .index bit A) off U)
  pair (.pack pair (.var 1) (.var 1))) pair).isNone
#guard [0,1,2,4,16].all fun n => Id.run do
  let some k := mixedK | return false
  let some (s,.ptr i) := ContextRun.execute k (mix n) mixTy 8192 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr j,.ptr 0] := Model.vals fs | return false
  let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
  let some (.node _ 0,[]) := Pop.get s.rows j | return false
  return j != 0
#guard tags (calls 32) == some [0,0]
#guard tags (via rebuild) == some [0,0]
#guard Id.run do
  let some (s,.ptr 2) := run closure (.pi .once .index A bit) | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]
#guard [ident,rebuild].all fun fn => Id.run do
  let some (s,.ptr i) := run (via fn) pair | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr a,.ptr b] := Model.vals fs | return false
  return (a == b) == (fn == ident)

end Arena.ContextRun.Tests
