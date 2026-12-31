import Conserve
import BareTests

namespace Arena.Conserve.Tests
open UK2 UK3 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests
open Arena.Transfer.Tests Arena.Bare.Tests

-- Saturation leaves a choice of reads. Both choices leave the identical
-- reusable slot, even though the selected environments differ.
private def twice := plus (delta 0) (delta 0)
private def takeHead : ReadsAt := fun i => i == 0
private def skipAll : ReadsAt := fun _ => false
private def sample (m : YutaUsage.Grant) : Rho := [some ⟨m,.ptr 5⟩]

example : Mask twice takeHead ∧ Mask twice skipAll := by
  constructor <;> intro i <;> cases i <;> simp [twice,plus,delta,takeHead,skipAll,Tracks] <;> decide

example : selectEnv takeHead (sample reuse) ≠ selectEnv skipAll (sample reuse) ∧
    burn takeHead (sample reuse) = residual twice (sample reuse) ∧
    burn skipAll (sample reuse) = residual twice (sample reuse) := by decide

-- Without Stock a saturated bill could still be presented with a linear slot.
example : burn takeHead (sample linear) ≠ residual twice (sample linear) := by decide

-- A shared read and a private move may coexist in either order.
example : residual (plus (delta 0) (times reuse.weight (delta 1)))
      [some ⟨linear,.ptr 5⟩,some ⟨reuse,.ptr 9⟩] =
    [some ⟨.index,tomb (.ptr 5)⟩,some ⟨reuse,.ptr 9⟩] := by decide

-- Only the runtime linear slot contributes, even for a nonempty f.
example : due (fun i => [i]) (delta 0) [some ⟨linear,.ptr 5⟩] = [5] := by decide
example : due (fun i => [i]) (delta 0) [some ⟨reuse,.ptr 5⟩] = [] := by decide
example : due (fun i => [i]) (plus (delta 0) (delta 0)) [some ⟨reuse,.ptr 5⟩] = [] := by decide
example : due (fun i => [i]) (plus (delta 0) (delta 2))
    [some ⟨linear,.ptr 5⟩,none,some ⟨linear,.ptr 9⟩] = [5,9] := by decide

def twins := usingBit pair (.pack pair (.var 1) (.var 1))
def closure := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
def runBit (x ty : Expr) := bitD.bind fun k => Conserve.execute k x ty 1024

-- A returned pair has two linear fields naming ONE physical cell.
#guard Id.run do
  let some (s,.ptr 2) := runBit twins pair | return false
  let [(2,.pair,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨linear,.ptr 0⟩,⟨linear,.ptr 0⟩]

-- The same expression with a linear binder must be rejected.
#guard (runBit (.split (.pack (.sigma linear .index bit A) off U)
  pair (.pack pair (.var 1) (.var 1))) pair).isNone

-- The borrowed field survives when its source slot leaves scope.
#guard Id.run do
  let some (s,.ptr 2) := runBit closure (.pi .once .index A bit) | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]
#guard Id.run do
  let some (s,.ptr 0) := runBit (.app closure U) bit | return false
  let [(0,.node _ 0,[])] := s.rows | return false
  return true

def tags (x : Expr) : Option (List Nat) := do
  let (s,.ptr i) ← runBit x pair | none
  let (.pair,fs) ← Pop.get s.rows i | none
  (Model.vals fs).mapM fun (v : Value) => do
    let .ptr j := v | none
    let (.node _ tag,[]) ← Pop.get s.rows j | none
    return tag

#guard tags twiceCall == some [0,0]
#guard tags twiceSplit == some [1,1]
#guard tags twiceCapture == some [0,0]
#guard tags higherReuse == some [0,0]
#guard tags aliasTerm == some [0,1]
#guard tags unused == some [1,1]
#guard tags oneCall == some [1,0]
-- No blind release of app/split just because their top operand is linear.
#guard (runBit oneCall pair).map (fun z => z.1.rows.map Prod.fst) == some [5,4,3,2,0]
#guard modes.all fun m => (Conserve.execute d (pairV m) (pairTy m) 64).isSome
#guard [0,1,2,4,16].all fun n => Id.run do
  let some k := mixedK | return false
  let some (s,.ptr i) := Conserve.execute k (mix n) mixTy 8192 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr j,.ptr 0] := Model.vals fs | return false
  let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
  let some (.node _ 0,[]) := Pop.get s.rows j | return false
  return j != 0 && s.rows.length == 2*n+3
end Arena.Conserve.Tests
