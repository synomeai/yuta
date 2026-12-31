import Returning
import BareTests

namespace Arena.Returning.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests Arena.Transfer.Tests Arena.Bare.Tests

def run (x ty : Expr) (depth := 4) := bitD.bind fun k => Returning.execute k x ty 8192 depth
def rows (x : Expr) (depth := 4) :=
  (run x pair depth).map fun (s,v) => (s.next,s.rows.map Prod.fst,v)
def twins := usingBit pair (.pack pair (.var 1) (.var 1))
def closure := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
-- The same β/ι steps that define kernel equality remove the intermediates.
theorem cancelled : (reduce 4 oneCall).val = .pack pair onBit off := by
  have unpack : UK2.subst [U,.lam .once linear bit (invert (.var 0))]
      (.pack pair (.app (.var 1) off) off) =
      .pack pair (.app (.lam .once linear bit (invert (.var 0))) off) off := by
    rw [← UK3.runPlug]
    simp [UK3.plug,pair,bit,off]
  have beta : UK2.subst [off] (invert (.var 0)) = invert off := by
    rw [← UK3.runPlug]
    simp [UK3.plug,invert,bit]
  exact (congrArg (fun q => (reduce 3 q).val) unpack).trans
    (congrArg (fun q => Expr.pack pair (reduce 1 q).val off) beta)
-- Check the resolved, typechecked version too. No hidden closure block.
#guard Id.run do
  let some k := bitD | return false
  let some p := Returning.compile k oneCall pair 4 | return false
  let [.intro a 0 [],.intro b 1 [],.pack m n] := p.entry | return false
  return a == b && m == linear && n == linear && p.blocks.isEmpty

#guard rows oneCall 0 == some (6,[5,4,3,2,0],.ptr 5)
#guard rows oneCall 3 == some (4,[3,2,0],.ptr 3)
#guard rows oneCall 4 == some (3,[2,1,0],.ptr 2)
#guard rows oneCall 16 == rows oneCall 4

-- These two functions have the same type and both read the argument.
-- One returns its pointer, the other observes it and returns a new leaf.
def observe := Expr.lam .once linear bit (invert (.var 0))
def rebuild := Expr.lam .once linear bit
  (.elim "Bit" [[],[]] (.lam .many .index bit bit) [off,onBit] (.var 0))
def ident := Expr.lam .once linear bit (.var 0)
def via (fn : Expr) := usingBit pair
  (.pack pair (.app fn (.var 1)) (.var 1))
def refs (x : Expr) := do
  let (s,.ptr i) ← run x pair | none
  let (.pair,fs) ← Pop.get s.rows i | none
  return Model.vals fs

#guard refs twins == some [.ptr 0,.ptr 0]
#guard refs (via ident) == some [.ptr 0,.ptr 0]
#guard Id.run do
  let some [.ptr l,.ptr 0] := refs (via observe) | return false
  return l != 0
#guard Id.run do
  let some (s,.ptr 2) := run closure (.pi .once .index A bit) | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

def tags (x : Expr) : Option (List Nat) := do
  let (s,.ptr i) ← run x pair | none
  let (.pair,fs) ← Pop.get s.rows i | none
  (Model.vals fs).mapM fun (v : Value) => do
    let .ptr j := v | none
    let (.node _ tag,[]) ← Pop.get s.rows j | none
    return tag

-- Even the data agree. One evaluation preserves pointer identity, the
-- other constructs an equal Bit. Test with and without the reduction cut.
#guard tags (via rebuild) == some [0,0]
#guard [0,4,16].all fun depth => [ident,rebuild].all fun fn => Id.run do
  let some (s,.ptr i) := run (via fn) pair depth | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr a,.ptr b] := Model.vals fs | return false
  let some (.node _ 0,[]) := Pop.get s.rows a | return false
  let some (.node _ 0,[]) := Pop.get s.rows b | return false
  return (a == b) == (fn == ident)

#guard tags oneCall == some [1,0]
#guard tags (via ident) == some [0,0]
#guard tags (via observe) == some [1,0]
#guard tags twiceCall == some [0,0]
#guard tags twiceSplit == some [1,1]
#guard tags twiceCapture == some [0,0]
#guard tags higherReuse == some [0,0]
#guard tags aliasTerm == some [0,1]
#guard tags unused == some [1,1]
#guard modes.all fun m => (Returning.execute d (pairV m) (pairTy m) 64).isSome
#guard (run (.split (.pack (.sigma linear .index bit A) off U)
  pair (.pack pair (.var 1) (.var 1))) pair).isNone
#guard [0,1,2,4,16].all fun n => Id.run do
  let some k := mixedK | return false
  let some (s,.ptr i) := Returning.execute k (mix n) mixTy 8192 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr j,.ptr 0] := Model.vals fs | return false
  let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
  let some (.node _ 0,[]) := Pop.get s.rows j | return false
  return j != 0
-- Same result, different caller frame. Even a linear slot can keep a
-- loan alive. The decision here is a theorem, never a runtime test.
example {a ops s i}
    (ok : Live.Sound ⟨a,[⟨linear,.unit⟩],ops⟩ s) :
    Live.Sound ⟨a,[⟨linear,.unit⟩],ops⟩ (Live.release s i) := by
  apply (Live.releaseIff ok).mpr
  intro vis
  have aux : ∀ {xs j}, Flow.ReadsAt a xs j → ∃ k, Value.ptr k ∈ Model.vals xs := by
    intro xs j seen
    induction seen with
    | root mem => exact ⟨_,mem⟩
    | field _ _ _ ih => exact ih
  obtain ⟨_,mem⟩ := aux vis
  simp [Model.vals] at mem

example {a ops s i} (m : YutaUsage.Grant)
    (ok : Live.Sound ⟨a,[⟨linear,.unit⟩,⟨m,.ptr i⟩],ops⟩ s) :
    ¬Live.Sound ⟨a,[⟨linear,.unit⟩,⟨m,.ptr i⟩],ops⟩ (Live.release s i) := by
  intro bad
  exact (Live.releaseIff ok).mp bad (.root (by simp [Model.vals]))

#print axioms cancelled
end Arena.Returning.Tests
