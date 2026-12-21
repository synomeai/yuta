import K10.BufferDemo

namespace Yuta.K10.Buffer.Tests
open Research.K70.Rights

def src := include_str "../Examples/Buffer/Sample.yuta"
def xs : Vector Nat 3 := #v[10,20,30]
def k := initial
def other : Key := { k with address := k.address + 1 }

#guard (parse.run src).toOption.isSome
#guard (supply 3 [10,20]).toOption.isNone
#guard (step indexed xs (.recover (left k) (right other)) (.lent k xs)).isNone
#guard (step indexed xs (.recover (left k) (left k)) (.lent k xs)).isNone
#guard (step indexed xs (.recover (right k) (left k)) (.lent k xs)).isNone
#guard (step indexed xs (.release (owner k)) (.lent k xs)).isNone
#guard (step indexed xs (.lend (owner k)) (.lent k xs)).isNone
#guard (step indexed xs (.peek (left k) 0) (.lent {k with world := 4} xs)).isNone
#guard (step indexed xs (.peek (left k) 0) (.lent (fresh k) xs)).isNone
#guard (step indexed xs (.peek (left k) 0) (.lent (next k) xs)).isNone
#guard (step indexed xs (.release (owner k)) (.held (next k) xs)).isNone
#guard (step indexed xs (.release (owner (next k))) (.vacant (fresh k))).isNone

-- Reuse the *returned* slot with the same length, different contents and provider.
def again := do
  let (_,s) ← execute indexed xs 0 2 (.vacant k)
  let (ans,.vacant key) ← execute sequential #v[4,5,6] 1 2 s | none
  return (ans,key)
#guard again == some ((5,6),fresh (fresh k))

-- Phase alone would permit this borrowed ticket, even after reallocation.
example (v : Vector Nat n) (i : Fin n) (k : Key) :
    (step indexed v (.peek (left k) i) (.lent k v)).isSome = true ∧
    step indexed v (.peek (left k) i) (.lent (fresh k) v) = none := by
  exact ⟨by simp [step],(noReplay indexed v k i).2.2.2.1⟩

-- Two separate K7 checks agree with the compiled protocol's canonical order.
#guard validReturn true false
#guard !validReturn false true
#guard !validReturn true true
#guard !validReturn false false
end Yuta.K10.Buffer.Tests
