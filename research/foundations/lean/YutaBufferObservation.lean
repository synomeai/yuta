import YutaR1
import K11.H.Buffer

namespace Yuta.BufferObservation
open R1.Ability K11.H.Buffer

-- Fix one implementation and one input. No residual nondeterminism.
def fixed {X : Type} (x : X) : Menu X := fun a => a = (fun y => y = x)

theorem fixedWin {X : Type} (x : X) (g : Pred X) : win (fixed x) g ↔ g x := by
  constructor
  · rintro ⟨a, rfl, h⟩
    exact h _ rfl
  · exact fun h => ⟨_,rfl,fun _ e => e.symm ▸ h⟩

variable {n : Nat} (r : Resolve n) (s : Store n) (x y : Lease n) (v : UInt8)

-- A host that checks the same permission but acknowledges without writing.
def skipWrite := if authorized r s x y then some s else none

theorem indistinguishable {f : Option K7.Value} (hf : Correct f) :
    win (fixed (run f r s x y v).isSome) = win (fixed (skipWrite r s x y).isSome) := by
  rw [contract hf]
  unfold skipWrite
  split <;> rfl

def advanced (t : Option (Store n)) : Prop :=
  ∃ u, t = some u ∧ (u x.key).version = (s x.key).version + 1

theorem distinguish {f : Option K7.Value} (hf : Correct f) (ok : authorized r s x y) :
    win (fixed (run f r s x y v)) (advanced s x) ∧
    ¬win (fixed (skipWrite r s x y)) (advanced s x) ∧
    ¬improves (fixed (run f r s x y v)) (fixed (skipWrite r s x y)) := by
  have yes : win (fixed (run f r s x y v)) (advanced s x) := by
    simp only [fixedWin, contract hf, ok, ↓reduceIte]
    exact ⟨_,rfl,by simp [update]⟩
  have no : ¬win (fixed (skipWrite r s x y)) (advanced s x) := by
    simp [fixedWin,skipWrite,ok,advanced]
  exact ⟨yes,no,fun h => no (h _ yes)⟩

-- A version bump alone still admits writing a different byte.
theorem insufficient (i : Fin n) (hi : x.key = i) (w : UInt8) (ne : w ≠ v) :
    advanced s x (some (update s i w)) ∧ update s i w ≠ update s i v := by
  subst i
  exact ⟨⟨_,rfl,by simp [update]⟩,fun e =>
    ne (by simpa [update] using congrArg (fun u : Store n => (u x.key).head) e)⟩

-- A raw lease may coincide in two independent worlds.
structure Owned (world : Nat) (n : Nat) where
  lease : Lease n

def admitAt {origin : Nat} (world : Nat) (l : Owned origin n) :=
  decide (world = origin) && current r s l.lease

theorem foreign {a b : Nat} (ne : a ≠ b) (l : Owned a n)
    (ok : current r s l.lease) :
    admitAt r s a l = true ∧ admitAt r s b l = false := by
  simp [admitAt,ok,Ne.symm ne]

-- Adding an option preserves every attainable goal, not every deployment.
def choices : Menu Bool := fun a => fixed true a ∨ fixed false a

theorem selectionMatters :
    improves (fixed true) choices ∧
    win choices (· = true) ∧ ¬win (fixed false) (· = true) := by
  refine ⟨?_,⟨_,Or.inl rfl,fun _ h => h⟩,by simp [fixedWin]⟩
  rintro g ⟨a,ha,ok⟩
  exact ⟨a,Or.inl ha,ok⟩

example : current (n := 1) (fun _ => some 0) (fun _ => ⟨0,[],1,true⟩)
    (⟨⟨7,0,1⟩⟩ : Owned 2 1).lease = true ∧
    admitAt (n := 1) (fun _ => some 0) (fun _ => ⟨0,[],1,true⟩) 3
      (⟨⟨7,0,1⟩⟩ : Owned 2 1) = false := by decide

end Yuta.BufferObservation
