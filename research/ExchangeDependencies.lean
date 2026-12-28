import research.CheckerTotalPolicyBoundary
import research.CheckerTotalPreservation

namespace M1.Requirements
variable {I X : Type}

def DiffAt (i : I) (x y : I → X) := ∀ j, j ≠ i → x j = y j
def Essential (p : (I → X) → Prop) (i : I) :=
  ∃ x y, DiffAt i x y ∧ ¬ (p x ↔ p y)
def Determines (p : (I → X) → Prop) (s : I → Prop) :=
  ∀ x y, (∀ i, s i → x i = y i) → (p x ↔ p y)

private theorem patch (p : (I → X) → Prop) (x y : I → X)
    (same : ∀ i, Essential p i → x i = y i)
    (is : List I) (out : ∀ i, i ∉ is → x i = y i) : p x ↔ p y := by
  classical
  induction is generalizing x with
  | nil =>
    have e := funext fun i => out i (by simp)
    rw [e]
  | cons i is ih =>
    let z : I → X := fun j => if j = i then y j else x j
    have l : p x ↔ p z := by
      by_cases h : Essential p i
      · have e : x = z := by
          funext j; by_cases a : j = i
          · subst j; simpa [z] using same i h
          · simp [z,a]
        rw [← e]
      · exact Classical.byContradiction fun bad =>
          h ⟨x,z,fun j a => by simp [z,a],bad⟩
    apply l.trans
    apply ih z
    · intro j h; simp [z,same j h]
    · intro j h
      by_cases e : j = i
      · simp [z,e]
      · simp [z,e,out j (by simp [e,h])]

theorem support_iff (all : List I) (cover : ∀ i, i ∈ all)
    (p : (I → X) → Prop) (s : I → Prop) :
    Determines p s ↔ ∀ i, Essential p i → s i := by
  constructor
  · rintro h i ⟨x,y,k,bad⟩
    exact Classical.byContradiction fun no => bad (h x y fun j e =>
      k j (fun eq => no (eq ▸ e)))
  · intro h x y e
    exact patch p x y (fun i z => e i (h i z)) all (fun i n => (n (cover i)).elim)

-- If only diagonal pairs are legal, either coordinate suffices, but
-- the intersection of these sufficient coordinate sets does not.
def diagonal (f : Bool → Bool) := f true = f false
def onDomain (s : Bool → Prop) :=
  ∀ x y, diagonal x → diagonal y → (∀ i, s i → x i = y i) → x true = y true

theorem noLeast :
    onDomain (fun i => i = true) ∧ onDomain (fun i => i = false) ∧
    ¬ onDomain (fun i => i = true ∧ i = false) := by
  refine ⟨fun _ _ _ _ h => h true rfl,fun _ _ a b h => a.trans ((h false rfl).trans b.symm),?_⟩
  intro h
  exact Bool.false_ne_true (h (fun _ => false) (fun _ => true) rfl rfl
    (fun _ e => (Bool.false_ne_true (e.2.symm.trans e.1)).elim))

#print axioms support_iff
#print axioms noLeast
end M1.Requirements
