import Std
import Yuta.Kernel_Minimality

/-! A set of observations suffices if agreement there determines the desired
output. For a finite test suite the output is the entire response profile. -/

namespace Yuta.Decision.Dependence
variable {W I V O : Type}
-- W contains only admissible worlds. A key may be a type, law, cost or provider.
def Enough (read : W → I → V) (see : W → O) (keep : I → Prop) :=
  ∀ x y, (∀ i, keep i → read x i = read y i) → see x = see y

def Needed (read : W → I → V) (see : W → O) (i : I) :=
  ∃ x y, (∀ j, j ≠ i → read x j = read y j) ∧ see x ≠ see y

variable (read : W → I → V) (see : W → O) (keep : I → Prop)

theorem hits : Enough read see keep ↔
    ∀ x y, see x ≠ see y → ∃ i, keep i ∧ read x i ≠ read y i := by
  classical
  unfold Enough
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [← Decidable.not_imp_not, Classical.not_forall]
  simp only [Classical.not_imp, ne_eq]

/-- Even on a restricted domain, a single-coordinate witness is exactly
membership in every sufficient support. Their intersection need not suffice. -/
theorem needed_iff (i : I) :
    Needed read see i ↔ Minimality.required (Enough read see) id i := by
  constructor
  · rintro ⟨x,y,agree,ne⟩ s h
    exact Classical.byContradiction fun absent =>
      ne (h x y fun j k => agree j fun e => absent (e ▸ k))
  · intro h
    apply Classical.byContradiction; intro no
    exact h (· ≠ i) (fun x y eq => Classical.byContradiction fun ne =>
      no ⟨x,y,eq,ne⟩) rfl

/-- An intersection is least exactly when it is sufficient, even when
the input domain is constrained and some edits are illegal. -/
theorem leastSupport :
    (∃ s, Minimality.Least (Enough read see) id s) ↔ Enough read see (Needed read see) := by
  constructor
  · rintro ⟨s,h⟩ x y eq
    exact h.1 x y fun i k => eq i ((needed_iff ..).mpr ((h.iff_required i).mp k))
  · exact fun h => ⟨_,(Minimality.least_iff ..).mpr ⟨h,needed_iff read see⟩⟩

end Yuta.Decision.Dependence

namespace Yuta.Decision.Requirements

variable {X K V : Type}
def FiniteProfiles (p : X → K → V) :=
  ∃ xs : List X, ∀ x, ∃ y ∈ xs, p x = p y

open Yuta.Decision.Dependence (Enough)

def FiniteTests (p : X → K → V) :=
  ∃ ks : List K, Enough p p (· ∈ ks)

private theorem distinguishOne (p : X → K → V) (x y : X) :
    ∃ ks : List K, (∀ k ∈ ks, p x k = p y k) → p x = p y := by
  by_cases e : ∀ k, p x k = p y k
  · exact ⟨[],fun _ => funext e⟩
  · obtain ⟨k,h⟩ := Classical.not_forall.mp e
    exact ⟨[k],fun r => (h (r k (by simp))).elim⟩

/-- Finite profiles yield finite tests for any answer type. -/
theorem finiteTestsOfProfiles (p : X → K → V) (h : FiniteProfiles p) : FiniteTests p := by
  obtain ⟨xs,e⟩ := h
  let sep := fun x y => Classical.choose (distinguishOne p x y)
  refine ⟨xs.flatMap fun x => xs.flatMap (sep x),?_⟩
  intro x y agree
  obtain ⟨a,i,u⟩ := e x
  obtain ⟨b,j,v⟩ := e y
  rw [u,v] at agree ⊢
  apply Classical.choose_spec (distinguishOne p a b)
  intro k z; exact agree k (List.mem_flatMap.mpr ⟨a,i,List.mem_flatMap.mpr ⟨b,j,z⟩⟩)

-- Split representatives by one new observation, at most doubling the list.
private theorem reps (p : X → K → Prop) (ks : List K) (r : X → Prop) :
    ∃ xs : List X, ∀ x, r x → ∃ y ∈ xs, r y ∧ ∀ k ∈ ks, p x k = p y k := by
  induction ks generalizing r with
  | nil =>
    by_cases h : ∃ x, r x
    · obtain ⟨a,e⟩ := h; exact ⟨[a],fun _ _ => ⟨a,by simp,e,by simp⟩⟩
    · exact ⟨[],fun x e => (h ⟨x,e⟩).elim⟩
  | cons k ks ih =>
    obtain ⟨ys,pos⟩ := ih (fun x => r x ∧ p x k)
    obtain ⟨zs,neg⟩ := ih (fun x => r x ∧ ¬ p x k)
    refine ⟨ys ++ zs,?_⟩
    intro x e
    by_cases t : p x k
    · obtain ⟨y,m,⟨f,z⟩,w⟩ := pos x ⟨e,t⟩
      refine ⟨y,List.mem_append_left _ m,f,?_⟩
      intro a i; rcases List.mem_cons.mp i with rfl|j
      · exact propext (iff_of_true t z)
      · exact w _ j
    · obtain ⟨y,m,⟨f,z⟩,w⟩ := neg x ⟨e,t⟩
      refine ⟨y,List.mem_append_right _ m,f,?_⟩
      intro a i; rcases List.mem_cons.mp i with rfl|j
      · exact propext (iff_of_false t z)
      · exact w _ j

theorem finite_iff (p : X → K → Prop) : FiniteProfiles p ↔ FiniteTests p := by
  refine ⟨finiteTestsOfProfiles p,?_⟩
  rintro ⟨ks,h⟩
  obtain ⟨xs,e⟩ := reps p ks (fun _ => True)
  refine ⟨xs,fun x => ?_⟩
  obtain ⟨y,m,_,a⟩ := e x trivial
  exact ⟨y,m,h x y a⟩

private theorem infiniteProfiles {p : Nat → K → V} (inj : Function.Injective p) :
    ¬ FiniteProfiles p := by
  rintro ⟨xs,e⟩
  obtain ⟨_,mem,_⟩ := e 0
  let n := xs.max (List.ne_nil_of_mem mem)
  obtain ⟨y,m,eq⟩ := e (n+1)
  have z : n+1 = y := inj eq
  have le : y ≤ n := List.le_max_of_mem m
  omega

/-- Equality queries have Boolean answers and need infinitely many tests. -/
theorem unbounded : ¬ FiniteTests (fun x k : Nat => x = k) :=
  fun h => infiniteProfiles (fun {_ y} eq => (congrFun eq y).mpr rfl) ((finite_iff _).mpr h)

/-- The converse in finite_iff fails for unrestricted answer types:
one query can return the entire natural number. -/
theorem oneQuery :
    let p := fun (n : Nat) (_ : Unit) => n
    FiniteTests p ∧ ¬ FiniteProfiles p :=
  ⟨⟨[()], fun _ _ h => funext fun _ => h () (by simp)⟩,
    infiniteProfiles (fun {_ _} eq => congrFun eq ())⟩

#print axioms finite_iff
#print axioms unbounded
end Yuta.Decision.Requirements
