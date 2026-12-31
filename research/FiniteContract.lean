import research.ClientContract
import research.AdmissionPreservation

namespace Yuta.Decision.Requirements

variable {X K : Type}
def FiniteProfiles (p : X → K → Prop) :=
  ∃ xs : List X, ∀ x, ∃ y ∈ xs, p x = p y

def FiniteTests (p : X → K → Prop) :=
  ∃ ks : List K, ∀ x y, (∀ k ∈ ks, p x k ↔ p y k) → p x = p y

private theorem distinguishOne (p : X → K → Prop) (x y : X) :
    ∃ ks : List K, (∀ k ∈ ks, p x k ↔ p y k) → p x = p y := by
  by_cases e : ∀ k, p x k ↔ p y k
  · exact ⟨[],fun _ => funext fun k => propext (e k)⟩
  · obtain ⟨k,h⟩ := Classical.not_forall.mp e
    exact ⟨[k],fun r => (h (r k (by simp))).elim⟩

theorem finiteTestsOfProfiles (p : X → K → Prop) (h : FiniteProfiles p) : FiniteTests p := by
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
    ∃ xs : List X, ∀ x, r x → ∃ y ∈ xs, r y ∧ ∀ k ∈ ks, p x k ↔ p y k := by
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
      · exact iff_of_true t z
      · exact w _ j
    · obtain ⟨y,m,⟨f,z⟩,w⟩ := neg x ⟨e,t⟩
      refine ⟨y,List.mem_append_right _ m,f,?_⟩
      intro a i; rcases List.mem_cons.mp i with rfl|j
      · exact iff_of_false t z
      · exact w _ j

theorem finite_iff (p : X → K → Prop) : FiniteProfiles p ↔ FiniteTests p := by
  refine ⟨finiteTestsOfProfiles p,?_⟩
  rintro ⟨ks,h⟩
  obtain ⟨xs,e⟩ := reps p ks (fun _ => True)
  refine ⟨xs,fun x => ?_⟩
  obtain ⟨y,m,_,a⟩ := e x trivial
  exact ⟨y,m,h x y a⟩

theorem unbounded : ¬ FiniteTests (fun x k : Nat => x = k) := by
  intro h
  obtain ⟨xs,e⟩ := (finite_iff _).mpr h
  have bound : ∃ n : Nat, ∀ y ∈ xs, y < n := by
    clear e
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,z⟩ := ih
      refine ⟨n+x+1,fun y i => ?_⟩
      rcases List.mem_cons.mp i with rfl|j
      · omega
      · have := z y j; omega
  obtain ⟨n,b⟩ := bound
  obtain ⟨y,m,eq⟩ := e n
  have z : n = y := (congrFun eq y).mpr rfl
  have := b y m; omega

#print axioms finite_iff
#print axioms unbounded
end Yuta.Decision.Requirements
