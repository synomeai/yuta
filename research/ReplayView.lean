import research.DiscoverView

/-! The observation learner of `DiscoverView` on a finite set of states. -/
namespace ReplayView
open DiscoverView

def certified {n m : Nat} (step : Fin m → Fin n → Fin n) (goal : Fin n → Bool) :
    Option {ts // Exact step goal ts} :=
  let xs := List.finRange n
  let ops := List.finRange m
  let k := (remaining step goal xs [[]]).length + 1
  match h : learn step goal xs ops k [[]] with
  | none => none
  | some ts => some ⟨ts,correct step goal (fun x => by simp [xs])
      (fun a => by simp [ops]) (by simp) h⟩

-- A goal tested for all outputs is preserved if two images
-- have the same set of signatures. No restriction on continuation length.
theorem images {A Op : Type} {step : Op → A → A} {goal : A → Bool} {ts}
    (ok : Exact step goal ts) (xs ys : List A)
    (cover : ∀ y ∈ ys, ∃ x ∈ xs, Same step goal ts x y)
    (w : List Op) (h : ∀ x ∈ xs, goal (run step w x) = true) :
    ∀ y ∈ ys, goal (run step w y) = true := by
  intro y hy
  obtain ⟨x,hx,e⟩ := cover y hy
  exact ((ok x y).mp e w).symm.trans (h x hx)

-- Generic justification of the search quotient. A fixed continuation
-- observes only the current value. A predicate on the original AND final
-- values would not satisfy this premise.
def imageOf {A B : Type} (f : A → B) (y : B) := ∃ x, f x = y

theorem sameContinuations {A B C : Type} (f g : A → B)
    (h : ∀ y, imageOf f y ↔ imageOf g y) (k : B → C) (goal : C → Prop) :
    (∀ x, goal (k (f x))) ↔ (∀ x, goal (k (g x))) := by
  constructor
  · intro ok x
    obtain ⟨a,e⟩ := (h (g x)).mpr ⟨x,rfl⟩
    rw [← e]
    exact ok a
  · intro ok x
    obtain ⟨a,e⟩ := (h (f x)).mp ⟨x,rfl⟩
    rw [← e]
    exact ok a

-- Input-sensitive invariants can be factored out when every rule
-- preserves the same observation, such as the multiset of elements.
theorem preserveChain {A B : Type} (obs : A → B) (rules : List (A → A))
    (localLaw : ∀ f ∈ rules, ∀ x, obs (f x) = obs x) (x : A) :
    obs (rules.foldl (fun a f => f a) x) = obs x := by
  induction rules generalizing x with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldl_cons,ih (fun g hg => localLaw g (List.mem_cons_of_mem _ hg))]
    exact localLaw f (by simp) x

theorem imageInsufficient :
    (∀ y, imageOf (id : Bool → Bool) y ↔ imageOf Bool.not y) ∧
    ¬ (∀ x : Bool, (!x) = x) := by
  constructor
  · intro y
    exact ⟨fun _ => ⟨!y,by simp⟩,fun _ => ⟨y,rfl⟩⟩
  · intro h
    have := h true
    contradiction

end ReplayView
