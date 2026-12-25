namespace B61.Observation
variable {X Y : Type}

-- Exactly when forgetting details can retain a requested guarantee on
-- realizable runs. The factoring predicate need not be decidable.
def Stable (seen : X → Y) (req : X → Prop) :=
  ∀ a b, seen a = seen b → (req a ↔ req b)

theorem factors (seen : X → Y) (req : X → Prop) :
    Stable seen req ↔ ∃ law : Y → Prop, ∀ x, req x ↔ law (seen x) := by
  constructor
  · intro ok
    refine ⟨fun y => ∃ x, seen x = y ∧ req x, fun x => ⟨fun hx => ⟨x,rfl,hx⟩,?_⟩⟩
    rintro ⟨z,h,hz⟩
    exact (ok z x h).mp hz
  · rintro ⟨law,h⟩ a b same
    rw [h a,h b,same]

structure Run where
  value : Nat
  whole : Bool
  before : Nat
  after : Nat
  allocations : Nat

theorem identityHidden : ¬ Stable (fun r : Run => (r.value,r.whole))
    (fun r => r.before = r.after) := by
  intro h
  exact Nat.zero_ne_one ((h ⟨7,true,0,0,0⟩ ⟨7,true,0,1,1⟩ rfl).mp rfl)

theorem costHidden : ¬ Stable (fun r : Run => (r.value,r.whole,r.before,r.after))
    (fun r => r.allocations = 0) := by
  intro h
  exact Nat.one_ne_zero ((h ⟨7,true,0,0,0⟩ ⟨7,true,0,0,1⟩ rfl).mp rfl)

end B61.Observation
