import research.ContractSwap

/-! Boundary probes. Closed, reusable propositions only. No inference of
linearity or state validity from logical implication. -/
namespace Yuta.K2.Tests.Evolution
open Conv.ContractClient Conv.ContractSwap

section Assumptions
variable {E OldNeeds NewNeeds OldGives NewGives Goal : Prop}

-- Close precisely the assumptions used by this client. E is the residual
-- external assumption, not a proposition established by this theorem.
theorem compose (supply : E → NewNeeds) (provider : NewNeeds → NewGives)
    (bridge : NewGives → OldGives) (client : OldGives → Goal) : E → Goal :=
  fun e => client (bridge (provider (supply e)))

-- If all old environments must be supported, the old precondition suffices.
theorem upgradeContract (needs : OldNeeds → NewNeeds)
    (provider : NewNeeds → NewGives) (gives : NewGives → OldGives) :
    OldNeeds → OldGives := compose needs provider gives id

-- A graph where every requirement has a matching conditional offer
-- can still establish nothing without an external premise.
theorem circular : ¬ (∀ P Q : Prop, (P → Q) → (Q → P) → P) :=
  fun close => close False False id id

end Assumptions

-- The product identifies which formats may still occur. The old
-- implementations need not be linked at runtime.
variable {A W I J : Type} {r : Registry A W I J} {k : I} {j : J}

def Reads (r : Registry A W I J) (live : I → Prop) (j : J) :=
  ∀ i, live i → RoundTrip (r.write i) (r.read j)

theorem retainedExactly (next : Bound r k j) (live : I → Prop) :
    (∀ i, live i → ∀ x, (next.run (r.write i x)).map (r.read j) = some x) ↔
    Reads r live j := by
  constructor
  · intro h i hi x
    exact Option.some.inj ((next.preserves _).symm.trans (h i hi x))
  · intro h i hi x
    rw [next.preserves,h i hi x]

-- Sequential rewrite really does compose if the intermediate result
-- is the input to the next migration.
theorem staged {i m : I} {l : J} (mid : Bound r m l) (next : Bound r k j)
    (first : RoundTrip (r.write i) (r.read l))
    (second : RoundTrip (r.write m) (r.read j)) (x : A) :
    ((mid.run (r.write i x)).bind next.run).map (r.read j) = some x := by
  unfold Bound.run
  rw [rewriteBehavior,first,Option.bind_some]
  exact upgrade ⟨second⟩ next x

inductive Version where | v0 | v1 | v2

-- v2 now misreads tag v0. Every adjacent upgrade still works.
def demo : Registry Bool (Version × Bool) Version Version where
  write v x := (v,x)
  read
    | .v2, (.v0,x) => !x
    | _, (_,x) => x

def initial : Bound demo .v0 .v0 := ⟨fun _ => rfl⟩
def middle : Bound demo .v1 .v1 := ⟨fun _ => rfl⟩
def last : Bound demo .v2 .v2 := ⟨fun _ => rfl⟩

theorem adjacent01 : RoundTrip (demo.write .v0) (demo.read .v1) := fun _ => rfl
theorem adjacent12 : RoundTrip (demo.write .v1) (demo.read .v2) := fun _ => rfl

theorem skipped (x : Bool) :
    (last.run (demo.write .v0 x)).map (demo.read .v2) = some (!x) := by
  rw [last.preserves]
  rfl

example (x : Bool) :
    ((middle.run (demo.write .v0 x)).bind last.run).map (demo.read .v2) = some x :=
  staged middle last adjacent01 adjacent12 x

example : ¬ Reads demo (fun _ => True) .v2 := by
  intro h
  have bad := h .v0 trivial false
  contradiction

end Yuta.K2.Tests.Evolution
