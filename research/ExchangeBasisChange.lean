import research.ExchangeRecipient

/- B4.5. A claim about a behavior, a proof object and a cached result
   refer to three distinct relations. -/
namespace BasisChange
open RecipientBasis
variable {X Y : Type} {a b c : Contract X Y}

def Allows (a : Contract X Y) (x : X) (y : Y) :=
  a.env x → a.guarantee x y

def Entails (a b : Contract X Y) :=
  ∀ x y, Allows a x y → Allows b x y

theorem reuseIff :
    (∀ r, Meets a r → Meets b r) ↔ Entails a b := by
  rw [allProviders]
  exact ⟨fun h x y ha hb => h x y hb ha, fun h x y hb ha => h x y ha hb⟩

theorem trans (ab : Entails a b) (bc : Entails b c) : Entails a c :=
  fun x y => (bc x y) ∘ (ab x y)

-- Implication must also cover each destination law on the destination inputs.
theorem split {I : Type} (claims : I → X → Y → Prop)
    (laws : ∀ x y, b.guarantee x y ↔ ∀ i, claims i x y) :
    Entails a b ↔ ∀ i x y, Allows a x y → b.env x → claims i x y := by
  constructor
  · exact fun h i x y ha hb => (laws x y).mp (h x y ha hb) i
  · exact fun h x y ha hb => (laws x y).mpr (fun i => h i x y ha hb)

-- Same source text can be linked to a different operation. Reusing a
-- semantic result requires an additional relation between the two runs.
theorem relink {old new : X → Y → Prop}
    (ok : Meets a old) (ab : Entails a b)
    (sim : ∀ x y, b.env x → new x y → old x y) : Meets b new :=
  fun x y h hb => reuseIff.mpr ab old ok x y (sim x y hb h) hb

-- For total deterministic functions, a baseline witness rules out
-- vacuity. Modify only the input exposing a counterexample.
theorem totalIff (f : X → Y) (ok : ∀ x, Allows a x (f x)) :
    (∀ g : X → Y, (∀ x, Allows a x (g x)) → ∀ x, Allows b x (g x)) ↔ Entails a b := by
  classical
  constructor
  · intro h x y legal
    let g := fun z => if z = x then y else f z
    have hg : ∀ z, Allows a z (g z) := by
      intro z
      by_cases e : z = x
      · subst z; simpa [g] using legal
      · simpa [g,e] using ok z
    simpa [g] using h g hg x
  · exact fun h g hg x => h x _ (hg x)

-- A certificate accepted for one implementation can be rejected after
-- changing a proof format even if exactly the same behaviors are accepted.
variable {A P : Type}
def Can (check : A → P → Prop) (v : A) := ∃ p, check v p

theorem replayIff (old new : A → P → Prop) :
    (∀ v p, old v p ↔ new v p) ↔ old = new := by
  constructor
  · intro h; funext v p; exact propext (h v p)
  · rintro rfl _ _; exact Iff.rfl

theorem sameImplementations :
    let old := fun v p : Bool => v = p
    let new := fun v p : Bool => v = !p
    (∀ v, Can old v ↔ Can new v) ∧ ¬ (∀ v p, old v p → new v p) := by
  unfold Can
  decide

-- Even equal contracts do not imply that the same program text denotes
-- a correct run under arbitrary relinking.
example : Entails original original ∧ Meets original Eq ∧ ¬ Meets original alwaysFalse := by
  refine ⟨fun _ _ h => h, fun _ _ h _ => h, ?_⟩
  exact fun h => Bool.false_ne_true (h true false rfl trivial).symm
end BasisChange
