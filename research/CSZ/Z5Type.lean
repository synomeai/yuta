import research.CSZ.Z5Cases
import YutaCore.UsageLaws

namespace Z5Type
open YutaCore YutaUsage
variable {n : Nat} {Γ : Ctx n} {t A : Term n}

-- Enriching the judgment with evidence: the plan is determined, provided it exists.
abbrev Checked (Γ : Ctx n) (t A : Term n) := {p // Accepted Γ t A p}
theorem planUnique (x y : Checked Γ t A) : x = y :=
  Subtype.ext (x.property.unique y.property).2.2

def extra (Γ : Ctx n) (t A : Term n) :=
  ValidCtx Γ ∧ Valid t ∧ Valid A ∧ ∃ p, Uses Γ true t p ∧ Budget Γ p.demand

theorem criterion : Nonempty (Checked Γ t A) ↔ HasType Γ t A ∧ extra Γ t A := by
  constructor
  · rintro ⟨⟨p,h⟩⟩
    exact ⟨h.typed,h.context,h.source,h.expected,p,h.usage,h.budget⟩
  · rintro ⟨h,c,s,e,p,u,b⟩
    exact ⟨⟨p,h,c,s,e,u,b⟩⟩

namespace Pair
open Z1

-- Every synthesized type of a pack is its annotation. Consequently
-- *every* HasType test, including conversion, has the same answer.
theorem changePair {i j k l : Fin 3} {A : Term 3}
    (h : HasType ctx (term i j) A) (base : HasType ctx (term k l) output) :
    HasType ctx (term k l) A := by
  obtain ⟨_,u,e⟩ := h.derives
  obtain ⟨_,v,_⟩ := base.derives
  cases u
  have vv := v
  cases v
  exact ⟨h.context,h.expected,_,vv,e⟩

theorem allTypes (A : Term 3) :
    HasType ctx (term 0 1) A ↔ HasType ctx (term 1 0) A :=
  ⟨fun h => changePair h flipped.typed,fun h => changePair h direct.typed⟩

theorem transfer {i j k l : Fin 3} {A : Term 3}
    (h : Accepted ctx (term i j) A (plan i j))
    (base : Accepted ctx (term k l) output (plan k l)) :
    Accepted ctx (term k l) A (plan k l) :=
  ⟨changePair h.typed base.typed,h.context,base.source,h.expected,base.usage,base.budget⟩

theorem allChecked (A : Term 3) :
    Accepted ctx (term 0 1) A (plan 0 1) ↔ Accepted ctx (term 1 0) A (plan 1 0) :=
  ⟨fun h => transfer h flipped,fun h => transfer h direct⟩

-- No predicate on the whole acceptance profile, even together with demand.
def profile (i j : Fin 3) := ((fun A => Accepted ctx (term i j) A (plan i j)),
  (plan i j).demand)
theorem noClassifier : ¬ ∃ q : ((Term 3 → Prop) × Demand 3) → Prop,
    ∀ i j, KeepsOrder (plan i j) ↔ q (profile i j) := by
  rintro ⟨q,h⟩
  have eq : profile 0 1 = profile 1 0 :=
    Prod.ext (funext fun a => propext (allChecked a)) demandEq
  exact contrast.2 ((h 1 0).mpr (eq ▸ (h 0 1).mp contrast.1))

-- Same typing profile, but the left variable is duplicated.
theorem repeated : HasType ctx (term 0 0) output := by
  have u : Typed ctx output (.univ 0) :=
    .sigma (i := 0) (j := 0) (.var 2) .refl (.var 3) .refl
  have v : Typed ctx (term 0 0) output :=
    .pack u .refl .refl (.var 0) ⟨_,.refl,.refl⟩ (.var 0) ⟨_,.refl,.refl⟩
  exact ⟨direct.typed.context,direct.typed.expected,_,v,_,.refl,.refl⟩

theorem noBudget (A : Term 3) : ¬ Nonempty (Checked ctx (term 0 0) A) := by
  rintro ⟨⟨p,h⟩⟩
  have u : Uses ctx true (term 0 0) (plan 0 0) := .pack .refl .var .var
  have eq := h.usage.agree (Maps.identity _) u
  have b := h.budget
  rw [eq] at b
  exact (by decide : ¬ Fits lin ((plan 0 0).demand 0)) (b 0)

theorem resourceGap :
    (∀ A, HasType ctx (term 0 1) A ↔ HasType ctx (term 0 0) A) ∧
    Nonempty (Checked ctx (term 0 1) output) ∧ ¬ Nonempty (Checked ctx (term 0 0) output) :=
  ⟨fun _ => ⟨fun h => changePair h repeated,fun h => changePair h direct.typed⟩,
    ⟨⟨_,direct⟩⟩,noBudget _⟩
end Pair
end Z5Type

namespace Z5Type
open YutaCore YutaUsage
-- Object-language introduction, not a Lean encoding of arbitrary predicates.
theorem introduce {n : Nat} {Γ : Ctx n} {k : Nat} {b c : Mode}
    {A X Y i p : Term n} {B : Term (n+1)}
    (formed : Typed Γ (.sigma b c A B) (.univ k))
    (impl : Typed Γ i X) (target : Join X A)
    (proof : Typed Γ p Y) (law : Join Y (inst B i)) :
    Typed Γ (.pack (.sigma b c A B) i p) (.sigma b c A B) :=
  .pack formed .refl .refl impl target proof law

-- The type of a proof is tied to the selected implementation.
theorem obligations {n : Nat} {Γ : Ctx n} {S i p T : Term n}
    (h : Typed Γ (.pack S i p) T) :
    T = S ∧ ∃ b c A B, Path S (.sigma b c A B) ∧
      AtType Γ i A ∧ AtType Γ p (inst B i) := by
  cases h with
  | pack _ _ s x a y l => exact ⟨rfl,_,_,_,_,s,⟨_,x,a⟩,⟨_,y,l⟩⟩

#print axioms Pair.resourceGap
#print axioms Pair.noClassifier
end Z5Type

namespace Z5Type
open YutaCore YutaUsage

-- A change of representation: add a new obligation to the *same* accepted candidate.
abbrev Refined {n : Nat} (Γ : Ctx n) (A : Term n) (P : Term n → Prop) :=
  Σ i, {p : Plan n // Accepted Γ i A p ∧ P i}

theorem retains {n : Nat} (Γ : Ctx n) (A : Term n) (P : Term n → Prop) (i : Term n) :
    (∃ x : Refined Γ A P, x.1 = i) ↔ Nonempty (Checked Γ i A) ∧ P i := by
  constructor
  · rintro ⟨⟨j,⟨p,h,q⟩⟩,rfl⟩
    exact ⟨⟨⟨p,h⟩⟩,q⟩
  · rintro ⟨⟨⟨p,h⟩⟩,q⟩
    exact ⟨⟨i,⟨p,h,q⟩⟩,rfl⟩

-- Even with arbitrary evidence, one fixed interpretation of closed syntax
-- cannot name every external predicate on closed syntax.
theorem diagonal (denotes : Term 0 → Term 0 → Prop) :
    ∃ P : Term 0 → Prop, ¬ ∃ a, ∀ t, P t ↔ denotes a t := by
  refine ⟨fun t => ¬ denotes t t,?_⟩
  rintro ⟨a,h⟩
  have no : ¬ denotes a a := fun p => (h a).mpr p p
  exact no ((h a).mp no)

-- In particular, allowing an existentially quantified proof term does
-- not imply completeness for arbitrary external predicates.
theorem evidenceLimit :
    ∃ P : Term 0 → Prop, ¬ ∃ B : Term 1, ∀ i,
      P i ↔ ∃ p r, Accepted .nil p (inst B i) r := by
  -- Index the diagonal by one-hole syntax itself, using closed lambdas.
  let code : Term 1 → Term 0 := fun b => .lam .once .index (.univ 0) b
  let read : Term 0 → Term 1 := fun t => match t with
    | .lam _ _ _ b => b
    | _ => .univ 0
  refine ⟨fun i => ¬ ∃ p r, Accepted .nil p (inst (read i) i) r,?_⟩
  rintro ⟨B,h⟩
  let Q := ∃ p r, Accepted .nil p (inst B (code B)) r
  have e : ¬ Q ↔ Q := h (code B)
  have no : ¬ Q := fun q => e.mpr q q
  exact no (e.mp no)
end Z5Type
