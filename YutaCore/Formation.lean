import YutaCore.Preservation

/-! Public type-layer judgments. Raw Typed can read any scoped telescope.
HasType requires a well-formed telescope and a well-formed expected type,
even when the latter happens to reduce to a type. -/
namespace YutaCore
open YutaUsage

def IsType (Γ : Ctx n) (A : Term n) := ∃ i, AtType Γ A (.univ i)

inductive WellFormed : {n : Nat} → Ctx n → Prop where
  | nil : WellFormed .nil
  | bind : WellFormed Γ → IsType Γ A → WellFormed (.bind Γ b A)

structure HasType (Γ : Ctx n) (t A : Term n) : Prop where
  context : WellFormed Γ
  expected : IsType Γ A
  derives : AtType Γ t A

variable {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {σ : Sub n m} {t u A B : Term n}

theorem IsType.formed (h : IsType Γ A) :
    ∃ i T, Typed Γ A T ∧ Path T (.univ i) := by
  obtain ⟨i,t,a,b⟩ := h
  exact ⟨i,t,a,b.universe .refl⟩

theorem IsType.substitute (h : IsType Γ A) (s : Maps Γ Δ σ) :
    IsType Δ (sub σ A) := by
  obtain ⟨i,a⟩ := h
  exact ⟨i,a.substitute s⟩

theorem IsType.weakened (h : IsType Γ A) (b : Mode) (B : Term n) :
    IsType (.bind Γ b B) (wk A) := by
  obtain ⟨i,_,a,p⟩ := h.formed
  exact ⟨i,_,a.rename (weaken _ _ _),(p.rename Fin.succ).join⟩

theorem IsType.preserve (h : IsType Γ A) (p : Path A B) : IsType Γ B := by
  obtain ⟨i,_,a,q⟩ := h
  exact ⟨i,(a.preserve p).convert q⟩

theorem WellFormed.lookupType (g : WellFormed Γ) (i : Fin n) :
    IsType Γ (lookup Γ i) := by
  induction g with
  | nil => exact Fin.elim0 i
  | bind _ h ih =>
    cases i using Fin.cases with
    | zero => exact h.weakened _ _
    | succ j => exact (ih j).weakened _ _

-- Regularity of synthesized types. In application the codomain becomes
-- available only after reduction of the synthesized function type.
theorem Typed.regular (h : Typed Γ t A) (g : WellFormed Γ) : IsType Γ A := by
  induction h with
  | univ | pi | sigma => exact ⟨_,_,.univ,Path.refl.join⟩
  | var i => exact g.lookupType i
  | lam a p _ _ ih =>
    obtain ⟨_,_,b,q⟩ := (ih (.bind g ⟨_,_,a,p.join⟩)).formed
    exact ⟨_,_,.pi a p b q,Path.refl.join⟩
  | app _ head x e ih _ =>
    obtain ⟨_,_,b,_⟩ := ((ih g).preserve head).formed
    cases b with
    | pi _ _ cod q =>
      exact IsType.substitute ⟨_,_,cod,q.join⟩ (oneMap ⟨_,x,e⟩)
  | pack a p _ _ _ _ _ => exact ⟨_,_,a,p.join⟩
  | split pair p motive q _ _ =>
    exact IsType.substitute ⟨_,_,motive,q.join⟩ (oneMap ⟨_,pair,p.join⟩)

theorem Typed.inContext (h : Typed Γ t A) (g : WellFormed Γ) : HasType Γ t A :=
  ⟨g,h.regular g,_,h,Path.refl.join⟩

theorem HasType.variable (g : WellFormed Γ) (i : Fin n) : HasType Γ (.var i) (lookup Γ i) :=
  (Typed.var i).inContext g

theorem HasType.convert (h : HasType Γ t A) (b : IsType Γ B) (e : Join A B) :
    HasType Γ t B := ⟨h.context,b,h.derives.convert e⟩

theorem HasType.unique (h : HasType Γ t A) (k : HasType Γ t B) : Join A B := by
  obtain ⟨_,a,p⟩ := h.derives
  obtain ⟨_,b,q⟩ := k.derives
  exact (p.flip.trans (YutaCore.unique a b)).trans q

theorem HasType.preserve (h : HasType Γ t A) (p : Path t u) : HasType Γ u A := by
  obtain ⟨_,a,q⟩ := h.derives
  exact ⟨h.context,h.expected,(a.preserve p).convert q⟩

/-- Only the typed layer of substitution. No contraction or erasure grant. -/
structure TypedSub (Γ : Ctx n) (Δ : Ctx m) (σ : Sub n m) : Prop where
  source : WellFormed Γ
  target : WellFormed Δ
  images : Maps Γ Δ σ

theorem TypedSub.identity (g : WellFormed Γ) : TypedSub Γ Γ Term.var :=
  ⟨g,g,Maps.identity Γ⟩

theorem TypedSub.compose {Ξ : Ctx k} {τ : Sub m k}
    (s : TypedSub Γ Δ σ) (r : TypedSub Δ Ξ τ) :
    TypedSub Γ Ξ (sub τ ∘ σ) :=
  ⟨s.source,r.target,s.images.compose r.images⟩

theorem HasType.substitute (h : HasType Γ t A) (s : TypedSub Γ Δ σ) :
    HasType Δ (sub σ t) (sub σ A) :=
  ⟨s.target,h.expected.substitute s.images,h.derives.substitute s.images⟩

theorem TypedSub.image (s : TypedSub Γ Δ σ) (i : Fin n) :
    HasType Δ (σ i) (sub σ (lookup Γ i)) :=
  ⟨s.target,(s.source.lookupType i).substitute s.images,s.images i⟩

/-- Context conversion keeps binding contracts, even though a type-only
substitution by itself would not check them. -/
structure ContextEq (Γ Ξ : Ctx n) : Prop where
  left : WellFormed Γ
  right : WellFormed Ξ
  modesEq : ∀ i, modes Γ i = modes Ξ i
  typesEq : ∀ i, Join (lookup Γ i) (lookup Ξ i)

namespace ContextEq
variable {Ξ Θ : Ctx n}

theorem refl (g : WellFormed Γ) : ContextEq Γ Γ :=
  ⟨g,g,fun _ => rfl,fun _ => Path.refl.join⟩

theorem symm (e : ContextEq Γ Ξ) : ContextEq Ξ Γ :=
  ⟨e.right,e.left,fun i => (e.modesEq i).symm,fun i => (e.typesEq i).flip⟩

theorem trans (e : ContextEq Γ Ξ) (f : ContextEq Ξ Θ) : ContextEq Γ Θ :=
  ⟨e.left,f.right,fun i => (e.modesEq i).trans (f.modesEq i),
    fun i => (e.typesEq i).trans (f.typesEq i)⟩

theorem bind (e : ContextEq Γ Ξ) (b : Mode) (a : IsType Γ A)
    (c : IsType Ξ B) (eq : Join A B) :
    ContextEq (.bind Γ b A) (.bind Ξ b B) := by
  refine ⟨.bind e.left a,.bind e.right c,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact e.modesEq j
  · intro i
    cases i using Fin.cases with
    | zero => exact eq.rename Fin.succ
    | succ j => exact (e.typesEq j).rename Fin.succ

theorem transport (e : ContextEq Γ Ξ) (h : HasType Γ t A) : HasType Ξ t A := by
  have s : TypedSub Γ Ξ Term.var := by
    refine ⟨e.left,e.right,?_⟩
    intro i
    rw [sub_id]
    exact ⟨_,.var _,(e.typesEq i).flip⟩
  simpa only [sub_id] using h.substitute s

end ContextEq
end YutaCore
