import research.UK1.Foundation
namespace UK1
open YutaCore YutaUsage ModuleBoundary

-- A linear slot of Type 1. Type 0 supplies a closed witness.
-- No real-world authority is inferred from this toy slot.
def slot (b : Mode) : Interface where
  n := 1
  ctx := .bind .nil b (.univ 1)
  formed := .bind .nil ⟨2,_,.univ,_,.refl,.refl⟩
  valid := .bind .nil trivial (by
    cases b with
    | index => trivial
    | pass => exact fun _ => ⟨_,.refl,rfl⟩)

def one := slot (.pass .linear)

def closed : Closed one where
  term := fun _ => .univ 0
  plan := fun _ => .missing
  typed := ⟨one.formed,.nil,by
    intro i
    change Fin 1 at i
    have e : i = 0 := by omega
    subst i
    exact ⟨_,.univ,_,.refl,.refl⟩⟩
  valid := fun _ => trivial
  safe := fun _ _ i => Fin.elim0 i
  supply := fun _ _ => .univ

theorem noDrop (x : Component one ModuleBoundary.empty) : False := by
  have b := no_hidden_obligation x (fun i => Fin.elim0 i)
  exact (by decide : ¬ Fits (.pass .linear) 0) (b (0 : Fin 1))

-- A representable open input cannot always be replaced by its list of
-- closed instances, even when that list is inhabited.
def anyClosed : Closed one → Prop := fun _ => True
theorem separation :
    Stable (least anyClosed) ∧ Stable (greatest anyClosed) ∧
    least anyClosed ModuleBoundary.empty = greatest anyClosed ModuleBoundary.empty ∧
    least anyClosed ModuleBoundary.empty closed ∧
    ¬ least anyClosed one (ident one) ∧ greatest anyClosed one (ident one) := by
  have ⟨a,b⟩ := closedAgreement anyClosed
  refine ⟨leastStable _,greatestStable _,a.trans b.symm,?_,?_,fun _ => trivial⟩
  · rw [a]; trivial
  · rintro ⟨_,u,_,_⟩; exact noDrop u

-- On the restricted domain the unique projection to the empty
-- interface is natural. It cannot extend to a substitution on all inputs.
def Restricted (X : Interface) (x : Component X one) := least anyClosed X x
theorem restrictedOnly :
    (∃ f : ∀ X x, Restricted X x → Component X ModuleBoundary.empty,
      ∀ X Y (u : Component Y X) x (h : Restricted X x),
        f Y (chain u x) (leastStable anyClosed X Y u x h) = chain u (f X x h)) ∧
    ¬ Nonempty (Component one ModuleBoundary.empty) := by
  constructor
  · have existsDrop : ∀ X x, Restricted X x → Nonempty (Component X ModuleBoundary.empty) := by
      rintro X x ⟨_,u,_,_⟩; exact ⟨u⟩
    refine ⟨fun X x h => Classical.choice (existsDrop X x h),?_⟩
    intro X Y u x h
    apply same <;> funext i <;> exact Fin.elim0 i
  · rintro ⟨u⟩; exact noDrop u

-- No substitution may silently promote a single linear source into an
-- independently discardable declaration, even with a different image.
theorem noReusable (f : Component one (slot (.pass .reuse))) : False := by
  have b := no_hidden_obligation f
    (by intro i; change Fin 1 at i; have e : i = 0 := by omega
        subst i
        exact (by decide : Fits (.pass .reuse) 0))
  exact (by decide : ¬ Fits (.pass .linear) 0) (b (0 : Fin 1))

-- Two closed operations can both have independent instances and still
-- not admit a shared implementation. The witness cannot be hidden early.
theorem privateFirst :
    ((∃ b : Bool, b = true) ∧ (∃ b : Bool, b = false)) ∧
    ¬ ∃ b : Bool, b = true ∧ b = false := by decide

end UK1

namespace UK1
open YutaCore YutaUsage ModuleBoundary

def another : Closed one where
  term := fun _ => .pi .once .index (.univ 0) (.univ 0)
  plan := fun _ => .missing
  typed := ⟨one.formed,.nil,by
    intro i
    change Fin 1 at i
    have e : i = 0 := by omega
    subst i
    exact ⟨_,.pi .univ .refl .univ .refl,_,.refl,.refl⟩⟩
  valid := fun _ => ⟨trivial,trivial,trivial⟩
  safe := fun _ _ i => Fin.elim0 i
  supply := fun _ _ => .pi

theorem distinct : closed ≠ another := by
  intro e
  have h := congrArg (fun c : Closed one => c.term (0 : Fin 1)) e
  change Term.univ 0 = Term.pi .once .index (.univ 0) (.univ 0) at h
  contradiction

-- Any single generic solution of the smallest extension must itself
-- come from a closed one. All its closed instances would then coincide.
theorem noSinglePresentation (U : Interface) :
    ¬ Nonempty (Presentation (least anyClosed) U) := by
  rintro ⟨p⟩
  obtain ⟨c,u,_,e⟩ := p.legal
  have constant (z : Closed one) : z = c := by
    obtain ⟨v,hv⟩ := p.covers ModuleBoundary.empty z
      ⟨z,ident _,trivial,left_id _⟩
    rw [← hv,← e,← associative,emptyEnd (chain v u),left_id]
  exact distinct ((constant closed).trans (constant another).symm)

-- Stable requirements are exactly unions of these principal families.
theorem generated {A : Interface} (R : Rule A) :
    Stable R ↔ ∀ X (x : Component X A), R X x ↔
      ∃ (U : Interface) (g : Component U A), R U g ∧ ∃ v : Component X U, chain v g = x := by
  constructor
  · intro h X x
    constructor
    · exact fun hx => ⟨X,x,hx,ident X,left_id _⟩
    · rintro ⟨U,g,hg,v,rfl⟩
      exact h U X v g hg
  · intro h X Y v x hx
    exact (h _ _).mpr ⟨X,x,hx,v,rfl⟩
end UK1
