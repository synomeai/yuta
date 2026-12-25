import K2.Capture
import research.Mixed
import research.ConvertSimulation
import research.Capabilities

/-! K1d. Repeating an expression and sharing a result are distinct. -/
namespace Yuta.Mixed
open K1

variable {n : Nat}
example : ¬ Repeatable (fun _ : Fin 1 => .erased) (fun _ => K1b.ghost) := by
  intro p
  have bad : (1 : Q) = 0 := congrArg (fun d : D => d.get 0) (noCapture p 0 (.inr rfl))
  contradiction

end Yuta.Mixed

namespace Yuta.Pilot.ReductionTest
open Examples Sharing RawEq
-- The decision cannot depend only on the free demand bag, even for
-- closed, typed expressions in exactly the same context.
theorem noBagShare : ¬ ∃ allow : Bag → Prop, ∀ t A d, R4.Deriv [] t A d →
    (allow d ↔ Share [] A) := by
  rintro ⟨allow,h⟩
  have a : R4.Deriv [] ident many [] :=
    .lam .nat liveOK .nat (.var .here) (fun _ => rfl)
  have b : R4.Deriv [] (.lam lin n (.var 0)) (.pi .linear lin n n) [] :=
    .lam .nat linOK .nat (.var .here) (by intro he; contradiction)
  have ok := (h _ _ _ a).mpr ⟨_,.refl,.pi .unrestricted live,rfl,rfl⟩
  exact oneShot ((h _ _ _ b).mp ok)

theorem noSort {A : Expr} (p : R4H2.Value g A) : ¬ Conv true A (.sort u) := by
  induction p with
  | concrete c =>
    intro e
    cases c with
    | nat => have := e.keys (K := .name "Nat" 0) (L := .sort _) rfl rfl; contradiction
    | sigma => have := e.keys (K := .sigma _ _) (L := .sort _) rfl rfl; contradiction
    | fn => have := e.keys (K := .pi _ _) (L := .sort _) rfl rfl; contradiction
  | abstractAt a _ =>
    intro e
    cases a with
    | bare => have := e.keys (K := .param _ 0) (L := .sort _) rfl rfl; contradiction
    | family => have := e.keys (K := .param _ 1) (L := .sort _) rfl rfl; contradiction
  | move _ e ih => exact fun q => ih (e.trans q)

-- A family signature may be shareable and classify providers without
-- being a runtime representation for a value of the universe.
example : Share [] U ∧ R4H2.Provider true U ∧ ¬ R4H2.Value [] U :=
  ⟨⟨_,.refl,.sort _,rfl,rfl⟩,.type,fun p => noSort p (.refl _)⟩

-- Allowed is recoverable from checks on the declaration and its two uses.
def permitsBinder (g : Ctx) (p : Binder) (a : Expr) (u : Universe) :=
  (p.requires ≠ {} → p.phase = .erase ∧ R4H2.Provider p.requires.value a) ∧
  (p.usage = .unrestricted → Share g a) ∧
  (p.phase = .exist → u ≠ .prop ∧ R4H2.Value g a)

theorem allowed_iff : R4H2.Allowed g b A u ↔ permitsBinder g b A u := by
  constructor
  · intro q; exact ⟨fun h => q.basic.resolve_left h,q.copy,q.repr⟩
  · rintro ⟨h,c,r⟩
    exact ⟨if e : b.requires = {} then .inl e else .inr (h e),c,r⟩

-- A telescope with an explicit terminal sort needs no new judgment
-- for provider signatures, provided conversion is available.
abbrev Params := List (Usage × Binder × Expr)
def telescope : Params → Universe → Expr
  | [], u => .sort u
  | (k,b,a)::ps, u => .pi k b a (telescope ps u)

theorem provider_iff : R4H2.Provider r A ↔
    ∃ ps u, Conv true A (telescope ps u) ∧ (u = .prop → r = false) := by
  constructor
  · intro p
    induction p with
    | type => exact ⟨[],.type _,.refl _,by intro h; contradiction⟩
    | prop e => exact ⟨[],.prop,.refl _,fun _ => e⟩
    | fn _ ih =>
      obtain ⟨ps,u,q,h⟩ := ih
      exact ⟨(_,_,_)::ps,u,.pi (.refl _) q,h⟩
    | move _ e ih =>
      obtain ⟨ps,u,q,h⟩ := ih
      exact ⟨ps,u,e.symm.trans q,h⟩
  · rintro ⟨ps,u,e,h⟩
    apply R4H2.Provider.move _ e.symm
    clear e
    induction ps with
    | nil =>
      cases u with
      | prop => exact .prop (h rfl)
      | type => exact .type
    | cons v _ ih =>
      rcases v with ⟨k,b,a⟩
      exact .fn ih

-- Projecting the *type expression* is not a representation test for
-- its inhabitants. This says nothing against a semantic value model.
example : R4H2.Value [] n ∧ ¬ ∃ t, R4.Projected [] n t := by
  refine ⟨.concrete .nat,?_⟩
  rintro ⟨t,q⟩
  cases q

end Yuta.Pilot.ReductionTest
