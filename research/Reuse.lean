import research.Mixed
import research.ConvertSimulation
import research.Capabilities

/-! K1d. Repeating an expression and sharing a result are distinct. -/
namespace Yuta.Mixed
open K1

variable {n : Nat}
def Repeatable (G : Env n) (v : Demand n) :=
  ∀ u, OK G u → ∀ q : D, OK G (fun i => u i + q * v i)

def Free (G : Env n) (v : Demand n) :=
  ∀ i c, (hi (G i)).get c = .many ∨ (v i).get c = 0

theorem room (a x : Q) (h : rank (a + x) ≤ rank a) :
    a = .many ∨ x = 0 := by
  cases a <;> cases x <;> first | decide | contradiction

theorem repeat_iff (G : Env n) (v : Demand n) : Repeatable G v ↔ Free G v := by
  constructor
  · intro rep i c
    have ok := rep (hi ∘ G) ⟨bounds G,fun _ _ => Nat.le_refl _⟩ 1
    have h := ok.2 i c
    simp only [Rig.om,Function.comp_apply] at h
    exact room _ _ h
  · intro free u hu q
    constructor
    · intro i c
      have inc (a b : Q) : rank a ≤ rank (a + b) := by cases a <;> cases b <;> decide
      exact Nat.le_trans (hu.1 i c) (inc _ ((q * v i).get c))
    · intro i c
      change rank ((u i).get c + (q.get c * (v i).get c)) ≤ rank ((hi (G i)).get c)
      rcases free i c with top|zero
      · rw [top]
        cases ((u i).get c + (q.get c * (v i).get c)) <;> decide
      · rw [zero,Rig.mc _ 0,Rig.zm,Rig.ac _ 0,Rig.za]
        exact hu.2 i c

theorem noCapture {G : Env n} {v : Demand n} (p : Repeatable G v)
    (i : Fin n) (lin : G i = .linear ∨ G i = .erased) : v i = 0 := by
  apply Grade.ext
  intro c
  refine ((repeat_iff _ _).mp p i c).resolve_left ?_
  rcases lin with h|h <;> rw [h] <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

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

theorem noSort {A : Expr} (p : H2.Value g A) : ¬ Conv true A (.sort u) := by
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
example : Share [] U ∧ H2.Provider true U ∧ ¬ H2.Value [] U :=
  ⟨⟨_,.refl,.sort _,rfl,rfl⟩,.type,fun p => noSort p (.refl _)⟩

-- Allowed is recoverable from checks on the declaration and its two uses.
def permitsBinder (g : Ctx) (p : Binder) (a : Expr) (u : Universe) :=
  (p.requires ≠ {} → p.phase = .erase ∧ H2.Provider p.requires.value a) ∧
  (p.usage = .unrestricted → Share g a) ∧
  (p.phase = .exist → u ≠ .prop ∧ H2.Value g a)

theorem allowed_iff : H2.Allowed g b A u ↔ permitsBinder g b A u := by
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

theorem provider_iff : H2.Provider r A ↔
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
    apply H2.Provider.move _ e.symm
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
example : H2.Value [] n ∧ ¬ ∃ t, R4.Projected [] n t := by
  refine ⟨.concrete .nat,?_⟩
  rintro ⟨t,q⟩
  cases q

end Yuta.Pilot.ReductionTest
