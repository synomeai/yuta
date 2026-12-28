import research.PrinciplesDeriveLink

namespace Yuta.Four
open UK2 UK3 M1.Total
open Param (Types)
variable {d : Param.Sig} {g h : Ctx} {s r : Sub} {b : Binder} {x t A n : Expr}

theorem dropHead (s : Sub) (x t : Expr) :
    run (OneContext.put s x) (lift 1 t) = run s t := by
  rw [← runShift,runRun]
  congr 1
  funext i
  rw [Function.comp_apply,runVar]
  rfl

/-- Extending a telescope adds exactly one dependent obligation.
The term solving it can depend on the target context. -/
theorem fill_iff :
    Param.Maps d (OneContext.put s x) (b::g) h ↔
      Param.Maps d s g h ∧ Types d h x (run s b.ty) := by
  have next (i : Nat) (a : Expr) :
      run (OneContext.put s x) (lift (i+1+1) a) = run s (lift (i+1) a) := by
    rw [← lift_add,dropHead]
  constructor
  · intro p
    constructor
    · intro i c e
      have j := p (i+1) c (by simpa using e)
      rw [next] at j
      exact j
    · have j := p 0 b rfl
      rw [dropHead] at j
      exact j
  · rintro ⟨m,j⟩ i c e
    cases i with
    | zero => cases e; rw [dropHead]; exact j
    | succ i => rw [next]; exact m i _ (by simpa using e)

/-- A possibly open solution is stable under subsequent fillings. -/
theorem fillLater (ok : Param.Tidy d) {k}
    (a : Param.Maps d s g h) (j : Types d h x (run s b.ty))
    (f : Param.Maps d r h k) :
    Param.Maps d (OneContext.put (run r ∘ s) (run r x)) (b::g) k := by
  refine fill_iff.mpr ⟨compose ok a f,?_⟩
  simpa only [runRun] using Param.substitution ok j f

/-- A result predicate is pulled back through an open computation.
The definition contains only substitution and the reduction relation. -/
def asks (t : Expr) (P : Expr → Prop) (s : Sub) :=
  ∃ n, Normalizes (run s t) n ∧ P n

theorem asks_comp (P : Expr → Prop) :
    asks (run s t) P r ↔ asks t P (run r ∘ s) := by
  simp only [asks,runRun]

theorem asks_nf (p : Normalizes t n) (P : Expr → Prop) :
    asks t P s ↔ asks n P s := by
  have q := p.1.map (run s) (fun h => h.sub fun _ => .same _)
  constructor
  · rintro ⟨y,normal,post⟩
    obtain ⟨z,l,r⟩ := confluence q normal.1
    cases irreducibleFixed normal.2 r
    exact ⟨y,⟨l,normal.2⟩,post⟩
  · rintro ⟨y,h,post⟩
    exact ⟨y,⟨q.trans h.1,h.2⟩,post⟩

theorem exactRequirement (ok : Param.Declared d) (formed : Param.Formed d h)
    (a : Param.Maps d s g h) (c : Param.Maps d r g h) :
    Exchange d g s r ↔ ∀ t A, Types d g t A →
      ∀ P, asks t P s ↔ asks t P r := by
  rw [normalTests ok formed a c]
  constructor
  · intro common t A j P
    obtain ⟨v,l,k⟩ := common t A j
    constructor
    · rintro ⟨w,e,p⟩
      cases normalUnique l e
      exact ⟨v,k,p⟩
    · rintro ⟨w,e,p⟩
      cases normalUnique k e
      exact ⟨v,l,p⟩
  · intro agreed t A j
    obtain ⟨v,l,_⟩ := solutions ok formed j a
    obtain ⟨w,m,eq⟩ := (agreed t A j (fun w => w = v)).mp ⟨v,l,rfl⟩
    cases eq
    exact ⟨v,l,m⟩

/-- A precomputed residual is exact for the actual machine witness,
including the case of a failed postcondition. -/
theorem residualOutput {D is u} (table : OneContext.Tabled D)
    (l : OneContext.Linked D is) (whole : OneContext.Whole l.out.items)
    (free : Free l) (client : OneContext.TermOK D (OneContext.scope is) t A u)
    (norm : Normalizes ((OneContext.scope is).at_ t) n) :
    ∃ σ, Param.Maps D.sig σ (OneContext.scope is).ctx [] ∧
      ∀ P : Expr → Prop, asks n P σ ↔ ∃ y, Output l t A y ∧ P y := by
  obtain ⟨σ,m,link⟩ := cached l whole
  refine ⟨σ,m,?_⟩
  intro P
  constructor
  · rintro ⟨y,p,post⟩
    obtain ⟨z,out⟩ := execute table l whole free client
    cases normalUnique ((link t n norm y).mpr p) out.1
    exact ⟨_,out,post⟩
  · rintro ⟨y,out,post⟩
    exact ⟨_,(link t n norm y).mp out.1,post⟩
end Yuta.Four
