import research.Four.Link

namespace Yuta.Four
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total
open Yuta.Typing (Types)
variable {d : Yuta.Typing.Sig} {g h : Ctx} {s r : Sub} {b : Binder} {x t A n : Expr}

/-- A possibly open solution is stable under subsequent fillings. -/
theorem fillLater (ok : Yuta.Typing.Tidy d) {k}
    (a : Yuta.Typing.Maps d s g h) (j : Types d h x (run s b.ty))
    (f : Yuta.Typing.Maps d r h k) :
    Yuta.Typing.Maps d (Yuta.Metatheory.Sub.put (run r ∘ s) (run r x)) (b::g) k := by
  refine Yuta.Metatheory.ContextMap.snoc (Yuta.Typing.Maps.comp ok a f) ?_
  simpa only [runRun] using Yuta.Typing.substitution ok j f

/-- A result predicate is pulled back through an open computation.
The definition contains only substitution and the reduction relation. -/
def asks (t : Expr) (P : Expr → Prop) (s : Sub) :=
  ∃ n, Normalizes (run s t) n ∧ P n

theorem asks_comp (P : Expr → Prop) :
    asks (run s t) P r ↔ asks t P (run r ∘ s) := by
  simp only [asks,runRun]

theorem asks_nf (p : Normalizes t n) (P : Expr → Prop) :
    asks t P s ↔ asks n P s := by
  simp only [asks,normalizes_iff (p.1.join.runBoth s)]

theorem exactRequirement (ok : Yuta.Typing.Declared d) (formed : Yuta.Typing.Formed d h)
    (a : Yuta.Typing.Maps d s g h) :
    Exchange d g s r ↔ ∀ t A, Types d g t A →
      ∀ P, asks t P s ↔ asks t P r := by
  rw [normalTests ok formed a]
  constructor
  · intro common t A j P
    obtain ⟨v,l,k⟩ := common t A j
    have joined : Join (run s t) (run r t) := ⟨v,l.1,k.1⟩
    simp only [asks,normalizes_iff joined]
  · intro agreed t A j
    obtain ⟨v,l,_⟩ := solutions ok formed j a
    obtain ⟨w,m,eq⟩ := (agreed t A j (fun w => w = v)).mp ⟨v,l,rfl⟩
    cases eq
    exact ⟨v,l,m⟩

/-- A precomputed residual is exact for the actual machine witness,
including the case of a failed postcondition. -/
theorem residualOutput {D is u} (table : Yuta.Admission.Tabled D)
    (l : Yuta.Admission.Linked D is) (whole : Yuta.Admission.Whole l.out.items)
    (free : Free l) (client : Yuta.Admission.TermOK D (Yuta.Admission.scope is) t A u)
    (norm : Normalizes ((Yuta.Admission.scope is).at_ t) n) :
    ∃ σ, Yuta.Typing.Maps D.sig σ (Yuta.Admission.scope is).ctx [] ∧
      ∀ P : Expr → Prop, asks n P σ ↔ ∃ y, Output l t A y ∧ P y := by
  obtain ⟨σ,m,link⟩ := cached l whole
  obtain ⟨_,out⟩ := execute table l whole free client
  refine ⟨σ,m,fun P => ?_⟩
  unfold asks
  apply exists_congr
  intro y
  rw [← link t n norm y]
  exact and_congr_left' ⟨fun h => normalUnique out.1 h ▸ out,fun h => h.1⟩
end Yuta.Four
