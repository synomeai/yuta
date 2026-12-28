import research.PrinciplesDeriveSurface
import research.PrinciplesDeriveReuse
namespace Yuta.Four
open UK2 UK3 Surface
open OneContext (Linked TermOK scope Whole)

private theorem fold {X : Type} (f : Kernel → X → Kernel)
    (step : ∀ k x, bareKernel (f k x) = bareKernel k) (xs : List X) (k : Kernel) :
    bareKernel (xs.foldl f k) = bareKernel k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => exact (ih (f k x)).trans (step k x)

variable {base part out : Kernel} {fills : List (Option String)}
  {rename : String → String} {act : Expr → Expr}

/-- Keep the exact family union and link used, not a fresh search. -/
def Actual (base part : Kernel) (fills : List (Option String))
    (u : OneContext.Union part.fams base.fams) (l : Linked u.fams part.module.items) :=
  OneContext.union base.log part.log = some u ∧
  OneContext.linkAll u.log.tabled.table.2
    (base.module.larger u.right base.log.tabled.table.1.known u.log.tabled.table.1.tidy)
    part.module.items (part.module.built.grow u.left part.log.tabled.table.1.known u.log.tabled.table.1.tidy)
    (fills.map fun k => k.bind (base.level.get? ·)) = some l

theorem trace (made : base.link part fills rename act = some out) :
    ∃ u l, Actual base part fills u l ∧ bareKernel out = (u.fams,l.out.items) := by
  unfold Kernel.link at made
  obtain ⟨u,un,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨l,li,made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  refine ⟨u,l,⟨un,li⟩,?_⟩
  apply fold
  rintro k ⟨name,i⟩
  dsimp only
  split <;> rfl

/-- Every successful Surface kernel link has one term transport test
shared by all clients. The theorem concerns translated slots. In particular
it does not assert that a caller supplied the right public renaming. -/
theorem tracedClients (made : base.link part fills rename act = some out) :
    ∃ u l, Actual base part fills u l ∧ bareKernel out = (u.fams,l.out.items) ∧
    ∀ t A v, TermOK part.fams (scope part.module.items) t A v →
      (scan l = true ↔ Transported l t A v) ∧
      (scan l = true → Whole out.module.items → ∃ n, Output l t A n) := by
  obtain ⟨u,l,actual,eq⟩ := trace made
  refine ⟨u,l,actual,eq,?_⟩
  intro t A v j
  have client := j.grow u.left part.log.tabled.table.1.known u.log.tabled.table.1.tidy
  refine ⟨(scan_iff l).trans (free_iff u.log.tabled.table.2.ready l client),?_⟩
  intro yes complete
  have e : out.module.items = l.out.items := congrArg Prod.snd eq
  exact execute u.log.tabled l (e ▸ complete) ((scan_iff l).mp yes) client
end Yuta.Four
