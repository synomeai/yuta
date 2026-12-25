import YutaLink.Component
import YutaCheck.Family

namespace ModuleBoundary
open YutaCore YutaUsage YutaCore.Family YutaCheck.Family

variable {I O : Interface} {t : Table}

def Component.fillIntro (f : Component I O) (x : Intro t O.ctx) : Intro t I.ctx :=
  ⟨x.tag,sub f.term ∘ x.args,Plan.replace f.plan ∘ x.plans,
    x.accepted.substitute f.typed I.valid f.valid f.safe
      (f.forDemand ((Bounds.point_iff _ _).mp x.accepted.budget))⟩

theorem Component.fillIntro_type (f : Component I O) (x : Intro t O.ctx) :
    (f.fillIntro x).type = x.type.subst f.term :=
  (target_subst x.tag x.args f.term).symm

theorem Component.fillIntro_bounds (f : Component I O) (x : Intro t O.ctx) :
    Bounds.point (usage (f.fillIntro x).tag (f.fillIntro x).plans) =
      (Bounds.point (usage x.tag x.plans)).map (Plan.columns f.plan) := by
  change Bounds.point (usage x.tag (Plan.replace f.plan ∘ x.plans)) = _
  rw [usage_replace]
  rfl

end ModuleBoundary
