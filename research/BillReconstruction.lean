import research.ResourceSeparation
import research.AuditTests
import research.AdmissionPreservation

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

variable {d : Env} {q : Request} {t : Expr}

-- The left side contains no checker and no simultaneous derivation.
theorem reconstruct :
    (Built d ∧ ∃ u, Factor d q.ctx q.expected t u ∧ InBudget (resources d q.ctx) u) ↔
    (Built d ∧ ValidEnv d ∧ Foundation d ∧ Ready d ∧ Schema d ∧
     Admits d q t ∧ ∃ u, Unified d q.ctx t q.expected u ∧
       Account d q.ctx t q.expected u ∧ SN t ∧ SN (expanded d t)) := by
  constructor
  · rintro ⟨v,u,p,b⟩
    obtain ⟨w,_,_,_,j⟩ := factor_unified.mp p
    have ready := v.foundation.ready
    exact ⟨v,v.valid,v.foundation,ready,ready.schema,
      ⟨v.valid,(request_factor ..).mpr ⟨u,p,b⟩⟩,u,j,initial j b,
      ready.strong w j.project.1,v.foundation.expandedSN w j.project.1⟩
  · rintro ⟨v,_,_,_,_,h,_⟩
    exact ⟨v,(request_factor ..).mp h.2⟩

theorem uniqueBill (v : Built d) {g a u w}
    (x : Factor d g a t u) (y : Factor d g a t w) : u = w := by
  let r := factorR v.foundation.ready g a t
  exact Option.some.inj (((r.iff_run _).mpr x).symm.trans ((r.iff_run _).mpr y))

theorem cannotDropAudit :
    ¬ (∀ e q t, Admits e q t → accepts e q t = true) := by
  obtain ⟨e,g,x,h,b⟩ := Trials.admitsAloneInsufficient
  intro k; have ok := k e g x h; rw [b] at ok; contradiction

theorem cannotDropPolicy :
    ¬ (∀ e q t u, Built e → Account e q.ctx t q.expected u → accepts e q t = true) := by
  obtain ⟨g,_,y,u,_,h,_,b⟩ := policyGap
  intro k; have ok := k {} g y u builtEmpty h; rw [b] at ok; contradiction

#print axioms reconstruct
#print axioms uniqueBill
#print axioms cannotDropAudit
#print axioms cannotDropPolicy
end Yuta.Decision.Total
