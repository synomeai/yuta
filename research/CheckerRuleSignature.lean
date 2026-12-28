import Yuta.Kernel.UK3.Signature
import research.CheckerRuleSubject
namespace UK3
open UK2 Expr

theorem checkedEnv {q : Request} {d t} (ok : q.check d t = .ok ()) : d.scoped = true := by
  have h := (accepted ok).1
  unfold Request.form at h
  rw [bindOK] at h
  obtain ⟨_,a,_⟩ := h
  exact Env.auditScoped a

theorem iotaPreservation {q : Request} {d key p m bs x u}
    (ok : q.check d (.elim key p m bs x) = .ok ())
    (red : step (.elim key p m bs x) = some u) : Judges d q.ctx u q.expected :=
  checkedIota (rowScopes (checkedEnv ok)) ok red

#print axioms iotaPreservation

variable {r : Sub} {a b : Branch}

theorem checkedSubstitution {d : Env} {q : Request} {t s h} (ok : q.check d t = .ok ())
    (w : Maps d s q.ctx h) : Judges d h (run s t) (run s q.expected) :=
  substitution (signature (checkedEnv ok)) (checkedType ok) w

#print axioms checkedSubstitution
end UK3
