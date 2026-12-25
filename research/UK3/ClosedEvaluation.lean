import research.UK3.Translation
import research.UK3.FamilyClean
import research.UK3.Observation

namespace UK3
open UK2

namespace Delta
variable {d : Env}

theorem auditedExpansion (ok : d.audit true = .ok ()) {g t a} (j : Judges d g t a) :
    Judges {d with globals := []} (g.map (onBinding (definitions d)))
      (expanded d t) (expanded d a) := by
  have sc := Env.auditScoped ok
  have sig : Signature {d with globals := []} :=
    signature (by simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp sc).2)
  have clean : ∀ ds key f, family d key = .ok f → cleanFamily ds key f :=
    fun ds _ _ found => familyClean ok found ds
  have images := globalImages ok (familyPrefix ok) (by
    intro es ds cl im t a h
    exact translate cl im sig (clean ds) h)
  exact translate (audit ok) images sig (clean _) j

theorem checkedExpansion {q : Request} {t} (h : q.check d t = .ok ()) :
    Judges {d with globals := []} (q.ctx.map (onBinding (definitions d)))
      (expanded d t) (expanded d q.expected) := by
  have form := (accepted h).1
  unfold Request.form at form
  rw [bindOK] at form
  obtain ⟨_,ok,_⟩ := form
  exact auditedExpansion ok (checkedType h)

-- No post-check of the expanded source, intermediate terms or result.
theorem expandedMulti {q : Request} {t u} (h : q.check d t = .ok ())
    (p : Star (expanded d t) u) :
    Judges {d with globals := []} (q.ctx.map (onBinding (definitions d))) u (expanded d q.expected) := by
  apply multiType _ (checkedExpansion h) p
  simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (checkedEnv h)).2

theorem expandedNorm {q : Request} {t u n} (h : q.check d t = .ok ())
    (p : norm n (expanded d t) = .ok u) :
    Judges {d with globals := []} (q.ctx.map (onBinding (definitions d))) u (expanded d q.expected) :=
  expandedMulti h (normStar p)

theorem resultType {q : Request} {t} (r : Result d q t) :
    Judges {d with globals := []} [] r.term (expanded d q.expected) := by
  have h := expandedNorm r.input r.computed
  rw [r.closed,List.map_nil] at h
  exact h

theorem resultCoherent {q : Request} {t u} (p : Join t u) (r : Result d q t) (s : Result d q u) :
    r.term = s.term := by
  have j := expandJoin (checkedClosed r.input) p
  exact (((normStar r.computed).join.symm.trans j).trans (normStar s.computed).join).unique
    r.stable s.stable

theorem observationCoherent {q : Request} {t u} (p : Join t u) (r : Result d q t)
    (s : Result d q u) (k : Nat) :
    Observation.early d r.fuel k (expanded d t) = Observation.early d s.fuel k (expanded d u) := by
  rw [Observation.replayEq r.toReplay k,Observation.replayEq s.toReplay k]
  exact congrArg (UK25.payload d k) (resultCoherent p r s)

#print axioms auditedExpansion
#print axioms expandedNorm
#print axioms resultType
#print axioms resultCoherent
#print axioms observationCoherent
end Delta
end UK3
