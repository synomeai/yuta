import research.FiniteContract
import research.TotalDecisionTests
import research.AdmissionPreservation

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

-- No predicate insensitive to the content of a derivation can turn
-- the type and the Spends bill alone into the admission decision.
theorem policyGap :
    ∃ q : Request, ∃ x y u, Account {} q.ctx x q.expected u ∧
      Account {} q.ctx y q.expected u ∧ accepts {} q x = true ∧ accepts {} q y = false := by
  refine ⟨⟨[],.univ 1⟩,.univ 0,Tests.opaqueReuse,Yuta.Metatheory.zero,
    ⟨.univ,.univ,fun i => Fin.elim0 i⟩,
    ⟨Tests.reuseJudgment.2.1,Tests.reuseJudgment.2.2⟩,?_,?_⟩
  · apply (accepts_iff ..).mpr
    exact ⟨builtEmpty,.nil,⟨_,.univ⟩,.univ,trivial,
      ⟨Yuta.Metatheory.zero,by change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl⟩,
      Yuta.Metatheory.zero,by rw [Allow]; rfl,fun i => Fin.elim0 i⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_,_,_,_,_,_,_,p,_⟩ := (accepts_iff ..).mp h
    unfold Tests.opaqueReuse at p
    rw [Allow] at p
    obtain ⟨_,_,_,_,r,_⟩ := p
    rw [Allow] at r
    exact opaqueDenied r.1

theorem noAccountClassifier :
    ¬ ∃ f : Request → Uses → Prop, ∀ q t u, Account {} q.ctx t q.expected u →
      (accepts {} q t = true ↔ f q u) := by
  rintro ⟨f,h⟩
  obtain ⟨q,x,y,u,s,t,a,b⟩ := policyGap
  have eq := (h q y u t).mpr ((h q x u s).mp a)
  rw [b] at eq; contradiction

-- After local checking, equality of bills does suffice for all fixed
-- A10 siblings. The only shared decision is the final budget.
theorem afterFactor {d : Env} {g : Ctx} {a x y u as ts w}
    (v : Built d) (sx : Factor d g a x u) (sy : Factor d g a y u)
    (siblings : Factors d g as ts w) :
    checkBatch d g (a::as) (x::ts) = checkBatch d g (a::as) (y::ts) := by
  have left : Factors d g [a] [x] u := by simpa using Factors.cons sx .nil
  have right : Factors d g [a] [y] u := by simpa using Factors.cons sy .nil
  apply Bool.eq_iff_iff.mpr
  exact (append_iff v left siblings (by simp)).trans (append_iff v right siblings (by simp)).symm

#print axioms noAccountClassifier
#print axioms afterFactor
end Yuta.Decision.Total
