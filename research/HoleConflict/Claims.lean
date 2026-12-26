import Yuta.Kernel.OneContext.Module

/-! A context that proves something of a family without constructors cannot be
filled. Proofs are wanted; see README.md. -/
namespace OneContext
open UK2

/-- Some of the holes of `is` have been filled, one after another, each by a term
that was accepted over what stands before it. -/
inductive Filling (D : Fams) : List Item → List Item → Prop where
  | refl (is) : Filling D is is
  | step {is late m a t js} : ItemOK D (scope js) ⟨m,a,some t⟩ →
      Filling D is (late ++ ⟨m,a,none⟩::js) → Filling D is (late ++ ⟨m,a,some t⟩::js)

/-- 1. What was accepted over the holes is accepted after they are filled. -/
theorem Filling.term (T : Table D) {is js} (h : Built D is) (f : Filling D is js) {x A u}
    (ok : TermOK D (scope is) x A u) : Built D js ∧ TermOK D (scope js) x A u := by
  sorry

/-- 2. A contradiction means that nothing fills the context. -/
theorem Filling.conflict (T : Table D) (K : _root_.Param.Declared D.sig) {is js} (h : Built D is) (f : Filling D is js) (w : Whole js)
    {key g xs t u} (found : D.sig.find key = some g) (none : g.shape.rows = [])
    (ok : TermOK D (scope is) t (.fam key xs) u) : False := by
  sorry

end OneContext
