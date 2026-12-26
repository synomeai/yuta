import Yuta.Kernel.OneContext.Module
import Yuta.Kernel.OneContext.Tables

/-! A context that proves something of a family without constructors cannot be
filled. The first two statements are from Claims.lean. -/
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
  induction f with
  | refl => exact ⟨h, ok⟩
  | step body _ ih =>
    obtain ⟨built, term⟩ := ih
    obtain ⟨built', moved⟩ := built.fill T body
    exact ⟨built', moved.term T.ready term⟩

/-- 2. A contradiction means that nothing fills the context. -/
theorem Filling.conflict (T : Table D) (K : _root_.Param.Declared D.sig) {is js} (h : Built D is) (f : Filling D is js) (w : Whole js)
    {key g xs t u} (found : D.sig.find key = some g) (none : g.shape.rows = [])
    (ok : TermOK D (scope is) t (.fam key xs) u) : False := by
  exact Built.consistent T K w found none (f.term T h ok).2

#print axioms Filling.term
#print axioms Filling.conflict

/-- A link may introduce extra names. Its intermediate scope already has the
final context, so there is no need to charge zero uses to the extra names. -/
theorem Linked.conflict (T : Table D) (K : _root_.Param.Declared D.sig) {is}
    (l : Linked D is) (w : Whole l.out.items)
    {key g xs t u} (found : D.sig.find key = some g) (none : g.shape.rows = [])
    (ok : TermOK D (scope is) t (.fam key xs) u) : False := by
  obtain ⟨S, moved, wide⟩ := l.ext
  have closed : S.ctx = [] := wide.ctx.symm.trans (l.out.eq ▸ wholeCtx w)
  have j := (moved.term T.ready ok).typed
  rw [closed, atFam] at j
  exact K.consistent T.closed found none j

#print axioms Linked.conflict

/-! ## Premise audit

To rule out a completion, it suffices to transport typing alone. This
separate check does not need the initial module to be built. It gives
neither a Built result nor preservation of the original usage. -/
open UK3 Param
variable {D : Fams}

/-- The typed substitution for a single step, lifted past later entries. -/
private theorem fillingMap (tidy : Tidy D.sig) {js m a t}
    (ok : ItemOK D (scope js) ⟨m,a,some t⟩) (late : List Item) :
    ∃ s h, Maps D.sig s (scope (late ++ ⟨m,a,none⟩::js)).ctx h ∧
      (scope (late ++ ⟨m,a,none⟩::js)).map s h = scope (late ++ ⟨m,a,some t⟩::js) := by
  induction late with
  | nil =>
    refine ⟨plug [(scope js).at_ t], (scope js).ctx, ?_, ?_⟩
    · change Maps D.sig _ (⟨m,(scope js).at_ a⟩ :: (scope js).ctx) _
      intro i z e
      cases i with
      | zero =>
        simp at e
        subst z
        erw [skipLift [_] 0,lift_zero]
        exact (ok.body t rfl).1
      | succ i =>
        erw [skipLift [_] (i+1)]
        exact .var (i := i) e
    · change ((scope js).bind ⟨m,(scope js).at_ a⟩).map _ _ = (scope js).put m ((scope js).at_ t)
      simp only [Scope.put,Scope.bind,Scope.map,Scope.mk.injEq,true_and]
      funext i
      cases i with
      | zero => simp only [Function.comp,up,runVar]; rfl
      | succ i => simp only [Function.comp,up,put]; rw [runPlug]; exact dropOne _ _
  | cons i late ih =>
    obtain ⟨s,h,M,e⟩ := ih
    simp only [List.cons_append,scope,Scope.add,← e]
    cases i.body with
    | none =>
      refine ⟨_,_,mapsNext tidy M ⟨i.mode,_⟩,?_⟩
      rw [mapBind,onBinder,atMap]
    | some v =>
      refine ⟨s,h,M,?_⟩
      simp only [mapPut,atMap]

theorem Filling.conflictOfTypes (K : Declared D.sig) (cl : D.sig.holes = []) {is js} (f : Filling D is js)
    (w : Whole js) {key g xs t} (found : D.sig.find key = some g) (none : g.shape.rows = [])
    (ok : Types D.sig (scope is).ctx t (.fam key xs)) : False := by
  have transported : ∃ y ys, Types D.sig (scope js).ctx y (.fam key ys) := by
    clear w
    induction f with
    | refl => exact ⟨_,_,ok⟩
    | @step late m a t js h _ ih =>
      obtain ⟨_,_,j⟩ := ih
      obtain ⟨s,k,M,e⟩ := fillingMap K.tidy h late
      have z := substitution K.tidy j M
      rw [runFam] at z
      rw [← e]
      exact ⟨_,_,z⟩
  obtain ⟨_,_,j⟩ := transported
  rw [wholeCtx w] at j
  exact K.consistent cl found none j

#print axioms Filling.conflictOfTypes
end OneContext
