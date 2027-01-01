import Yuta.Kernel_Tables
import Yuta.Kernel_ContextStrengthening

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant)

/-- Move position zero past the next n names. -/
private def rotate (n : Nat) : Ren where
  to := fun | 0 => n | i+1 => if i < n then i else i+1
  back j := some (if j < n then j+1 else if j = n then 0 else j)
  hit i := by cases i <;> simp <;> (repeat' split) <;> omega
  only i j h := by
    simp only [Option.some.injEq] at h
    cases i <;> (repeat' split at *) <;> omega

private theorem rotate_get (xs : List Grant) (x : Grant) (i : Nat) :
    (xs ++ [x])[(rotate xs.length).to i]? = (x::xs)[i]? := by
  cases i with
  | zero => simp [rotate]
  | succ i =>
    simp only [rotate,List.getElem?_cons_succ]
    split
    · exact List.getElem?_append_left (by assumption)
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

/-- Keep the requested names first, preserving their order. Return their
number and an invertible renaming, so the same action transports usage. -/
def selectNames : List Grant → Nat → List Grant × Nat × Ren
  | [], _ => ([],0,.same)
  | x::xs,m =>
    let (ys,n,r) := selectNames xs (m >>> 1)
    if m.testBit 0 then (x::ys,n+1,r.up)
    else (ys ++ [x],n,r.up.then (rotate ys.length))

theorem selectNames_ok (xs : List Grant) (m : Nat) :
    let (ys,n,r) := selectNames xs m
    n ≤ ys.length ∧ (∀ i, ys[r.to i]? = xs[i]?) ∧
    (∀ i, i < xs.length → (r.to i < n ↔ m.testBit i = true)) ∧
    ∀ j, ∃ i, r.back j = some i := by
  induction xs generalizing m with
  | nil => simp [selectNames,Ren.same]
  | cons x xs ih =>
    specialize ih (m >>> 1)
    rw [selectNames]
    generalize selectNames xs (m >>> 1) = out at ih ⊢
    obtain ⟨ys,n,r⟩ := out
    obtain ⟨le,get,bit,back⟩ := ih
    have prev : ∀ i, i < xs.length → (r.to i < n ↔ m.testBit (i+1) = true) := by
      simpa [Nat.testBit_shiftRight,Nat.add_comm] using bit
    have inv : ∀ j, ∃ i, r.up.back j = some i := by
      rintro (_|j)
      · exact ⟨0,rfl⟩
      obtain ⟨i,e⟩ := back j
      exact ⟨i+1,by simp [Ren.up,e]⟩
    dsimp only
    split
    · refine ⟨by simp [le],?_,?_,inv⟩
      · rintro (_|i) <;> simp [Ren.up,get]
      · rintro (_|i) h
        · exact iff_of_true (Nat.zero_lt_succ _) (by assumption)
        · simpa [Ren.up] using prev i (by simpa using h)
    · refine ⟨by simp; omega,?_,?_,?_⟩
      · intro i
        change (ys ++ [x])[(rotate ys.length).to (r.up.to i)]? = _
        rw [rotate_get]
        cases i <;> simp [Ren.up,get]
      · rintro (_|i) h
        · exact iff_of_false (Nat.not_lt.mpr le) (by assumption)
        · rw [← prev i (by simpa using h)]
          simp only [Ren.then,Ren.up,Function.comp_apply,rotate]
          split <;> omega
      · intro j
        simp only [Ren.then,rotate,Option.bind]
        exact inv _

/-- The underlying dependent context still interprets the definitions.
Only the selected names are accessible in this scope. -/
def Scope.select (S : Scope) (m : Nat) : Scope × Ren :=
  let (ys,n,r) := selectNames S.names m
  (⟨ys.take n,S.ctx,fun j => S.sub ((r.back j).getD 0)⟩,r)

variable {D : Fams} {S : Scope} {t a : Expr}

/-- Keep the original bill, reindexed by the same renaming as both terms. -/
theorem TermOK.select {u} (j : TermOK D S t a u) (ty : TypeOf D.sig S.ctx (S.at_ a))
    {v} (b : Admit D S false a v) :
    let (T,r) := S.select (footprint t ||| footprint a)
    TypeOf D.sig T.ctx (T.at_ (run r.sub a)) ∧ Admit D T false (run r.sub a) (r.pull v) ∧
      TermOK D T (run r.sub t) (run r.sub a) (r.pull u) := by
  have h := selectNames_ok S.names (footprint t ||| footprint a)
  unfold Scope.select
  generalize selectNames S.names (footprint t ||| footprint a) = out at h ⊢
  obtain ⟨ys,n,r⟩ := out
  obtain ⟨_,get,bit,back⟩ := h
  let U : Scope := ⟨ys,S.ctx,fun i => S.sub ((r.back i).getD 0)⟩
  have w : Wide r S U := ⟨get,rfl,by funext i; simp [U,r.hit]⟩
  have vis : On (Ren.inRange r S n) (footprint t ||| footprint a) :=
    fun i e l => (bit i l).mpr e
  rw [On.union] at vis
  have kt := j.typed
  rw [← w.at_ t,← w.at_ a] at kt
  rw [← w.at_ a] at ty
  refine ⟨ty,b.renameLimit w n vis.2,kt,j.admit.renameLimit w n vis.1,?_⟩
  intro i c f
  obtain ⟨k,e⟩ := back i
  rw [r.pullAt e]
  exact j.budget k c (w.frame e (Scope.limitFrame (n := n) f))

theorem CheckedTerm.select (j : CheckedTerm D S t a) :
    let (T,r) := S.select (footprint t ||| footprint a)
    CheckedTerm D T (run r.sub t) (run r.sub a) := by
  obtain ⟨ty,⟨_,b⟩,_,p⟩ := j
  obtain ⟨ty',b',p'⟩ := p.select ty b
  exact ⟨ty',⟨_,b'⟩,_,p'⟩

/-- Reuse the original lazy cells, without forcing their values or types. -/
def Known.select (k : Known D S) (m : Nat) : Known D (S.select m).1 := by
  have h := selectNames_ok S.names m
  unfold Scope.select
  generalize selectNames S.names m = out at h ⊢
  obtain ⟨ys,n,r⟩ := out
  obtain ⟨le,get,_,back⟩ := h
  let src (j : Nat) := (r.back j).getD 0
  have bound (j : Fin n) : src j < k.cells.length := by
    obtain ⟨i,e⟩ := back j
    have p := get i
    rw [r.only _ _ e,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le j.isLt le)] at p
    simpa [src,e,k.length] using (List.getElem?_eq_some_iff.mp p.symm).choose
  refine ⟨List.ofFn (fun j : Fin n => k.cells[src j]'(bound j)),k.depth,
    by simp [Nat.min_eq_left le],k.formed,?_⟩
  intro i c e
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.getElem_ofFn l]
  exact k.typed (src i) _ (List.getElem?_eq_getElem (bound ⟨i,by simpa using l⟩))

/-- At the same checking boundary we can also project the dependent
judgment after definitions have been placed. Its indices belong to S.ctx. -/
theorem CheckedTerm.strengthen (ok : Ready D.sig) (k : Known D S) (j : CheckedTerm D S t a) :
    let r := shrinkCtx S.ctx (footprint (S.at_ t) ||| footprint (S.at_ a))
    Formed D.sig r.1 ∧ Types D.sig r.1 (run r.2 (S.at_ t)) (run r.2 (S.at_ a)) ∧
      TypeOf D.sig r.1 (run r.2 (S.at_ a)) := by
  obtain ⟨ty,_,_,w⟩ := j
  exact Yuta.Typing.strengthen ok.tidy k.formed w.typed ty

end Yuta.Admission
