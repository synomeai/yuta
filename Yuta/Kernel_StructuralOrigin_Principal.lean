import Yuta.Kernel_StructuralOrigin_Exact

/-! A single reduct suffices for every environment of marks, even in
the absence of a normalization hypothesis. This is an existence theorem. -/
namespace Yuta.Structural
open Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission
variable {d : Sig} {m : Mask} {t u v : Expr}

theorem advance (h : Clear m (edges d u)) (s : Star u v) : Clear m (edges d v) :=
  (exactEdges _ _ _).mpr (copiesStar ((exactEdges _ _ _).mp h) s)

theorem contained (h : none ∉ edges d u) (s : Star u v) :
    ∀ a ∈ edges d v, a ∈ edges d u := by
  have base : Clear (fun i => decide (some i ∈ edges d u)) (edges d u) := by
    rintro (_|i) e
    · exact (h e).elim
    · exact decide_eq_true e
  rintro (_|i) e
  · cases advance base s none e
  · exact of_decide_eq_true (advance base s _ e)

/-- Once an atom is excluded, the same witness excludes it in every
later reduct. No prior assignment clearing the starting term is needed. -/
private theorem prune (d : Sig) (t : Expr) (l : List Atom) :
    ∃ v, Star t v ∧ ∀ w, Star v w → ∀ x ∈ l, x ∈ edges d w →
      ∀ a, Copyable d a t → released a x = true := by
  induction l with
  | nil => exact ⟨_,.refl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,ty,ok⟩ := ih
    by_cases k : ∀ a, Copyable d a t → released a x = true
    · exact ⟨y,ty,fun w yw z mem e => (List.mem_cons.mp mem).elim
        (fun h => h.symm ▸ k) (fun h => ok w yw z h e)⟩
    simp only [Classical.not_forall] at k
    obtain ⟨a,⟨z,tz,p⟩,bad⟩ := k
    obtain ⟨v,yv,zv⟩ := confluence ty tz
    refine ⟨v,ty.trans yv,?_⟩
    intro w vw b mem e
    rcases List.mem_cons.mp mem with rfl|h
    · exact (bad (advance ((exactEdges _ _ _).mpr p) (zv.trans vw) _ e)).elim
    · exact ok w (yv.trans vw) b h e

theorem principal (d : Sig) (t : Expr) :
    ∃ v, Star t v ∧ ∀ a, Diagonal d a t ↔ Clear a (edges d v) := by
  simp only [exactCopy]
  by_cases good : ∃ a, Copyable d a t
  · obtain ⟨a,u,tu,s⟩ := good
    have h := (exactEdges _ _ _).mpr s
    obtain ⟨v,tv,keep⟩ := prune d t (edges d u)
    obtain ⟨w,uw,vw⟩ := confluence tu tv
    have no : none ∉ edges d u := fun e => Bool.false_ne_true (h _ e)
    refine ⟨w,tu.trans uw,fun b => ⟨?_,fun p => ⟨w,tu.trans uw,(exactEdges _ _ _).mp p⟩⟩⟩
    exact fun q x mem => keep w vw x (contained no uw x mem) mem b q
  · exact ⟨t,.refl,fun b => ⟨fun p => (good ⟨b,p⟩).elim,
      fun h => ⟨_,.refl,(exactEdges _ _ _).mp h⟩⟩⟩

theorem normal (r : Star t u) (s : Compute.settled u = true) :
    Diagonal d m t ↔ Clear m (edges d u) := by
  rw [exactCopy,exactEdges]
  constructor
  · intro h
    obtain ⟨_,p,c⟩ := h.step r
    exact (Compute.starSettled p s).symm ▸ c
  · exact fun h => ⟨_,r,h⟩

/-- Releasing every other slot can fail for exactly two reasons:
a permanently blocked atom, or a request for this slot. -/
theorem necessary (l : List Atom) (i : Nat) :
    none ∈ l ∨ some i ∈ l ↔ ¬ Clear (fun j => decide (j ≠ i)) l := by
  constructor
  · rintro (e|e) h
    · cases h none e
    · exact of_decide_eq_true (show decide (i ≠ i) = true from h _ e) rfl
  · intro h
    by_cases e : none ∈ l ∨ some i ∈ l
    · exact e
    apply False.elim ∘ h
    rintro (_|j) a
    · exact (e (.inl a)).elim
    · exact decide_eq_true (by intro p; cases p; exact e (.inr a))

end Yuta.Structural
