import research.StructuralOrigin.Support
import Yuta.Kernel.Copies

namespace Yuta.Structural
open YutaUsage Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission

theorem pop (b : Mode) (m : Mask) (l : List Atom) :
    Clear m (l.flatMap (leave b)) ↔ Clear (Yuta.Admission.under b m) l := by
  rw [flatClear]
  apply forall_congr'
  rintro (_|(_|i)) <;> simp [Clear,leave,released,Yuta.Admission.under]

theorem exactEdges (d : Sig) (m : Mask) (t : Expr) :
    Clear m (edges d t) ↔ copies d m t = true := by
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ x ∈ xs, ∀ m, Clear m (edges d x) ↔ copies d m x = true)
    generalizing m with
  | var i => simp [edges,copies,Clear,released]
  | univ => simp [edges,copies,Clear]
  | pi k => cases k <;> simp [edges,copies,Clear,released]
  | app _ _ ih _ => rw [edges,copies,ih]
  | lam _ _ _ _ _ ih => rw [edges,copies,pop,ih]
  | sigma b c a t x y =>
    rw [edges,copies,appendClear,Bool.and_eq_true_iff]
    have act (v : Mode) : Carries v = v.consumes :=
      (carries v).trans (Origin.coeff v).2.symm
    rw [act,act]
    cases b.consumes <;> cases c.consumes <;> simp [pop,x,y,show Clear m [] by simp [Clear]]
  | fam k xs ih =>
    rw [edges,copies]
    cases (d.find k).bind Decl.share with
    | none => simp [Clear,released]
    | some ps =>
      simp only [flatClear,List.all_eq_true]
      apply forall_congr'
      intro i
      by_cases h : i < xs.length
      · simp only [dite_eq_left h,ih _ (List.getElem_mem h)]
      · simp [h,Clear,released]
  | nil => rename_i _ h _; cases h
  | cons _ _ a b =>
    rename_i x mem m
    rcases List.mem_cons.mp mem with rfl|h
    · exact a m
    · exact b x h m
  | _ => simp [edges,copies,Clear,released]

theorem exactCopy (d m t) : Diagonal d m t ↔ Copyable d m t := by
  simp [Diagonal,supports,exactEdges,Copyable]

theorem openMode (v : Mode) :
    Open v ↔ (v == .pass .reuse || v == .pass .ghostReuse) = true := by
  cases v with
  | index | copied => simp [Open,Carries,describe]
  | pass p => cases p <;> simp [Open,Carries,describe]

theorem hand (d m b) :
    Hand d m b ↔ (Open b.mode → Diagonal d m b.ty) := by
  constructor
  · intro h active
    obtain ⟨x,p⟩ := (copiesPath _).mp active
    have q := h [x,x] p
    simp only [active.1,ite_true] at q
    exact q
  · intro h w p
    by_cases u : Open b.mode
    · exact (structural d m _).2.mp (h u) _
    · apply (supports _ _ _ _).mpr
      left
      generalize b.mode = v at *
      cases v with
      | index | copied => rfl
      | pass k =>
        cases k with
        | reuse | ghostReuse => exact (u ⟨rfl,rfl⟩).elim
        | linear => rw [(privateLive _).mp p]; rfl
        | erased => rw [(privateHidden _).mp p]; rfl

theorem exactAsk (d g b) : Hand d (mask g) b ↔ Asks d g b := by
  rw [hand,openMode,exactCopy]; rfl
theorem exactGive (d g b x) : Provide d (mask g) b x ↔ Gives d g b x := by
  unfold Provide; rw [exactCopy]; rfl
theorem exactFill (d g ns xs) : Supply d (mask g) ns xs ↔ Filled d g ns xs := by
  simp only [Supply,exactCopy]; rfl

end Yuta.Structural
