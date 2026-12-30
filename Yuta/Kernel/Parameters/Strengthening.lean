import Yuta.Kernel.Parameters.Transport

namespace Param
open UK2 UK3 Expr

/-- Newest first. Only a retained binder contributes its own type to the
remaining demand. The image of a discarded index is unconstrained. -/
def shrinkCtx : Ctx → Nat → Ctx × Sub
  | [], _ => ([], Expr.var)
  | b::g, m =>
    if m.testBit 0 then
      let (h,s) := shrinkCtx g ((m >>> 1) ||| footprint b.ty)
      (onBinder s b :: h, up s)
    else
      let (h,s) := shrinkCtx g (m >>> 1)
      (h, fun | 0 => .var 0 | i+1 => s i)

variable {d : Sig} {g : Ctx}

theorem shrink_ok (sig : Tidy d) (w : Formed d g) (m : Nat) :
    Formed d (shrinkCtx g m).1 ∧ On (MappedAt d (shrinkCtx g m).2 g (shrinkCtx g m).1) m := by
  induction w generalizing m with
  | nil => exact ⟨.nil,fun i _ b e => by simp at e⟩
  | @cons g l b _ ty ih =>
    simp only [shrinkCtx]
    split
    · specialize ih ((m >>> 1) ||| footprint b.ty)
      rw [On.union] at ih
      have j := substitutionOn sig ty ih.2.2
      rw [runUniv] at j
      exact ⟨.cons ih.1 j, ih.2.1.shift (mappedNext sig b)⟩
    · rename_i no
      specialize ih (m >>> 1)
      refine ⟨ih.1,?_⟩
      intro i bit
      cases i with
      | zero => exact absurd bit no
      | succ i =>
        intro c e
        have j := ih.2 i (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using bit) c (by simpa using e)
        rw [← lift_add (i+1) 1,← runShift,runRun]
        simpa only [Function.comp_def,runVar] using j

/-- Keep both sides of a judgment, including dependencies used only in types. -/
theorem strengthen (sig : Tidy d) (w : Formed d g) {t a} (j : Types d g t a) (ty : TypeOf d g a) :
    let r := shrinkCtx g (footprint t ||| footprint a)
    Formed d r.1 ∧ Types d r.1 (run r.2 t) (run r.2 a) ∧ TypeOf d r.1 (run r.2 a) := by
  obtain ⟨wf,ok⟩ := shrink_ok sig w (footprint t ||| footprint a)
  rw [On.union] at ok
  obtain ⟨l,h⟩ := ty
  have h' := substitutionOn sig h ok.2
  rw [runUniv] at h'
  exact ⟨wf,substitutionOn sig j ok.1,l,h'⟩

/-- No subset containing the roots and closed under the written binder
types has fewer entries. This does not minimize modulo conversion. -/
theorem shrink_min (g : Ctx) (m : Nat) (keep : Nat → Bool)
    (roots : On (fun i => keep i = true) m)
    (closed : ∀ (i : Nat) b, g[i]? = some b → keep i = true →
      On (fun k => keep (i+1+k) = true) (footprint b.ty)) :
    (shrinkCtx g m).1.length ≤ (List.range g.length).countP keep := by
  induction g generalizing m keep with
  | nil => simp [shrinkCtx]
  | cons b g ih =>
    have rest : On (fun i => (keep ∘ Nat.succ) i = true) (m >>> 1) :=
      fun i e => roots (i+1) (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using e)
    have tail := fun (q : Nat) (h : On (fun i => (keep ∘ Nat.succ) i = true) q) =>
      ih q (keep ∘ Nat.succ) h (fun i c f a k z => by
        simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          closed (i+1) c (by simpa using f) a k z)
    rw [List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_map,shrinkCtx]
    split
    · rename_i yes
      have here := roots 0 yes
      rw [ite_eq_left here]
      apply Nat.succ_le_succ
      apply tail
      rw [On.union]
      exact ⟨rest,fun k e => by simpa [Nat.add_comm] using closed 0 b rfl here k e⟩
    · exact Nat.le_trans (tail _ rest) (Nat.le_add_right _ _)

end Param
