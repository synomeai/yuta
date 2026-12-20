import Candidate.Rules

namespace Yuta.Pilot
open Expr
variable {g : Ctx} {e a t : Expr} {d : Bag} {b : Binder} {i : Nat} {u : Universe}

def Formed (g : Ctx) (a : Expr) := ∃ u, Has g a (.sort u) []

theorem Formed.weaken (q : Formed g a) (p : Binder × Expr) :
    Formed (p::g) (rename Nat.succ a) := by
  obtain ⟨_,h⟩ := q
  have w : RenOK g (p::g) Nat.succ := fun v => .there v
  exact ⟨_,h.ren w⟩

theorem Slot.formed (q : Slot g i b a) (wf : Well g) : Formed g a := by
  induction q with
  | here =>
    cases wf with
    | bind _ h _ => exact Formed.weaken ⟨_,h⟩ _
  | there _ ih =>
    cases wf with
    | bind w _ _ => exact (ih w).weaken _

theorem Formed.result (q : Formed g (.pi k b a t)) : Formed ((b,a)::g) t := by
  obtain ⟨v,h⟩ := q
  generalize hu : Expr.sort v = y at h
  generalize he : Expr.pi k b a t = z at h
  generalize hd : ([] : Bag) = r at h
  induction h <;> cases he
  case pi => exact ⟨_,by assumption⟩
  case perm p _ ih =>
    have z := p.trans (List.Perm.of_eq hd.symm)
    exact ih hu rfl z.eq_nil.symm

/-- A typed body already carries enough information to form its codomain. -/
theorem regular (q : Has g e a d) (wf : Well g) : Formed g a := by
  induction q with
  | sort | nat | pi | sigma => exact ⟨_,.sort⟩
  | var s => exact s.formed wf
  | lam h ok t _ _ _ _ _ => exact ⟨_,.pi h ok t⟩
  | app _ v s sup ih _ =>
    obtain ⟨u,h⟩ := (ih wf).result
    exact ⟨u,h.sub (plug v s sup)⟩
  | pair h _ _ _ _ _ _ _ _ _ => exact ⟨_,h⟩
  | unpack _ t _ _ _ _ => exact ⟨_,t⟩
  | perm _ _ ih => exact ih wf
theorem extendSigma (wf : Well g) (q : Has g e (.sigma b s a t) d) :
    Well ((s,t)::(b,a)::g) := by
  obtain ⟨v,h⟩ := regular q wf
  clear q
  generalize hu : Expr.sort v = y at h
  generalize he : Expr.sigma b s a t = z at h
  generalize hd : ([] : Bag) = r at h
  induction h <;> cases he
  case sigma left _ l right _ w => exact .bind (.bind wf left l) right w
  case perm p _ ih =>
    have z := p.trans (List.Perm.of_eq hd.symm)
    exact ih wf hu rfl z.eq_nil.symm

end Yuta.Pilot
