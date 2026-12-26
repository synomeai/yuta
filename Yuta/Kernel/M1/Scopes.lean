import Yuta.Kernel.M1.Validity
import Yuta.Kernel.UK3.Iota
import Yuta.Kernel.M1.Schema
import Yuta.Kernel.M1.Real
namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx}

theorem restricted {a n} (fix : fixedAt n a = true) {xs : List Expr} {k : Nat}
    (seen : ∀ i, i < n → xs[i]? = some (.var (i+k))) : UK2.subst xs a = lift k a := by
  have h : mapVars (restrictVars n) 0 a = a := eq_of_beq fix
  have u := fusion (restrictVars n) (replace xs)
    (fun d i => mapVars (shift k) d (restrictVars n d i)) 0 (by
      intro d i
      unfold restrictVars
      split
      · rename_i l
        simp [mapVars,replace,shift,seen i l,show ¬i+d < d by omega,lift]
      · simp [mapVars]) a 0
  have v := fusion (restrictVars n) (shift k)
    (fun d i => mapVars (shift k) d (restrictVars n d i)) 0 (by intros; rfl) a 0
  rw [h] at u v
  exact u.trans v.symm

theorem variables {bs n seen} (fix : scopedTel n bs = true)
    (ok : ∀ i, i < n → (seen : List Expr)[i]? = some (.var (i+bs.length))) :
    Inst d (bs.reverse ++ g) seen bs ((List.range bs.length).reverse.map Expr.var) := by
  induction bs generalizing n seen g with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [scopedTel,Bool.and_eq_true] at fix
    simp only [List.length_cons,List.range_succ,List.reverse_append,
      List.singleton_append,List.reverse_cons,List.append_assoc]
    refine .cons ?_ (ih fix.2 ?_)
    · rw [restricted fix.1 ok]
      apply Judges.var (b := b)
      rw [List.getElem?_append_right (by simp)]
      simp
    · intro i l
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_cons_succ,ok i (by omega)]
        simp only [List.length_cons]; congr 2; omega

theorem shiftMap (g extra : Ctx) : Maps d (fun i => .var (i+extra.length)) g (extra ++ g) := by
  intro i b e
  rw [runShift,lift_add,Nat.add_right_comm]
  exact .var (b := b) (by simp [List.getElem?_append_right,e])

theorem localPrefix {ps qs : Ctx} {n} (h : scopedTel n (ps ++ qs) = true) :
    scopedTel n ps = true := by
  induction ps generalizing n with
  | nil => rfl
  | cons b ps ih =>
    simp only [List.cons_append,scopedTel,Bool.and_eq_true] at *
    exact ⟨h.1,ih h.2⟩

theorem closeCtx {xs : Ctx} {t} (formed : Formed d (xs ++ g)) (a : TypeOf d (xs ++ g) t) :
    TypeOf d g (xs.foldl (fun t b => .pi .once b.mode b.ty t) t) := by
  induction xs generalizing t with
  | nil => exact a
  | cons b bs ih =>
    cases formed with
    | cons w j =>
      obtain ⟨l,h⟩ := a
      exact ih w ⟨_,.pi j h⟩

theorem suffix {ps qs : Ctx} {n} (h : scopedTel n (ps ++ qs) = true) :
    scopedTel (n+ps.length) qs = true := by
  induction ps generalizing n with
  | nil => simpa using h
  | cons b ps ih =>
    simp only [List.cons_append,scopedTel,Bool.and_eq_true] at h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2

end M1.Total
