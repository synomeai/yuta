import Yuta.Kernel.Validity
import Yuta.Kernel.Conversion
import Yuta.Kernel.Principal
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

theorem restricted {a n} (fix : fixedAt n a = true) {xs : List Expr} {k : Nat}
    (seen : ∀ i, i < n → xs[i]? = some (.var (i+k))) : Yuta.Term.subst xs a = lift k a := by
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

theorem localPrefix {ps qs : Ctx} {n} (h : scopedTel n (ps ++ qs) = true) :
    scopedTel n ps = true := by
  induction ps generalizing n with
  | nil => rfl
  | cons b ps ih =>
    simp only [List.cons_append,scopedTel,Bool.and_eq_true] at *
    exact ⟨h.1,ih h.2⟩

theorem suffix {ps qs : Ctx} {n} (h : scopedTel n (ps ++ qs) = true) :
    scopedTel (n+ps.length) qs = true := by
  induction ps generalizing n with
  | nil => simpa using h
  | cons b ps ih =>
    simp only [List.cons_append,scopedTel,Bool.and_eq_true] at h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2

/-- A universe level satisfying a judgment, or a proof that none does. -/
inductive LevelAnswer (P : Nat → Prop) where
  | yes (l : Nat) (typed : P l)
  | no (refute : ¬ ∃ l, P l)

-- The universe a motive lands in is read off its normal type: every reduct
-- of the required type ends in the same universe.
def Lands (l : Nat) : Expr → Prop
  | .univ k => k = l
  | .pi _ _ _ e => Lands l e
  | _ => False

theorem Lands.level : ∀ {t}, Lands l t → motiveLevel t = l
  | .univ _,h => h
  | .pi _ _ _ e,h => Lands.level (t := e) h

theorem Lands.step {t u} (p : Par t u) : Lands l t → Lands l u := by
  induction p using Par.rec (motive_2 := fun _ _ _ => True) with
  | univ => exact id
  | pi _ _ _ r => exact r
  | nil | cons => trivial
  | _ => intro h; exact h.elim

theorem Lands.star {t u} (p : Star t u) (h : Lands l t) : Lands l u := by
  induction p with
  | refl => exact h
  | cons q _ ih => exact ih (Lands.step q h)

theorem Lands.fold (l : Nat) (xs : List Expr) (a : Expr) :
    Lands l (xs.foldr (Expr.pi .many .index) (.pi .many .index a (.univ l))) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

end Yuta.Decision.Total
