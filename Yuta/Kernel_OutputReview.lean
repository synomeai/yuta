import Yuta.Kernel_BatchAdmission

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total.Review
open Yuta.Term Yuta.Metatheory

-- Frozen specifications from phase B. No executable caller uses them.
def oldFactor (d : Env) (g : Ctx) (a t : Expr) : Rule Uses :=
  require (Formed d g ∧ TypeOf d g a ∧ TypesWith Listed (asSig d) g t a) <|
  require (FrameOK d g) <|
  require (∃ v, Allow d g false a v) (Allow d g true t)

variable {d : Env} {g : Ctx} {a t : Expr} {u : Uses}

theorem factor_eq : Factor d g a t = oldFactor d g a t := by
  funext v; apply propext; simp only [Factor,oldFactor,require,and_assoc]

theorem single (q : Request) :
    accepts d q t = true ↔ Built d ∧
      Formed d q.ctx ∧ TypeOf d q.ctx q.expected ∧
      TypesWith Listed (asSig d) q.ctx t q.expected ∧ FrameOK d q.ctx ∧
      (∃ u, Allow d q.ctx false q.expected u) ∧
      ∃ u, Allow d q.ctx true t u ∧ InBudget (resources d q.ctx) u := by
  simp only [accepts_iff, RequestOK, Factor, and_assoc, exists_and_left]

-- Reconstruct arbitrary-length judgments without the Factors constructors.
def oldList (d : Env) (g : Ctx) : List Expr → List Expr → Rule Uses
  | [], [] => yields Yuta.Metatheory.zero
  | a::xs,t::ys => oldFactor d g a t >>>= fun x =>
    oldList d g xs ys >>>= fun y => yields (plus x y)
  | _,_ => reject

theorem list_iff (xs ys : List Expr) : Factors d g xs ys u ↔ oldList d g xs ys u := by
  induction xs generalizing ys u with
  | nil =>
    cases ys with
    | nil =>
      constructor
      · intro h; cases h; rfl
      · intro h; change Yuta.Metatheory.zero = u at h; subst u; exact .nil
    | cons => exact ⟨fun h => (by cases h),fun h => False.elim h⟩
  | cons a xs ih =>
    cases ys with
    | nil => exact ⟨fun h => (by cases h),fun h => False.elim h⟩
    | cons t ys => simp only [factors_cons,oldList,thenR,yields,ih,factor_eq]

theorem batch (xs ys : List Expr) :
    checkBatch d g xs ys = true ↔ Built d ∧ xs ≠ [] ∧
      ∃ v, oldList d g xs ys v ∧ InBudget (resources d g) v := by
  simp only [checkBatch_iff,BatchOK,list_iff]

#print axioms single
#print axioms batch
end Yuta.Decision.Total.Review
