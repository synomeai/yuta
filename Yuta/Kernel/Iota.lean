import Yuta.Kernel.Reduction
import Yuta.Kernel.Substitution

namespace Yuta.Metatheory
open Yuta.Term Expr

theorem dispatch {id : String} {p : Routes} {m : Expr} {bs xs : List Expr}
    {j : Nat} {b : Expr} {bits : List Bool} (arm : bs[j]? = some b)
    (route : p[j]? = some bits) (arity : bits.length = xs.length) :
    step (.elim id p m bs (.intro id j xs)) = some (apps b (inputs id p m bs xs bits)) := by
  simp [step,arm,route,arity,inputs,guard]

theorem mapApps (f : Nat → Nat → Expr) (d : Nat) (b : Expr) (xs : List Expr) :
    mapVars f d (apps b xs) = apps (mapVars f d b) (xs.map (mapVars f d)) := by
  induction xs generalizing b <;> simp_all [apps,mapVars]

theorem iota {id : String} {p : Routes} {m : Expr} {bs xs : List Expr}
    {j : Nat} {b : Expr} {bits : List Bool} (arm : bs[j]? = some b)
    (route : p[j]? = some bits) (arity : bits.length = xs.length)
    (f : Nat → Nat → Expr) (d : Nat) :
    step (mapVars f d (.elim id p m bs (.intro id j xs))) =
    (step (.elim id p m bs (.intro id j xs))).map (mapVars f d) := by
  have h : (bs.map (mapVars f d))[j]? = some (mapVars f d b) := by simp [arm]
  rw [dispatch arm route arity,mapVars,mapVars,dispatch h route (by simpa using arity),
    Option.map_some,mapApps]
  congr 2
  clear arm route arity
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits =>
      unfold inputs at *
      cases bit <;> simp [mapVars,ih]

open YutaUsage (rank Grant Q)
-- A free slot pays the selected arm plus the recursive uses of the same
-- eliminator. Both channels obey the same recurrence.
theorem captureCost {plans : BranchPlans} {ms : List Grant} {b : Info}
    (mem : (ms,b) ∈ plans) (i : Nat) (c : Fin 2) :
    let k := rank ((charge plans i).get c)
    min 2 (rank ((b.use i).get c) + descentCost ms c * k) ≤ k ∧
    (k ≤ 1 → rank ((b.use i).get c) + descentCost ms c * k = k) := by
  have safe : ∀ q : Q, q = cost plans i c ∨ q = .many →
      min 2 (rank ((b.use i).get c) + descentCost ms c * rank q) ≤ rank q ∧
      (rank q ≤ 1 → rank ((b.use i).get c) + descentCost ms c * rank q = rank q) := by
    intro q h
    rcases h with rfl | rfl
    · unfold cost
      split
      · rename_i h
        have z := List.all_eq_true.mp h (ms,b) mem
        have eq : (b.use i).get c = 0 := eq_of_beq z
        rw [eq]
        simp [show rank 0 = 0 by rfl]
      · split
        · rename_i h
          have eq : rank ((b.use i).get c) + descentCost ms c = 1 :=
            eq_of_beq (List.all_eq_true.mp h (ms,b) mem)
          simp [show rank 1 = 1 by rfl,eq]
        · simp [rank,Nat.min_le_left]
    · simp [rank,Nat.min_le_left]
  apply safe
  simp only [charge]
  split
  · left; match c with | 0 | 1 => rfl
  · right; match c with | 0 | 1 => rfl

#print axioms iota
#print axioms captureCost
end Yuta.Metatheory

namespace Yuta.Metatheory
open Yuta.Term Expr

theorem compose (xs ys : List Expr) (t : Expr) :
    Yuta.Term.subst ys (Yuta.Term.subst xs t) = Yuta.Term.subst (xs.map (Yuta.Term.subst ys) ++ ys) t := by
  refine fusion (replace xs) (replace ys) (replace (xs.map (Yuta.Term.subst ys) ++ ys)) 0 ?_ t 0
  intro d i
  by_cases hi : i < xs.length
  · have hl : i < (xs.map (Yuta.Term.subst ys)).length := by simpa
    simp only [Nat.add_zero,replace,List.getElem?_append_left hl,List.getElem?_map,
      List.getElem?_eq_getElem hi,Option.map_some]
    exact beneath ys d xs[i]
  · have hl : (xs.map (Yuta.Term.subst ys)).length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp only [Nat.add_zero,replace,List.getElem?_append_right hl,List.length_map,
      List.getElem?_eq_none (Nat.le_of_not_gt hi),mapVars,
      ite_eq_right (show ¬ i-xs.length+d < d by omega),Nat.add_sub_cancel,
      List.length_append,Nat.sub_sub]

-- A declaration's result indices see only the constructor fields.
def Scoped (n : Nat) (t : Expr) := ∀ xs ys : List Expr, xs.length = n →
    Yuta.Term.subst (xs ++ ys) t = Yuta.Term.subst xs t

theorem resultType (scope : Branch) (id : String) (j : Nat) (row : Row) (m : Expr)
    (xs args : List Expr) (arity : xs.length = row.fields.length)
    (width : args.length = scope.ctx.length)
    (recover : scope.originals.map (Yuta.Term.subst args) = xs.reverse)
    (closed : ∀ t ∈ row.result, Scoped row.fields.length t) :
    Yuta.Term.subst args (scope.goal id j row m) =
      apps m (row.result.map (Yuta.Term.subst xs.reverse) ++ [.intro id j xs]) := by
  have a : Yuta.Term.subst args (lift scope.ctx.length m) = m := by
    rw [← width]
    exact (cancel args 0 m).trans (lift_zero m)
  have b : (row.result.map (Yuta.Term.subst scope.originals)).map (Yuta.Term.subst args) =
      row.result.map (Yuta.Term.subst xs.reverse) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    rw [Function.comp_apply,compose,recover]
    exact closed t ht _ _ (by simpa using arity)
  have c : Yuta.Term.subst args (.intro id j scope.originals.reverse) = .intro id j xs := by
    change mapVars (replace args) 0 _ = _
    rw [mapVars,List.map_reverse]
    change Expr.intro id j (scope.originals.map (Yuta.Term.subst args)).reverse = _
    rw [recover,List.reverse_reverse]
  unfold Branch.goal
  rw [show Yuta.Term.subst args = mapVars (replace args) 0 from rfl,mapApps]
  change apps (Yuta.Term.subst args _) (List.map (Yuta.Term.subst args) _) = _
  rw [a,List.map_append,b,List.map_cons,c,List.map_nil]
#print axioms resultType
end Yuta.Metatheory
