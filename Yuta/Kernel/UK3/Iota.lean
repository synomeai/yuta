import Yuta.Kernel.UK3.Substitution
import Yuta.Kernel.UK2.Check

namespace UK3
open UK2 Expr
abbrev Routes := List (List Bool)

def inputs (id : String) (p : Routes) (m : Expr) (bs xs : List Expr) (bits : List Bool) :=
  (xs.zip bits).flatMap fun (x,r) =>
    if r then [x,Expr.elim id p m bs x] else [x]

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

open YutaUsage (rank Mode Q)
-- A free slot pays the selected arm plus the recursive uses of the same
-- eliminator. Both channels obey the same recurrence.
theorem captureCost {plans : List (List Mode × Info)} {ms : List Mode} {b : Info}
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
end UK3

namespace UK3
open UK2 Expr

theorem compose (xs ys : List Expr) (t : Expr) :
    UK2.subst ys (UK2.subst xs t) = UK2.subst (xs.map (UK2.subst ys) ++ ys) t := by
  refine fusion (replace xs) (replace ys) (replace (xs.map (UK2.subst ys) ++ ys)) 0 ?_ t 0
  intro d i
  by_cases hi : i < xs.length
  · have hl : i < (xs.map (UK2.subst ys)).length := by simpa
    simp only [Nat.add_zero,replace,List.getElem?_append_left hl,List.getElem?_map,
      List.getElem?_eq_getElem hi,Option.map_some]
    exact beneath ys d xs[i]
  · have hl : (xs.map (UK2.subst ys)).length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp only [Nat.add_zero,replace,List.getElem?_append_right hl,List.length_map,
      List.getElem?_eq_none (Nat.le_of_not_gt hi),mapVars,
      ite_eq_right (show ¬ i-xs.length+d < d by omega),Nat.add_sub_cancel,
      List.length_append,Nat.sub_sub]

-- A declaration's result indices see only the constructor fields.
def Scoped (n : Nat) (t : Expr) := ∀ xs ys : List Expr, xs.length = n →
    UK2.subst (xs ++ ys) t = UK2.subst xs t

theorem resultType (scope : Branch) (id : String) (j : Nat) (row : Row) (m : Expr)
    (xs args : List Expr) (arity : xs.length = row.fields.length)
    (width : args.length = scope.ctx.length)
    (recover : scope.originals.map (UK2.subst args) = xs.reverse)
    (closed : ∀ t ∈ row.result, Scoped row.fields.length t) :
    UK2.subst args (scope.goal id j row m) =
      apps m (row.result.map (UK2.subst xs.reverse) ++ [.intro id j xs]) := by
  have a : UK2.subst args (lift scope.ctx.length m) = m := by
    rw [← width]
    exact (cancel args 0 m).trans (lift_zero m)
  have b : (row.result.map (UK2.subst scope.originals)).map (UK2.subst args) =
      row.result.map (UK2.subst xs.reverse) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    rw [Function.comp_apply,compose,recover]
    exact closed t ht _ _ (by simpa using arity)
  have c : UK2.subst args (.intro id j scope.originals.reverse) = .intro id j xs := by
    change mapVars (replace args) 0 _ = _
    rw [mapVars,List.map_reverse]
    change Expr.intro id j (scope.originals.map (UK2.subst args)).reverse = _
    rw [recover,List.reverse_reverse]
  unfold Branch.goal
  rw [show UK2.subst args = mapVars (replace args) 0 from rfl,mapApps]
  change apps (UK2.subst args _) (List.map (UK2.subst args) _) = _
  rw [a,List.map_append,b,List.map_cons,c,List.map_nil]
#print axioms resultType
end UK3
