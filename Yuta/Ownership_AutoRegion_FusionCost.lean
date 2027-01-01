import Yuta.Ownership_AutoRegion_Fusion

/-! Static construction occurrences, including unselected arms. This metric
does not count runtime allocation events (recursion and reuse matter). -/
namespace AutoRegion.Fusion
open Surface.Machine

def boxes : Code → Nat
  | .slot _ | .absent => 0
  | .node _ _ xs => (xs.map boxes).sum + 1
  | .pair _ _ x y => boxes x + boxes y + 1
  | .split x b | .call x b => boxes x + boxes b
  | .fn b => boxes b
  | .elim _ arms x => boxes x + (arms.map boxes).sum

-- The transformed spine contains one copy of each field and the selected
-- body. No duplication even if the binder is used several times.
theorem spineCost (xs : List Code) (arm : Code) :
    boxes (xs.foldl Code.call arm) = boxes arm + (xs.map boxes).sum := by
  induction xs generalizing arm with
  | nil => simp
  | cons x xs ih => simp [ih,boxes,Nat.add_assoc]

theorem armLe {arm : Code} {arms : List Code} (m : arm ∈ arms) :
    boxes arm ≤ (arms.map boxes).sum := by
  induction arms with
  | nil => contradiction
  | cons a arms ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|tail
    · omega
    · have := ih tail; omega

theorem reduceCost (d a) : reduce d a = a ∨ boxes (reduce d a) < boxes a := by
  unfold reduce
  split
  · right; simp [boxes]; omega
  · split
    · split
      · right
        rename_i armAt _
        have := armLe (List.mem_of_getElem? armAt)
        rw [spineCost,boxes,boxes]
        omega
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

def Decreases (f : Code → Code) := ∀ a, boxes (f a) ≤ boxes a

theorem argCost : Decreases Optimize.argument.apply := by
  intro a
  simp only [Optimize.Rule.apply,Optimize.argument]
  unfold Optimize.selectArg
  split <;> simp [boxes] <;> omega

theorem projectionCost : Decreases Optimize.projection.apply := by
  intro a
  simp only [Optimize.Rule.apply,Optimize.projection]
  unfold Optimize.selectField
  split <;> simp [boxes] <;> omega

theorem descendCost {f : Code → Code} (ok : Decreases f) :
    Decreases (Optimize.descend f) := by
  intro a
  cases a with
  | node k j xs =>
    simp only [Optimize.descend,boxes]
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      have := ok x
      omega
  | pair _ _ x y | split x y =>
    have := ok x
    have := ok y
    simp [Optimize.descend,boxes]; omega
  | call u x =>
    have hx := ok x
    simp only [Optimize.descend,boxes]
    split
    · rename_i b
      have := ok b
      simp [boxes]; omega
    · exact Nat.add_le_add (ok _) hx
  | elim _ _ x => simp only [Optimize.descend,boxes]; exact Nat.add_le_add (ok x) (Nat.le_refl _)
  | _ => exact Nat.le_refl _

theorem passCost (d depth) : Decreases (pass d depth) := by
  induction depth with
  | zero => exact fun _ => Nat.le_refl _
  | succ n ih =>
    intro a
    have child := descendCost ih a
    have inner := Nat.le_trans (projectionCost _) (Nat.le_trans (argCost _) child)
    refine Nat.le_trans (argCost _) (Nat.le_trans ?_ inner)
    rcases reduceCost d (Optimize.sweep Optimize.rules (Optimize.descend (pass d n) a)) with eq|lt
    · change boxes (reduce _ _) ≤ _
      rw [eq]; exact Nat.le_refl _
    · exact Nat.le_of_lt lt

theorem prepareCost (d depth arity) : Decreases (prepare d depth arity) := by
  induction arity with
  | zero => exact passCost d depth
  | succ n ih =>
    intro c
    cases c with
    | fn b => simpa only [prepare,boxes] using ih b
    | _ => exact Nat.le_refl _

-- Missing branch, wrong width and recursive field must all be left alone.
example (x arm : Code) :
    let c := Code.node "K" 0 [x]
    reduce 1 (.elim [[false]] [] c) = .elim [[false]] [] c ∧
    reduce 1 (.elim [[]] [arm] c) = .elim [[]] [arm] c ∧
    reduce 1 (.elim [[true]] [arm] c) = .elim [[true]] [arm] c := by
  exact ⟨rfl,rfl,rfl⟩

private def triple : Code :=
  .elim [[false,false,false]] [.fn (.fn (.fn (.slot 0)))]
    (.node "K" 0 [.absent,.absent,.absent])

example : reduce 0 triple = triple ∧
    evalAt 3 [] triple = .ok .absent ∧
    evalAt 3 [] (reduce 1 triple) ≠ .ok .absent ∧
    evalAt 4 [] (reduce 1 triple) = .ok .absent := by
  exact ⟨rfl,rfl,by intro h; contradiction,rfl⟩

#print axioms prepareCost
#print axioms reduceCost
#print axioms passCost
end AutoRegion.Fusion
