import Yuta.Surface_Wasm

/-! Projection of a selected switch arm after dead-result elimination.
    This is a statement about the current pruning algorithm, independent
    of the compiler's evaluation oracle and of successful execution. -/
namespace Surface.Wasm.Recovered

private theorem merged {v : Nat} (xs l : Live) :
    v ∈ lives (xs.map Operand.var) l ↔ v ∈ xs ∨ v ∈ l := by
  induction xs generalizing l with
  | nil => simp [lives]
  | cons x xs ih =>
    simp only [List.map_cons,lives,List.foldl_cons] at *
    rw [ih]
    by_cases h : x ∈ l
    · by_cases eq : v = x
      · subst v
        simp [Operand.live,h]
      · simp [Operand.live,h,eq]
    · simp [Operand.live,h,or_left_comm,or_assoc]

private theorem fallback (ks : List Bool) (cs : List (List Ins × List Operand)) (l : Live) :
    l ⊆ (pruneCases ks cs l).2 := by
  induction cs with
  | nil => simp [pruneCases]
  | cons a cs ih =>
    obtain ⟨c,xs⟩ := a
    intro v hv
    rw [pruneCases]
    exact (merged ..).mpr (.inr (ih hv))

/-- Every alternative receives the common live variables and the selected
    alternative's own input requirements. Indexing includes the default arm. -/
theorem pruneArm {cs : List (List Ins × List Operand)} {l : Live} {ks : List Bool}
    {i : Nat} {c : List Ins} {xs : List Operand} (hit : cs[i]? = some (c,xs)) :
    let live := (pruneCases ks cs l).2
    let arm := prune c (lives (kept ks xs) l)
    l ⊆ live ∧ arm.2 ⊆ live ∧
      (pruneCases ks cs l).1[i]? = some (arm.1, kept ks xs) := by
  refine ⟨fallback .., ?_⟩
  induction cs generalizing i with
  | nil => simp at hit
  | cons a cs ih =>
    obtain ⟨b,ys⟩ := a
    rw [pruneCases]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      cases hit
      exact ⟨fun _ h => (merged ..).mpr (.inl h), rfl⟩
    | succ i =>
      obtain ⟨sub,eq⟩ := ih hit
      exact ⟨fun _ h => (merged ..).mpr (.inr (sub h)), eq⟩

/-- The result and destination widths still match even with short masks. -/
theorem keepWidth {α β} {a : List α} {b : List β} (ks : List Bool)
    (h : a.length = b.length) : (kept ks a).length = (kept ks b).length := by
  induction ks generalizing a b with
  | nil => simp [kept]
  | cons k ks ih =>
    cases a <;> cases b <;> simp at h
    · rfl
    specialize ih h
    cases k <;> simp [kept] at ih ⊢ <;> exact ih

/-- The current interpreter clamps out-of-range selectors to the last
    alternative. Pruning must not change the number of alternatives. -/
theorem switchProjection {cs : List (List Ins × List Operand)} {l ds : Live}
    {tag : Nat} {c : List Ins} {xs : List Operand}
    (hit : cs[branch cs.length tag]? = some (c,xs)) (width : xs.length = ds.length) :
    let ks := ds.map l.contains
    let arms := (pruneCases ks cs l).1
    let arm := prune c (lives (kept ks xs) l)
    arms[branch arms.length tag]? = some (arm.1, kept ks xs) ∧
      (kept ks xs).length = (kept ks ds).length := by
  have len (as : List (List Ins × List Operand)) :
      (pruneCases (ds.map l.contains) as l).1.length = as.length := by
    induction as with
    | nil => simp [pruneCases]
    | cons a as ih =>
      obtain ⟨b,ys⟩ := a
      simp only [pruneCases,List.length_cons,ih]
  refine ⟨?_,keepWidth _ width⟩
  rw [len cs]
  exact (pruneArm hit).2.2

#print axioms pruneArm
#print axioms switchProjection
end Surface.Wasm.Recovered
