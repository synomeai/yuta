import Yuta.Surface.Mates

/-! Merge declarations without suppressing repeated keys in the second list. -/
namespace Surface.Fresh
open Std

abbrev Rows := List (String × DataDecl × List String)

def merge (old new : Rows) :=
  old ++ new.filter fun (k,_) => !old.any (·.1 == k)

def same (old new : Rows) :=
  withPtrEq old new (fun _ => old.map Prod.fst == new.map Prod.fst) (by intro h; simp [h])

def fast (old new : Rows) :=
  if new.isEmpty || same old new then old else
    let seen := Names.counts (old.map Prod.fst)
    old ++ new.filter fun (k,_) => !seen.contains k

@[csimp] theorem merge_eq : @merge = @fast := by
  funext old new
  unfold fast merge
  split
  next h =>
    rw [List.filter_eq_nil_iff.mpr, List.append_nil]
    intro x hx
    have e : x.1 ∈ old.map Prod.fst := by
      simp [same,withPtrEq] at h
      rcases h with h|h
      · simp [h] at hx
      rw [h]
      exact List.mem_map_of_mem hx
    simpa [List.mem_map,List.any_eq_true] using e
  next =>
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp [Names.mem_counts,List.mem_map]
    grind

/-- Charge both projections and the comparison even on a pointer hit.
The other passes project, size and index the keys, filter and append. -/
def counted (old new : Rows) : Rows × Nat :=
  let n := old.length + 2*new.length
  if new.isEmpty || same old new then (old,n) else
    let seen := Names.counts (old.map Prod.fst)
    (old ++ new.filter fun (k,_) => !seen.contains k,n+4*old.length+new.length)

theorem counted_ok (old new : Rows) :
    (counted old new).1 = fast old new ∧
    (counted old new).2 ≤ 5*old.length+3*new.length ∧
    (counted old new).1.length ≤ old.length+new.length := by
  simp only [counted, fast]
  split
  · simp; omega
  · simp only [List.length_append, true_and, Nat.add_le_add_iff_left]
    exact ⟨by omega, List.length_filter_le ..⟩

end Surface.Fresh
