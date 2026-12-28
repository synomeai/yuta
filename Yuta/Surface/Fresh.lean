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

end Surface.Fresh
