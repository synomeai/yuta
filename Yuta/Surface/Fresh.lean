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

def extended (w : World) (new holes : Rows) : World :=
  {w with types := merge (merge w.types new) holes, typeBy := ⟨_,rfl⟩}

private def kept (w : World) (new holes : Rows) :=
  if holes.isEmpty && same w.types new then w else extended w new holes

@[csimp] theorem extended_eq : @extended = @kept := by
  funext w new holes
  unfold kept
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have e : merge (merge w.types new) holes = w.types := by
      simp only [merge_eq,fast,h.1,h.2,Bool.true_or,Bool.or_true,ite_true]
    exact World.sameTypes w _ _ e
  · rfl

/-- After checking the constructors, the temporary entry is usually the
only one to remove. Keep the remaining registry in that case. -/
@[specialize] def retain {α : Type} (p : α → Bool) (xs : List α) := xs.filter p

@[inline] private def rest {α : Type} (p : α → Bool) (xs : List α) :=
  if xs.all p then xs else xs.filter p

@[inline] private def skip {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x::xs => if p x then x :: rest p xs else rest p xs

@[csimp] theorem retain_eq : @retain = @skip := by
  funext α p xs
  have e (ys : List α) : rest p ys = ys.filter p := by
    unfold rest
    split
    · exact (List.filter_eq_self.mpr (List.all_eq_true.mp (by assumption))).symm
    · rfl
  cases xs <;> simp [retain,skip,e,List.filter_cons]

end Surface.Fresh
