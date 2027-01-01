import Yuta.Surface_Check

namespace Surface

/-- A partition preserves order and multiplicity. Boundaries may depend
on the input. The empty list of blocks and empty blocks are allowed. -/
abbrev Partition (α : Type) := (xs : List α) → {bs : List (List α) // bs.flatten = xs}

def Partition.whole : Partition α := fun xs => ⟨[xs],by simp⟩

def Partition.cut (widths : List Nat) : Partition α :=
  match widths with
  | [] => Partition.whole
  | n :: ns => fun xs =>
    let rest := Partition.cut ns (xs.drop n)
    ⟨xs.take n :: rest.val,by rw [List.flatten_cons,rest.property,List.take_append_drop]⟩

/-- If each block gives the same observations as independent jobs, the
whole partition does too, even when each block has a different cache. -/
theorem Partition.map_blocks (p : Partition α) (xs : List α)
    (run : List α → List β) (observe : β → γ) (answer : α → γ)
    (h : ∀ js, (run js).map observe = js.map answer) :
    ((p xs).val.flatMap run).map observe = xs.map answer := by
  rw [List.map_flatMap]
  simp only [h, List.flatMap_def, ← List.map_flatten, (p xs).property]

namespace Steps

/-- Run a block without giving any member access to its neighbours' output. -/
def collect (f : α → Steps β) : List α → Steps (List β)
  | [] => .done (.ok [])
  | x::xs => (f x).bind fun y => (collect f xs).bind fun ys => .done (.ok (y::ys))

private theorem assoc (x : Steps α) (f : α → Steps β) (g : β → Steps γ) :
    (x.bind f).bind g = x.bind fun a => (f a).bind g := by
  induction x with
  | done r => cases r <;> rfl
  | seen w k ih => simp only [bind,ih]

private theorem unit (x : Steps α) : x.bind (fun a => .done (.ok a)) = x := by
  induction x with
  | done r => cases r <;> rfl
  | seen w k ih => simp only [bind,ih]

private theorem collect_append (f : α → Steps β) (xs ys : List α) :
    collect f (xs ++ ys) = (collect f xs).bind fun as_ =>
      (collect f ys).bind fun bs => .done (.ok (as_ ++ bs)) := by
  induction xs with
  | nil => simp only [List.nil_append,collect,bind,unit]
  | cons x xs ih => simp only [List.cons_append,collect,ih,assoc,bind]

def blocks (f : α → Steps β) : List (List α) → Steps (List β)
  | [] => .done (.ok [])
  | xs::rest => (collect f xs).bind fun a =>
    (blocks f rest).bind fun b => .done (.ok (a ++ b))

theorem blocks_eq (f : α → Steps β) (bs : List (List α)) :
    blocks f bs = collect f bs.flatten := by
  induction bs with
  | nil => rfl
  | cons xs rest ih => rw [blocks,ih,List.flatten_cons,collect_append]

theorem partition_eq (p : Partition α) (f : α → Steps β) (xs : List α) :
    blocks f (p xs).val = collect f xs := by rw [blocks_eq,(p xs).property]

end Steps
end Surface
