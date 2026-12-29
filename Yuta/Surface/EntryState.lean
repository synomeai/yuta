import Yuta.Surface.Mates

/-! Updating a state keeps the source index and the tail after the last match. -/
namespace Surface.EntryState

abbrev Entries := List (String × FnEntry)

def put (key : String) (st : State) (p : String × FnEntry) :=
  if p.1 == key then (p.1,{p.2 with state := st}) else p

def changed (key : String) (st : State) (xs : Entries) := xs.map (put key st)

private def first (key : String) (st : State) : Entries → Entries → Entries
  | [],acc => acc.reverse
  | (k,e)::xs,acc =>
    if k == key then acc.reverseAux ((k,{e with state := st})::xs)
    else first key st xs ((k,e)::acc)

private theorem first_eq (k s) (xs acc : Entries) (one : (xs.map Prod.fst).count k = 1) :
    first k s xs acc = acc.reverse ++ changed k s xs := by
  induction xs generalizing acc with
  | nil => simp at one
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases e : a = k
    · subst a
      simp at one
      have all : changed k s xs = xs := by
        unfold changed
        conv => rhs; rw [← List.map_id xs]
        apply List.map_congr_left
        intro p h
        have ne : p.1 ≠ k := by
          intro e
          have mem : k ∈ xs.map Prod.fst := e ▸ List.mem_map_of_mem (f := Prod.fst) h
          exact (Nat.ne_of_gt (List.count_pos_iff.mpr mem)) one
        simp [put,ne]
      simp [first,changed,put,show xs.map (put k s) = xs from all]
    · simp [e] at one
      rw [first,ite_eq_right (by simpa using e),ih _ one]
      simp [changed,put,e]

def update (w : World) (k : String) (s : State) :=
  if w.bySource.val.2.get.2.getD k 0 == 1 then first k s w.fns []
  else changed k s w.fns

theorem update_eq (w k s) : update w k s = changed k s w.fns := by
  simp only [update,w.bySource.property,sources,Thunk.get,Names.get_count,beq_iff_eq]
  split
  · rename_i h
    exact first_eq k s w.fns [] h
  · rfl

private theorem same (k s xs) : sources (changed k s xs) = sources xs := by
  have keys : (changed k s xs).map Prod.fst = xs.map Prod.fst := by
    simp only [changed,List.map_map]
    congr 1
    funext p
    simp only [Function.comp_apply,put]
    split <;> rfl
  unfold sources
  rw [keys,show (changed k s xs).length = xs.length by simp [changed]]
  congr 1
  funext a
  clear keys
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b,e⟩
    cases h : b == k <;> cases g : a == b <;>
      simp [changed,put,h,List.lookup_cons,g,FnEntry.sourceOnly] at ih ⊢ <;> exact ih

def change (w : World) (k : String) (s : State) :=
  {w with fns := changed k s w.fns, bySource := ⟨_,rfl⟩}

private def putEntries (w : World) (xs : Entries) (e : sources xs = sources w.fns) :=
  {w with fns := xs, bySource := ⟨w.bySource.val,w.bySource.property.trans e.symm⟩}

private def preserving (w : World) (k : String) (s : State) :=
  putEntries w (update w k s) (by rw [update_eq,same])

@[csimp] theorem change_eq : @change = @preserving := by
  funext w k s
  unfold preserving
  simp only [update_eq]
  unfold change putEntries
  congr 1
  exact Subtype.ext ((same ..).trans w.bySource.property.symm)

end Surface.EntryState
