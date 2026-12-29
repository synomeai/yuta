import Yuta.Surface.SyntaxEq
import Yuta.Surface.LoadIndex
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
  if w.bySource.val.2.1.get.2.getD k 0 == 1 then first k s w.fns []
  else changed k s w.fns

theorem update_eq (w k s) : update w k s = changed k s w.fns := by
  simp only [update,w.bySource.property,sources,sourceIndex,Thunk.get,Names.get_count,beq_iff_eq]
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
  rw [keys]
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

/-- Retry one declaration during diagnosis. A key can occur more than
once, so replacing only the first match is not sufficient in general. -/
private def replaceDecl (key : String) (d : FnDecl) (p : String × FnEntry) :=
  if p.1 == key then (p.1,{p.2 with decl := d}) else p

def retry (w : World) (key : String) (d : FnDecl) :=
  {w with fns := w.fns.map (replaceDecl key d), bySource := ⟨_,rfl⟩}

private def matchesDecl (x y : FnDecl) :=
  SourceEq.pos x.pos y.pos && x.name == y.name && x.law == y.law &&
    x.tparams == y.tparams && SourceEq.params x.params y.params &&
    SourceEq.opt x.out y.out && SourceEq.opt x.body y.body

private theorem matchesDecl_eq (x y) : matchesDecl x y = true ↔ x = y := by
  have opt (a b) : SourceEq.opt a b = true ↔ a = b := by
    cases a <;> cases b <;> simp [SourceEq.opt,SourceEq.syn_eq]
  cases x; cases y
  simp [matchesDecl,SourceEq.pos_eq,SourceEq.params_eq,opt,and_assoc]

private def unchanged (w : World) (k : String) (d : FnDecl) :=
  w.bySource.val.2.1.get.2.getD k 0 == 1 &&
    (w.bySource.val.1 k).any fun e => matchesDecl e.decl d

private theorem keep (xs : Entries) (k d)
    (one : (xs.map Prod.fst).count k = 1)
    (same : (xs.lookup k).any (fun e => matchesDecl e.decl d) = true) :
    xs.map (replaceDecl k d) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,e⟩
    by_cases eq : a = k
    · subst a
      simp [matchesDecl_eq] at same
      simp at one
      rw [List.map_cons,show replaceDecl k d (k,e) = (k,e) by simp [replaceDecl,← same]]
      congr 1
      conv => rhs; rw [← List.map_id xs]
      apply List.map_congr_left
      intro p hp
      have ne : p.1 ≠ k := by
        intro h
        have mem : k ∈ xs.map Prod.fst := h ▸ List.mem_map_of_mem (f := Prod.fst) hp
        exact (Nat.lt_irrefl _ (one ▸ List.count_pos_iff.mpr mem)).elim
      simp [replaceDecl,ne]
    · simp [eq] at one
      simp [List.lookup_cons,show (k == a) = false by simp [Ne.symm eq]] at same
      simp [replaceDecl,eq,show xs.map (replaceDecl k d) = xs from ih one same]

private def retryFast (w : World) (k : String) (d : FnDecl) :=
  if unchanged w k d then w else LoadIndex.functions (retry w k d)

@[csimp] theorem retry_eq : @retry = @retryFast := by
  funext w k d
  unfold retryFast
  split
  · rename_i h
    simp only [unchanged,w.bySource.property,sources,sourceIndex,Thunk.get,Names.get_count,
      Bool.and_eq_true,beq_iff_eq] at h
    have e := keep w.fns k d h.1 (by
      have q := h.2
      revert q; cases w.fns.lookup k <;> exact id)
    let assign := fun xs => {w with fns := xs, bySource := ⟨_,rfl⟩}
    change assign _ = w
    rw [e]
    unfold assign
    rw [show (⟨_,rfl⟩ : {x // x = sources w.fns}) = w.bySource from Subtype.ext w.bySource.property.symm]
    cases w; rfl
  · rw [LoadIndex.functions_eq]

end Surface.EntryState
