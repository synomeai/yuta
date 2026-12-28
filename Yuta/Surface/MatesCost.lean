import Yuta.Surface.Mates

/-! Charge an edge when it is put on the queue or copied to the transpose.
Each row in the search result records exactly one expansion and its edges. -/
namespace Surface.Names
open Std

def edges (rs : List Row) := (rs.map fun r => r.2.length).sum

def volume (next : String → List String) (xs : List String) :=
  (xs.map fun x => (next x).length).sum

theorem edges_rows (next xs) : edges (rows next xs) = volume next xs := by
  simp [edges,rows,volume,Function.comp_def]

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all [Nat.add_left_comm]

theorem search_le (next roots domain) :
    edges (search next roots domain) ≤ volume next domain := by
  rw [search_eq,edges_rows]
  induction roots, domain using walk.induct next with
  | case1 => simp [walk,volume]
  | case2 rest x xs h ih =>
    have e := sum_perm ((List.perm_cons_erase h).map (fun y => (next y).length))
    unfold volume at *
    rw [walk,dite_eq_left h,e,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add_left ih _
  | case3 rest x xs h ih => rwa [walk,dite_eq_right h]

def mass (g : Graph) (xs : List String) := volume (fun x => g.getD x []) xs

theorem insert_le (g : Graph) (x y : String) (xs : List String) (nd : xs.Nodup) :
    mass (g.insert y (x :: g.getD y [])) xs ≤ mass g xs + 1 := by
  suffices h : mass (g.insert y (x :: g.getD y [])) xs =
      mass g xs + if y ∈ xs then 1 else 0 by rw [h]; split <;> omega
  induction xs with
  | nil => simp [mass,volume]
  | cons a as ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have step := ih nd
    unfold mass volume at *
    rw [List.map_cons,List.sum_cons,step,List.map_cons,List.sum_cons]
    by_cases e : y = a
    · subst y; simp [no,Nat.add_assoc,Nat.add_comm]
    · simp [HashMap.getD_eq_getD_getElem?,HashMap.getElem?_insert,e,Nat.add_assoc]

theorem add_le (x g ys xs) (nd : List.Nodup xs) :
    mass (addEdges x g ys) xs ≤ mass g xs + ys.length := by
  induction ys generalizing g with
  | nil => simp [addEdges]
  | cons y ys ih =>
    rw [addEdges,List.length_cons]
    have a := ih (g.insert y (x :: g.getD y []))
    have b := insert_le g x y xs nd
    omega

theorem back_le (rs xs) (nd : List.Nodup xs) : volume (back rs) xs ≤ edges rs := by
  change mass (transpose rs) xs ≤ edges rs
  induction rs with
  | nil =>
    induction xs <;> simp_all [edges,transpose,mass,volume]
  | cons p ps ih =>
    obtain ⟨x,ys⟩ := p
    rw [transpose]
    have h := add_le x (transpose ps) ys xs nd
    change _ ≤ ys.length + edges ps
    omega

def countedBack (rs : List Row) (base : String) : List String × Nat :=
  let xs := rs.map Prod.fst
  if xs.contains base then
    let g := transpose rs
    let bs := search (fun y => g.getD y []) [base] (counts xs).keys
    (bs.map Prod.fst,edges rs + edges bs)
  else ([],0)

theorem countedBack_eq (rs base) :
    (countedBack rs base).1 = returning rs base ∧ (countedBack rs base).2 ≤ 2 * edges rs := by
  unfold countedBack returning
  dsimp only
  split
  · have h := Nat.le_trans (search_le (back rs) [base] (counts (rs.map Prod.fst)).keys)
      (back_le rs _ HashMap.nodup_keys)
    simp only [back] at h
    exact ⟨rfl,by dsimp only; omega⟩
  · exact ⟨rfl,Nat.zero_le _⟩

def counted (next : String → List String) (domain : List String) (base : String) :
    List String × Nat :=
  let roots := next base
  if roots.all (· == base) then ([],roots.length) else
    let rs := search (fun k => if k == base then roots else next k) roots domain
    let r := countedBack rs base
    (selectMates base rs r.1,roots.length + roots.length + edges rs + r.2)

theorem counted_eq (next domain base) :
    (counted next domain base).1 = mates next domain base := by
  simp only [counted,mates]
  split
  · rfl
  · rw [(countedBack_eq ..).1]

theorem counted_le (next domain base) :
    (counted next domain base).2 ≤ 2 * (next base).length + 3 * volume next domain := by
  simp only [counted,cached]
  split
  · dsimp only; omega
  · have h := (countedBack_eq (search next (next base) domain) base).2
    have e := search_le next (next base) domain
    dsimp only
    omega

theorem group_cost (w : World) (owner base : String) :
    let m := index w.fns
    let next := references w.fillers owner (fun k => m[k]?) (fun k => m[k]?.isSome) sourceRefs
    let domain := w.fns.map Prod.fst
    let r := counted next domain base
    r.1 = group w owner base ∧ r.2 ≤ 5 * volume next domain := by
  intro m next domain r
  refine ⟨counted_eq .., Nat.le_trans (counted_le next domain base) ?_⟩
  have h : (next base).length ≤ volume next domain := by
    by_cases a : base ∈ domain
    · unfold volume
      rw [sum_perm ((List.perm_cons_erase a).map (fun y => (next y).length))]
      simp
    · have absent : w.fns.lookup base = none := by
        simp only [domain,List.mem_map] at a
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        simp only [bne_iff_ne]
        exact fun e => a ⟨p,hp,e.symm⟩
      simp [next,references,m,index_eq,absent]
  omega

end Surface.Names
