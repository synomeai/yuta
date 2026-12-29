import Yuta.Surface.WasmMemory.Constructing
import Yuta.Surface.WasmMemory.Opening
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {defs : Shapes} {start i : Nat} {row : Row} {ws : List Word} {xs : Bank}
    {key : String} {w : Word}

-- Selecting an owned field takes that subtree out of the residual row.
-- A second selection of this index is impossible since the entry becomes none.
theorem extract (cs : Children defs start row ws xs)
    (kind : row[i]? = some (some key)) (wordAt : ws[i]? = some w) :
    ∃ ys zs, Tree defs start (.cell key) w.val ys ∧
      Children defs start (row.set i none) ws zs ∧ (ys ++ zs).Perm xs := by
  induction row generalizing ws xs i with
  | nil => contradiction
  | cons k row ih =>
    cases i with
    | zero =>
      simp at kind wordAt
      subst k
      cases cs with
      | child h rest =>
        cases wordAt
        exact ⟨_,_,h,.skip rest,.refl _⟩
    | succ i =>
      cases cs with
      | skip rest =>
        obtain ⟨_,_,tr,t,p⟩ := ih rest kind wordAt
        exact ⟨_,_,tr,.skip t,p⟩
      | @child _ _ _ left _ _ h rest =>
        obtain ⟨ys,zs,tr,t,p⟩ := ih rest kind wordAt
        refine ⟨ys,left ++ zs,tr,.child h t,?_⟩
        rw [← List.append_assoc]
        exact (List.perm_append_comm.append_right zs).trans
          (by rw [List.append_assoc]; exact p.append_left _)

variable {D : Layout} {ns ss : Bank} {rs : List (Nat × Root)} {s : State} {v : Nat}

theorem tree_head {x : Cell} {p : Nat} (tr : Tree defs start (.cell key) p (x::xs)) :
    p = x.ptr := by cases tr; rfl

theorem extract_local {extra : Bank} (stock : Stock D (view s) ns ss rs (xs ++ extra))
    (cs : Children D.defs s.heap.start row ws xs) (back : Backed s.heap ns)
    (kind : row[i]? = some (some key)) (wordAt : ws[i]? = some w) (fresh : FreshName rs v) :
    ∃ left, Children D.defs s.heap.start (row.set i none) ws left ∧
      Stock D (view (Path.bind s v w.val (s.heap.epoch w.val))) ns ss
        ((v,.cell key)::rs) (left ++ extra) := by
  obtain ⟨ys,zs,tr,rem,p⟩ := extract cs kind wordAt
  obtain ⟨rest,t,m,lin⟩ := stock.rest
  have inc : ys ++ zs ⊆ ns := fun _ h => stock.present (List.mem_append_left _ (p.mem_iff.mp h))
  have use := (List.append_subset.mp inc).1
  let z := view (Path.bind s v w.val (s.heap.epoch w.val))
  have cur : ∀ x tail, ys = x::tail → x.gen = z.gen v := by
    intro x tail e
    subst ys
    change x.gen = put s.gen v (s.heap.epoch w.val) v
    rw [put_at,tree_head tr]
    exact (back.valid _ (use (by simp))).gen
  have keep : Roots D.defs z rs rest := by
    refine roots_keep (D := D) t rfl ?_
    intro q k h; exact ⟨put_ne (fresh q k h) _ _,put_ne (fresh q k h) _ _⟩
  refine ⟨zs,rem,stock.shared,stock.publicCells,
    List.append_subset.mpr ⟨(List.append_subset.mp inc).2,(List.append_subset.mp stock.present).2⟩,
    ys ++ rest, .cons ?_ cur keep,List.append_subset.mpr ⟨use,m⟩,?_⟩
  · simpa only [view,Path.bind,put_at] using tr
  · apply linear_perm _ lin
    rw [← List.append_assoc]
    apply List.Perm.append_right
    exact List.perm_append_comm.trans (by rw [← List.append_assoc]; exact p.append_right _)

end Surface.Wasm.Memory.Path.LinearIR
