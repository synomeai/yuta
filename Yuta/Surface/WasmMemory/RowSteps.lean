import Yuta.Surface.WasmMemory.Unbox
import Yuta.Surface.WasmMemory.Contracts

namespace Surface.Wasm.Memory.Path.LinearIR.Rows
open Pool

variable {ts : Types} {a b : Facts} {s t : State} {ns : Bank}
    {c : Context} {api : Interface} {r v i j d : Nat} {k : Option String}

theorem scan_read (field : a.fields.lookup d = some (r,8*(i+1),k))
    (ok : scan ts a (.set d (.load (.var r) (8*(i+1)))) = .ok b) :
    b.roots = addField a.roots d k := by
  simp only [scan,field] at ok
  cases k <;> simp [Facts.bind] at ok
  · cases ok; rfl
  · split at ok <;> cases ok
    rfl

theorem scan_open {key : String} (root : a.roots.lookup r = some (.cell key))
    (ok : scan ts a (.set v (.tag (.var r))) = .ok b) :
    b.roots = a.roots.filter (·.1 != r) := by
  rcases scan_tag ok with h | ⟨_,_,_,_,rfl⟩
  · simp [Facts.scalar,root] at h
  · rfl

def Bounds (s : State) := ∀ q, s.val q < modulus

namespace Multi
variable {defs : Shapes} {row : Row} {ys : List Value} {xs : Bank}

theorem bind_bound {x g : Nat} (small : Bounds s) (lt : x < modulus) :
    Bounds (Path.bind s d x g) := by
  intro q
  by_cases e : q = d
  · subst q; simpa [Path.bind,put_at] using lt
  · simpa [Path.bind,put_ne e] using small q

theorem install {ds : List Nat} {rs out : List (Nat × Root)} {rest : Bank}
    (small : Bounds s) (ok : attach ds row rs = some out)
    (given : Tuple (layout defs) s.heap.start ns (row.map erased) ys xs)
    (roots : Roots defs (view s) rs rest) (sub : rest ⊆ ns)
    (lin : Linear s.heap.entry (xs ++ rest)) :
    Bounds (assign s ds ys) ∧ ∃ zs, Roots defs (view (assign s ds ys)) out zs ∧
      zs ⊆ ns ∧ Linear s.heap.entry zs := by
  induction ds generalizing row rs rest s ys xs with
  | nil =>
    cases row <;> try contradiction
    cases ok; cases given
    exact ⟨small,_,roots,sub,lin⟩
  | cons d ds ih =>
    cases row with
    | nil => contradiction
    | cons k ks =>
      simp only [attach] at ok
      split at ok <;> try contradiction
      next fresh =>
        cases given with
        | @cons _ y left _ vs right field tail =>
          let z := Path.bind s d y.1 y.2
          have bound : Bounds z := bind_bound small field.bound
          have keep : Roots defs (view z) rs rest := by
            refine roots_keep (D := layout defs) roots rfl ?_
            intro q k m
            have ne : q ≠ d := fun e => fresh (e ▸ List.mem_map_of_mem (f := Prod.fst) m)
            exact ⟨put_ne ne _ _,put_ne ne _ _⟩
          have tree := field.shape
          cases k with
          | none =>
            change left = [] at tree
            subst left; exact ih bound ok tail keep sub lin
          | some key =>
            change Tree defs s.heap.start (.cell key) y.1 left at tree
            apply ih (s := z) (rest := left ++ rest) bound ok tail _ (List.append_subset.mpr ⟨field.present,sub⟩)
            · apply linear_perm _ lin
              rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
            · refine .cons ?_ ?_ keep
              · simpa only [view,z,Path.bind,put_at] using tree
              · simpa only [view,z,Path.bind,put_at] using field.current

end Multi

theorem assign_bounds {ds : List Nat} {xs : List Operand} (small : Bounds s) :
    Bounds (assign s ds (xs.map (eval s))) := by
  have words : ∀ y ∈ xs.map (eval s), y.1 < modulus := by
    intro y m
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp m
    cases op with
    | var => exact small _
    | const n => exact (word n).isLt
  generalize xs.map (eval s) = vals at *
  induction ds generalizing s vals with
  | nil => exact small
  | cons v ds ih =>
    cases vals with
    | nil => exact small
    | cons y ys =>
      exact ih (s := Path.bind s v y.1 y.2) (vals := ys) (Multi.bind_bound small (words y (by simp)))
        (fun _ m => words _ (by simp [m]))

theorem make_bounds {args : List Operand} {key : Option String}
    (g : Good s.heap) (small : Bounds s) (pos : 0 < args.length) (size : args.length < limit)
    (ok : setExp c s d (.make args key) = .ok t) :
    t.heap.start = s.heap.start ∧ Bounds t := by
  simp only [setExp,build,next] at ok
  split at ok <;> try contradiction
  next h p e =>
    cases ok
    refine ⟨(make_layout e).2,Multi.bind_bound (s := {barrier s with heap := h}) small ?_⟩
    have made := make_safe (xs := args.map fun op => (eval s op).1) g
      (by simpa using pos) (by simpa using size) true c.grow
    rw [e] at made
    have width : 0 < h.width p := made.1.2.1.1.2.1.symm ▸ made.1.2.1.1.1
    exact Nat.lt_trans (made.1.1.range width).2 (by decide)

theorem arm_roots {count : Nat} {w : Operand} (e : Pool.arm ts a w count j = .ok b) :
    b.roots = a.roots := by
  unfold Pool.arm at e
  split at e
  · split at e
    · dsimp only at e
      split at e <;> try contradiction
      split at e <;> try contradiction
      obtain ⟨_,_,u⟩ := test_bind e
      cases u; rfl
    · cases e; rfl
  · cases e; rfl

theorem actual_arm {α : Type} {cs : List α} {rows : List Row} {row : Row}
    (size : cs.length = rows.length) (hit : rows[s.val v]? = some row) :
    branch cs.length (eval s (.var v)).1 = s.val v := by
  have h := (List.getElem?_eq_some_iff.mp hit).choose
  change min (s.val v) (cs.length-1) = s.val v
  omega

end Surface.Wasm.Memory.Path.LinearIR.Rows
