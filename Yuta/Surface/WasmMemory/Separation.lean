import Yuta.Surface.WasmMemory.NoFault
namespace Surface.Wasm.Memory.Path

def Internal (xs : Bank) := ∀ x ∈ xs, x.privateCell = true

theorem Tree.internal {defs start k p xs} (d : Tree defs start k p xs) : Internal xs := by
  apply Tree.rec (motive_1 := fun _ _ ys _ => Internal ys)
    (motive_2 := fun _ _ ys _ => Internal ys) (t := d)
  · simp [Internal]
  · intro _ _ _ _ _ _ _ _ _ _ _ own _ ih; simp [Internal,own] at ih ⊢; exact ih
  · intro _ _ _ _ _ _ own _ ih; simp [Internal,own] at ih ⊢; exact ih
  · simp [Internal]
  · intros; assumption
  · intro _ _ _ _ _ _ _ _ h t x m
    exact (List.mem_append.mp m).elim (h x) (t x)

theorem Roots.internal {defs u rs xs} (d : Roots defs u rs xs) : Internal xs := by
  induction d with
  | nil => simp [Internal]
  | cons tree _ _ ih =>
    intro x m
    exact (List.mem_append.mp m).elim (tree.internal x) (ih x)

theorem shared_apart {h : Heap} {a : Pool.Facts} {u : View} {defs ns}
    (good : Good h) (back : Backed h ns) (f : Forest defs u a ns) :
    ∃ used, Roots defs u a.roots used ∧ (used.map Cell.ptr).Nodup ∧
      ∀ x ∈ used, ∀ y ∈ ns, y.privateCell = false → Apart x.ptr x.width y.ptr y.width := by
  obtain ⟨xs,ys,d,p⟩ := f
  have nd := (p.map Cell.ptr).nodup_iff.mpr back.unique
  rw [List.map_append] at nd
  refine ⟨xs,d,nd.sublist (List.sublist_append_left _ _),?_⟩
  intro x m y n shared
  have right : y ∈ ys := by
    rcases List.mem_append.mp (p.mem_iff.mpr n) with l | r
    · rw [d.internal _ l] at shared; contradiction
    · exact r
  have ne : x.ptr ≠ y.ptr := by
    intro eq
    have both := List.pairwise_append.mp nd
    exact both.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem right) eq
  obtain ⟨px,wx,_⟩ := (back.valid x (p.mem_iff.mp (List.mem_append_left _ m))).live
  obtain ⟨py,wy,_⟩ := (back.valid y n).live
  rw [← wx,← wy]
  exact good.separate _ _ (by rwa [wx]) (by rwa [wy]) ne

end Surface.Wasm.Memory.Path
