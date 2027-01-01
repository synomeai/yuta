import Yuta.Surface_WasmMemory_NoFault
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
    ∃ used, Roots defs u a.roots used ∧ Linear u.entry used ∧
      ∀ x ∈ used, ∀ y ∈ ns, y.privateCell = false → Apart x.ptr x.width y.ptr y.width := by
  obtain ⟨xs,d,sub,nd⟩ := f
  refine ⟨xs,d,nd,?_⟩
  intro x m y n shared
  have ne : x.ptr ≠ y.ptr := by
    intro eq
    rw [← bank_unique back.unique (sub m) n eq,d.internal _ m] at shared
    contradiction
  obtain ⟨px,wx,_⟩ := (back.valid x (sub m)).live
  obtain ⟨py,wy,_⟩ := (back.valid y n).live
  rw [← wx,← wy]
  exact good.separate _ _ (by rwa [wx]) (by rwa [wy]) ne

end Surface.Wasm.Memory.Path
