import Yuta.Surface.WasmMemory.Layout

namespace Surface.Wasm.Memory

-- Wasm.lean:942-948. Rewind mutable globals, keeping storage and pages.
-- The host must discard its roots. Advance ghost epochs to reject old reads.
def reset (s : Heap) : Heap :=
  {s with
    top := s.base
    entry := s.base
    head := fun _ => 0
    width := fun _ => 0
    free := fun _ => []
    outside := fun _ => false
    epoch := fun p => s.epoch p + 1}

-- These conditions still hold when a failed grow has advanced top.
structure ImageFits (s : Heap) : Prop where
  start : 0 < s.start
  table : s.start ≤ s.base
  aligned : s.base % 8 = 0
  room : s.base ≤ s.pages * page
  bound : s.pages ≤ 65536

theorem reset_good {s : Heap} (a : ImageFits s) : Good (reset s) := by
  refine ⟨a.start,a.table,Nat.le_refl _,Nat.le_refl _,a.aligned,a.room,a.bound,
    ?_,?_,?_,?_,?_,?_⟩ <;> simp [reset,Links]

theorem reset_after_trap {s t : Heap} {n : Nat} {g : Grow}
    (a : ImageFits s) (e : alloc s n g = .trap t) :
    Good (reset t) ∧ (reset t).mem = s.mem ∧ (reset t).pages = s.pages := by
  unfold alloc at e
  dsimp only at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  split at e <;> cases e
  exact ⟨reset_good ⟨a.start,a.table,a.aligned,a.room,a.bound⟩,rfl,rfl⟩

theorem small_tag {j count : Nat} (lt : j < count) : j < dataStart count := by
  unfold dataStart
  omega

end Surface.Wasm.Memory
