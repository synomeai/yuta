import Yuta.Surface.WasmMemory.Block
import Yuta.Surface.WasmMemory.Prefix
namespace Surface.Wasm.Memory.Path
open Pool

theorem population_blocks : ChecksBlocks populatedIns nonemptyBranches :=
  checksBlocks_of_singleton fun ins _ _ => by cases ins <;> simp [blockOK,populatedIns,nonemptyBranches]

theorem populated_of_check {ts : Types} {f : Body} {sig : Signature} {n : Nat}
    (h : nonemptyBranches n (tasks (f.code,f.last)) = true) : Populated ts f sig := by
  intro a k d
  have check : ∃ fuel, nonemptyBranches fuel k = true := by
    induction d with
    | start => exact ⟨_,h⟩
    | atom prev e ih =>
      obtain ⟨_|n,q⟩ := ih
      · contradiction
      rename_i a k i b
      cases i with
      | switch => contradiction
      | set | call | callPtr => exact ⟨n,q⟩
    | choose _ hit _ ih =>
      obtain ⟨_|n,q⟩ := ih
      · contradiction
      simp only [nonemptyBranches,Bool.and_eq_true] at q
      exact ⟨_,population_blocks.arm q.1.2 hit (fuel := n+1) (by exact q.2)⟩
    | endCase _ hit _ ih =>
      obtain ⟨_|n,q⟩ := ih
      · contradiction
      simp only [nonemptyBranches,Bool.and_eq_true] at q
      exact ⟨n,List.all_eq_true.mp q.2 _ (List.mem_of_getElem? hit)⟩
    | join _ _ ih =>
      obtain ⟨_|n,q⟩ := ih
      · contradiction
      exact ⟨n,q⟩
  obtain ⟨_|fuel,q⟩ := check
  · contradiction
  split <;> try trivial
  all_goals intro e; subst_vars; simp [nonemptyBranches] at q

end Surface.Wasm.Memory.Path
