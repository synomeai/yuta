import Yuta.Surface.WasmMemory.Block
import Yuta.Surface.WasmMemory.Prefix
namespace Surface.Wasm.Memory.Path
open Pool

theorem population_prepend {code : List Ins} {rest : List Task} {fuel : Nat}
    (prefixOk : blockOK populatedIns code = true)
    (ok : nonemptyBranches fuel rest = true) :
    nonemptyBranches (fuel + code.length) (code.map Task.ins ++ rest) = true := by
  induction code with
  | nil => exact ok
  | cons ins code ih =>
    cases ins <;> simp only [blockOK,populatedIns,Bool.and_eq_true] at prefixOk <;>
      simp only [List.map_cons,List.cons_append,List.length_cons,Nat.add_succ,nonemptyBranches,Bool.and_eq_true] <;>
      first | exact ih prefixOk.2 | exact ⟨prefixOk.1,ih prefixOk.2⟩ | exact ⟨prefixOk.1.2,ih prefixOk.2⟩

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
      exact ⟨_,population_prepend (arm_ok q.1.2 hit) (fuel := n+1) (by exact q.2)⟩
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
