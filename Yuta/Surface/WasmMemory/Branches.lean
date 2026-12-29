import Yuta.Surface.WasmMemory.Prefix
namespace Surface.Wasm.Memory.Path
open Pool

def nonemptyBranches : Nat → List Task → Bool
  | 0,_ => false
  | n+1,.ins (.switch _ cs ds)::rest =>
    !cs.isEmpty && cs.all fun (code,ys) =>
      nonemptyBranches n (code.map Task.ins ++ .join ds ys :: rest)
  | n+1,.ins _::rest | n+1,.join ..::rest => nonemptyBranches n rest
  | n+1,[.last (.switch _ cs)] =>
    !cs.isEmpty && cs.all fun block => nonemptyBranches n (tasks block)
  | _,_ => true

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
    | choose _ hit _ ih | endCase _ hit _ ih =>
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
