import Yuta.Surface.WasmMemory.History
namespace Surface.Wasm.Memory.Path
open Pool

variable {a b : Facts} {ts : Types} {v r j : Nat} {s : State} {k : List Task}

theorem arm_history {w : Operand} {count : Nat}
    (e : Pool.arm ts a w count j = .ok b) : History a b := by
  unfold Pool.arm at e
  split at e
  · split at e
    · dsimp only at e
      split at e
      · split at e
        · obtain ⟨_,_,u⟩ := test_bind e
          cases u
          exact ⟨List.Subset.refl _,fun _ h => h⟩
        · contradiction
      · contradiction
    · cases e; exact .refl _
  · cases e; exact .refl _

theorem scan_tag (e : scan ts a (.set v (.tag (.var r))) = .ok b) :
    (a.scalar (.var r) = true ∧ b = {a with log := .lookAt v :: a.log}) ∨
    ∃ key rows, a.roots.lookup r = some (.cell key) ∧ ts.defs.lookup key = some rows ∧
      b = {a.retire r (.openCell ⟨v,r,rows.map fun row => if row.isEmpty then 0 else row.length+1⟩)
        with opened := (v,r,rows)::a.opened} := by
  simp only [scan] at e
  split at e
  · cases e; exact .inl ⟨by assumption,rfl⟩
  split at e
  · split at e
    · split at e
      · cases e
        exact .inr ⟨_,_,by assumption,by assumption,rfl⟩
      · contradiction
    · contradiction
  · contradiction

theorem barrier_history (a : Facts) : History a a.barrier :=
  ⟨List.Subset.refl _,fun _ h => h⟩

theorem scan_history {i : Ins} (e : scan ts a i = .ok b) : History a b := by
  unfold scan at e
  split at e
  · rename_i v r
    rcases scan_tag (ts := ts) (a := a) (v := v) (r := r) (b := b) e with z | z
    · rw [z.2]; exact ⟨fun _ m => List.mem_cons_of_mem _ m,fun _ h => h⟩
    · obtain ⟨key,rows,_,_,rfl⟩ := z
      have h := retire_history a r (.openCell ⟨v,r,rows.map fun row => if row.isEmpty then 0 else row.length+1⟩)
      exact ⟨h.log,h.dead⟩
  · split at e
    · dsimp only at e
      split at e
      · split at e
        · cases e; exact .refl _
        · exact bind_history e
      · contradiction
    · contradiction
  · split at e
    · cases e; exact .refl _
    · contradiction
  · dsimp only at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    obtain ⟨t,m,d⟩ := test_bind e
    exact ((move_history m).trans (barrier_history t)).trans (bind_history d)
  · dsimp only at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    obtain ⟨t,m,d⟩ := test_bind e
    exact ((move_history m).trans (barrier_history t)).trans (bind_history d)
  · split at e <;> try contradiction
    obtain ⟨t,m,d⟩ := test_bind e
    exact ((move_history m).trans (barrier_history t)).trans (row_history d)
  · split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    have z := row_history e
    exact (retire_history _ _ _).trans ((barrier_history _).trans z)
  all_goals contradiction

theorem audit_history (e : audit ts a s k = .ok b) : History a b := by
  unfold audit at e
  split at e
  · exact arm_history e
  · exact scan_history e
  · exact rename_history e
  · exact arm_history e
  · contradiction

theorem finish_history {id : Nat} {xs : List Operand} {result : Row}
    (e : finish ts a result id xs = .ok b) : History a b := by
  unfold finish at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  exact move_history e

theorem close_history {id : Nat} {last : Last} {result : Row}
    (e : close ts id result a last = .ok b) : History a b := by
  cases last with
  | give => exact move_history e
  | again | call => exact finish_history e
  | _ => contradiction

theorem replay_log {c : Context} {p : Policy} {u : State} {x : Exit}
    (e : Replay c p a s k u x) : ∃ es ∈ p.logs, ∀ ev ∈ a.log, ev ∈ es := by
  induction e with
  | stop _ ok _ m =>
    exact ⟨_,m,fun _ h => List.mem_reverse.mpr ((close_history ok).log h)⟩
  | more _ ok _ ih =>
    obtain ⟨es,m,sub⟩ := ih
    exact ⟨es,m,fun _ h => sub _ ((audit_history ok).log h)⟩

end Surface.Wasm.Memory.Path
