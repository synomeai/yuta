import Yuta.Surface.WasmMemory.Unbox
import Yuta.Surface.WasmMemory.Contracts
import Yuta.Surface.WasmMemory.Recorded

namespace Surface.Wasm.Memory.Path.LinearIR.Rows
open Pool

inductive Phase where
  | memo (r i src : Nat)
  | target (r : Nat) (allowed : List (Word × Nat)) (n : Nat)
  | pending (r v : Nat) (rows : List Row)
  | active (r v j : Nat) (row : Row)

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
      refine ih (s := Path.bind s v y.1 y.2) (vals := ys) ?_ (fun _ m => words _ (by simp [m]))
      intro q
      by_cases e : q = v
      · subst q; simpa [Path.bind,put_at] using words y (by simp)
      · simpa [Path.bind,put_ne e] using small q

theorem make_bounds {args : List Operand} {key : Option String}
    (g : Good s.heap) (small : Bounds s) (pos : 0 < args.length) (size : args.length < limit)
    (ok : setExp c s d (.make args key) = .ok t) :
    t.heap.start = s.heap.start ∧ Bounds t := by
  simp only [setExp,build,next] at ok
  split at ok <;> try contradiction
  next h p e =>
    cases ok
    refine ⟨(make_layout e).2,?_⟩
    intro q
    by_cases eq : q = d
    · subst q
      have live := (make_frame g e).1
      have valid : 0 < h.width p := by
        have effect := make_safe (xs := args.map fun op => (eval s op).1) g
          (by simpa using pos) (by simpa using size) true c.grow
        rw [e] at effect
        rw [effect.1.2.1.1.2.1]
        exact effect.1.2.1.1.1
      simp only [Path.bind,put_at]
      exact Nat.lt_trans (live.range valid).2 (by decide)
    · simpa [Path.bind,put_ne eq,barrier] using small q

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
