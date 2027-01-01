import Yuta.Ownership_Memory_Connect

/-! The direct deallocator does not project Box.refs. It preserves both
failure cases. Both machines use exactly the same instruction decoder. -/
namespace Yuta.Memory
open Model

def direct (h : Heap) (i : Nat) : Result (Heap × Bool) :=
  match h[i]? with
  | none => .error .bounds
  | some none => .error (.doubleFree i)
  | some (some _) => .ok (h.set i none,true)

def freeAt (blind : Nat → Bool) (h : Heap) : Free :=
  fun i => if blind i then direct h i else release h i

def fastAdvance (blind : Nat → Bool) (s : Frame) :=
  advanceWith (freeAt blind s.heap)
    (fun f => executeWith (unpackWith (freeAt blind s.heap) f.heap) f) s

def fastStep (blind : Nat → Bool) : State → State
  | .active s => match fastAdvance blind s with
    | .ok t => t
    | .error e => .failed e
  | s => s

theorem freeAt_eq {blind : Nat → Bool} {h : Heap}
    (ok : ∀ i b, cell h i = some b → blind i = true → b.refs = none) :
    freeAt blind h = release h := by
  funext i
  unfold freeAt
  split
  · rename_i hit
    cases z : h[i]? with
    | none => simp [direct,release,z]; rfl
    | some c =>
      cases c with
      | none => simp [direct,release,z]; rfl
      | some b =>
        have eq := ok i b (by simp [cell,z]) hit
        simp [direct,release,z,eq]; rfl
  · rfl

theorem fastStep_eq {blind : Nat → Bool} {s : State}
    (ok : ∀ i b, cell (heapOf s) i = some b → blind i = true → b.refs = none) :
    fastStep blind s = step s := by
  cases s with
  | active s =>
    have eq : fastAdvance blind s = advance s := by
      unfold fastAdvance
      rw [freeAt_eq (h := s.heap) ok]
      unfold advance advanceWith
      cases s.pending with
      | cons => rfl
      | nil => cases s.code <;> rfl
    simp only [fastStep,eq,step]; rfl
  | _ => rfl

def fastRun (blind : Nat → Bool) (p : Program) : Nat → State
  | 0 => init p
  | n+1 => fastStep blind (fastRun blind p n)

theorem directAgreement {s t p} (own : Owned s t p) :
    ∃ terms τ, (∀ n, HeapTyped s p (heapOf (run n (init p))) terms τ) ∧
      ∀ blind : Nat → Bool, (∀ i, blind i = true → ¬ shareAt s τ i) →
        ∀ n, fastRun blind p n = run n (init p) := by
  obtain ⟨terms,τ,_,q⟩ := own
  refine ⟨terms,τ,fun n => (q n).1,?_⟩
  intro blind tags n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fastRun,ih,run_add]
    exact fastStep_eq (fun i b e z => ((q n).2.2 i b e (tags i z)).1)

end Yuta.Memory
