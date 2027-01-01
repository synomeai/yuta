import Yuta.Ownership_Regions

namespace AutoRegion.TailDPS
open Regions

-- The destination is reserved for this activation. A nested call may
-- write to another private box. 'done' has no continuation.
inductive Body (dst : Ref) where
  | done (node : Node)
  | load (p : Ref) (next : Option Node → Body dst)
  | store (p : Ref) (node : Node) (other : p ≠ dst) (next : Body dst)

inductive Event where
  | load (p : Ref)
  | store (p : Ref)

variable {h : Heap} {dst fresh p : Ref} {n : Node}

-- Direct stores versus a by-value return followed by a single store.
def run (to : Ref) (h : Heap) : Body dst → List Event × Heap
  | .done value => ([.store to], add h to value)
  | .load q k =>
    let r := run to h (k (h q))
    (.load q :: r.1,r.2)
  | .store q v _ k =>
    let r := run to (add h q v) k
    (.store q :: r.1,r.2)

structure Pending where
  log : List Event
  heap : Heap
  value : Node

def prepare (h : Heap) : Body dst → Pending
  | .done v => ⟨[],h,v⟩
  | .load q k =>
    let r := prepare h (k (h q))
    {r with log := .load q :: r.log}
  | .store q v _ k =>
    let r := prepare (add h q v) k
    {r with log := .store q :: r.log}

theorem lastWrite (b : Body dst) (h : Heap) :
    let r := prepare h b
    Event.store dst ∉ r.log ∧ r.heap dst = h dst ∧
      ∀ to, run to h b = (r.log ++ [.store to], add r.heap to r.value) := by
  induction b generalizing h with
  | done => exact ⟨by simp [prepare],rfl,fun _ => rfl⟩
  | load q k ih =>
    obtain ⟨avoid,same,runEq⟩ := ih (h q) h
    exact ⟨by simp [prepare,avoid],same,fun to => by simp [prepare,run,runEq]⟩
  | store q v ne k ih =>
    obtain ⟨avoid,same,runEq⟩ := ih (add h q v)
    exact ⟨by simp [prepare,avoid,Ne.symm ne],by simpa [prepare,add,Ne.symm ne] using same,
      fun to => by simp [prepare,run,runEq]⟩

end AutoRegion.TailDPS
