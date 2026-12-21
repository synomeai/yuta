import K93.Link

namespace Yuta.K93
open K92

-- Exclusive reservation model. Grants come from the deployment, not
-- from source modules. Missing entries are different from pure exports.
structure Lease where
  world : Nat
  location : Nat
  epoch : Nat
  deriving DecidableEq, BEq, Repr

structure World where
  id : Nat
  current : Nat → Option Nat
  held : List Nat := []

abbrev Grants := Key → Option (List Lease)
inductive Failure where
  | link (reason : Problem)
  | undeclared (key : Key)
  | foreignWorld (lease : Lease)
  | stale (lease : Lease)
  | busy (lease : Lease)
  deriving BEq, Repr

def Allowed (w : World) (x : Lease) :=
  x.world = w.id ∧ w.current x.location = some x.epoch ∧ x.location ∉ w.held

def reserve (w : World) (x : Lease) : Except Failure World :=
  if x.world ≠ w.id then .error (.foreignWorld x)
  else if w.current x.location ≠ some x.epoch then .error (.stale x)
  else if x.location ∈ w.held then .error (.busy x)
  else .ok {w with held := x.location :: w.held}

theorem reserveExact (w : World) (x : Lease) (v : World) :
    reserve w x = .ok v ↔ Allowed w x ∧ v = {w with held := x.location :: w.held} := by
  unfold reserve Allowed
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all [eq_comm]

def acquire : World → List Lease → Except Failure World
  | w,[] => .ok w
  | w,x::xs => (reserve w x).bind fun v => acquire v xs

theorem covered (w : World) (xs : List Lease) (v : World) (h : acquire w xs = .ok v) :
    v.held = (xs.map Lease.location).reverse ++ w.held ∧
    (∀ x ∈ xs, x.world = w.id ∧ w.current x.location = some x.epoch) ∧
    (w.held.Nodup → v.held.Nodup) := by
  induction xs generalizing w with
  | nil =>
    cases h
    exact ⟨rfl,by simp,id⟩
  | cons x xs ih =>
    rw [acquire] at h
    cases e : reserve w x with
    | error => rw [e] at h; contradiction
    | ok t =>
      rw [e] at h
      obtain ⟨⟨a,b,c⟩,rfl⟩ := (reserveExact _ _ _).mp e
      obtain ⟨d,g,u⟩ := ih _ h
      refine ⟨?_,?_,fun good => u (List.nodup_cons.mpr ⟨c,good⟩)⟩
      · simp [d]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|m
        · exact ⟨a,b⟩
        · exact g z m

def admit (w : World) (g : Grants) (ks : List Key) : Except Failure World := do
  let xs ← ks.mapM fun k =>
    match g k with | none => throw (.undeclared k) | some ls => pure ls
  acquire w xs.flatten

-- No updated world escapes a failed launch. The caller must serialize
-- successful updates. This is a pure model, not a concurrent allocator.
def launch (ps : Assembly) (c : Client) (binding : List Key) (proofs : List T)
    (w : World) (g : Grants) (n := 160) : Except Failure (World × Val) := do
  let x ← (assemble ps c binding proofs n).mapError Failure.link
  let w' ← admit w g x.binding
  let v ← (kernel (run n [] x.code)).mapError Failure.link
  return (w',v)

end Yuta.K93
