import research.B57.Pause
import K11.H.Authority

namespace B62
open Research.K76 (Interface Comp)
open B57
variable {S C R : Type}

def api (C R : Type) : Interface Unit where
  Cmd := fun _ => C
  Reply := fun _ => R
  next := fun _ _ => ()

def script (cs : List C) (rev : List R) : Comp (api C R) (fun _ => List R) () :=
  match cs with
  | [] => .ret rev.reverse
  | c :: tail => .ask c (fun r => script tail (r :: rev))

variable (step : S → C → S × R)

def handler : Step (api C R) (fun _ => S) :=
  fun c s => some ⟨(step s c).2, (step s c).1⟩

def batch (s : S) : List C → S × List R
  | [] => (s, [])
  | c :: cs =>
    let (t,r) := step s c
    let (u,rs) := batch t cs
    (u,r :: rs)

-- Identify the entire residual task, not just the final state.
theorem cut (s : S) (xs ys : List C) (rev : List R) :
    drive (handler step) xs.length s (script (xs ++ ys) rev) =
      ⟨(), (batch step s xs).1, script ys ((batch step s xs).2.reverse ++ rev), 0⟩ := by
  induction xs generalizing s rev with
  | nil => simp [batch, drive]
  | cons c xs ih =>
    simpa [script, drive, handler, batch, List.reverse_cons] using
      ih (step s c).1 ((step s c).2 :: rev)

theorem finish (s : S) (xs : List C) :
    drive (handler step) xs.length s (script xs []) =
      ⟨(), (batch step s xs).1, .ret (batch step s xs).2, 0⟩ := by
  simpa [script] using cut step s xs [] []

theorem restart (s : S) (xs ys : List C) :
    resume (handler step) ys.length
      (drive (handler step) xs.length s (script (xs ++ ys) [])) =
    ⟨(), (batch step s (xs ++ ys)).1, .ret (batch step s (xs ++ ys)).2, 0⟩ := by
  rw [split, ← List.length_append, finish]

def mass {A : Type} (f : A → Nat) (xs : List A) := (xs.map f).sum

theorem account (stock : S → Nat) (supply : C → Nat) (release : R → Nat)
    (localLaw : ∀ s c, stock s + supply c = stock (step s c).1 + release (step s c).2)
    (s : S) (xs : List C) :
    stock s + mass supply xs =
    stock (batch step s xs).1 + mass release (batch step s xs).2 := by
  induction xs generalizing s with
  | nil => simp [batch,mass]
  | cons c xs ih =>
    have h := ih (step s c).1
    have h' := localLaw s c
    simp [batch,mass] at h ⊢
    omega

namespace Queue
inductive Op (A : Type) where
  | push (a : A)
  | pop
inductive Reply (A : Type) where
  | stored
  | busy (a : A)
  | taken (a : A)
  | vacant
  deriving DecidableEq, Repr

variable {A : Type}

def tick (cap : Nat) : List A → Op A → List A × Reply A
  | s, .push a => if s.length < cap then (s ++ [a], .stored) else (s, .busy a)
  | [], .pop => ([], .vacant)
  | a::s, .pop => (s, .taken a)

def give (w : A → Nat) : Op A → Nat
  | .push a => w a
  | .pop => 0

def out (w : A → Nat) : Reply A → Nat
  | .busy a | .taken a => w a
  | _ => 0

theorem balance (cap : Nat) (w : A → Nat) (s : List A) (xs : List (Op A)) :
    mass w s + mass (give w) xs =
    mass w (batch (tick cap) s xs).1 + mass (out w) (batch (tick cap) s xs).2 := by
  apply account
  intro q c
  cases c with
  | push a => simp [tick]; split <;> simp [mass,give,out]
  | pop => cases q <;> simp [tick,mass,give,out,Nat.add_comm]

-- Busy transfers the item back. Retry only that branch.
def attempt (x : A) : Comp (api (Op A) (Reply A)) (fun _ => List (Reply A)) () :=
  .ask (.push x) fun r => match r with
    | .busy y => .ask .pop fun t => .ask (.push y) fun u => .ret [t,u]
    | other => .ret [other]

#guard (drive (handler (tick 2)) 3 [1,2] (attempt 3)).state == [2,3]
#guard (drive (handler (tick 2)) 3 [1] (attempt 3)).state == [1,3]
#guard (batch (tick 2) [1] [.push 3, .pop, .push 3]).1 == [3,3]
#guard batch (tick 2) [1,2] [.push 3, .pop] == ([2], [.busy 3,.taken 1])
end Queue
end B62

namespace B62
open B57 Research.K76
open Yuta.K11.H.Authority
open Yuta.K11.H.Boundary (Ticket)
variable {C R S : Type}

abbrev Pending (S C R : Type) := Rest (api C R) (fun _ => S) (fun _ => List R)

-- A trusted slot keeps both fields. The caller only names a ticket.
def wake (step : S → C → S × R) (n : Nat) (slot : Cell × Pending S C R)
    (t : Ticket) : Option (Cell × Pending S C R) :=
  (move slot.1 t .resume).map fun z => (z, resume (handler step) n slot.2)

theorem noReplay (step : S → C → S × R) (n m : Nat) (g z : Cell)
    (p q r : Pending S C R) (t : Ticket) (rs : List Request)
    (ok : wake step n (g,p) t = some (z,q)) :
    q = resume (handler step) n p ∧ wake step m (exec z rs,r) t = none := by
  cases h : move g t .resume with
  | none => simp [wake,h] at ok
  | some u =>
    simp [wake,h] at ok
    rcases ok with ⟨rfl,rfl⟩
    exact ⟨rfl, by simp [wake, retired h rfl rs .resume]⟩

namespace Queue
variable {A : Type}

-- A completed return discharges the outstanding liability to the client.
-- A pause still owes the caller the items held by the continuation.
def owns (w : A → Nat) (q : Pending (List A) (Op A) (Reply A)) (n : Nat) : Prop :=
  match q.task with
  | .ret rs => mass w q.state + mass (out w) rs = n
  | .ask _ _ => False

theorem retryOnce (w : A → Nat) (s : List A) (x : A) (valid : s.length ≤ 2) :
    owns w (drive (handler (tick 2)) 3 s (attempt x)) (mass w s + w x) := by
  match s with
  | [] | [_] | [_,_] =>
    simp (disch := omega) [owns, attempt, drive, handler, tick, mass, out, api] <;> omega
  | _::_::_::_ => simp at valid

-- Exact count alone cannot enforce FIFO.
#guard mass id ([1,2] : List Nat) == mass id [2,1]
#guard (tick 2 [1,2] .pop).2 != (tick 2 [2,1] .pop).2
end Queue
end B62

namespace B62
variable {S T C R : Type}

-- Replace a concrete representation while preserving the public trace.
theorem simulate (impl : S → C → S × R) (spec : T → C → T × R)
    (rel : S → T → Prop)
    (one : ∀ s t, rel s t → ∀ c,
      rel (impl s c).1 (spec t c).1 ∧ (impl s c).2 = (spec t c).2)
    (s : S) (t : T) (ok : rel s t) (xs : List C) :
    rel (batch impl s xs).1 (batch spec t xs).1 ∧
      (batch impl s xs).2 = (batch spec t xs).2 := by
  induction xs generalizing s t with
  | nil => exact ⟨ok, rfl⟩
  | cons c xs ih =>
    obtain ⟨h,e⟩ := one s t ok c
    obtain ⟨a,b⟩ := ih _ _ h
    exact ⟨a, by simp only [batch, e, b]⟩

namespace Queue
open B57

-- At a cut, a return still lives in the task's response buffer.
theorem cutBalance {A : Type} (cap : Nat) (w : A → Nat) (s : List A)
    (xs ys : List (Op A)) :
    ∃ q rs, drive (handler (tick cap)) xs.length s (script (xs ++ ys) []) =
      ⟨(), q, script ys rs, 0⟩ ∧
      mass w s + mass (give w) (xs ++ ys) =
        mass w q + mass (out w) rs + mass (give w) ys := by
  refine ⟨_, _, cut (tick cap) s xs ys [], ?_⟩
  have h := balance cap w s xs
  simp [mass, List.sum_reverse] at h ⊢
  omega

-- Unconditional retry uses a second literal. It does not transfer the first.
#guard batch (tick 2) [1] [.push 3,.pop,.push 3] ==
  ([3,3], [.stored,.taken 1,.stored])
#guard batch (tick 2) [1,2] [.push 3] != batch (tick 2) [1,2] []
#guard (batch (tick 2) [1,2] [.push 3]).1 == (batch (tick 2) [1,2] []).1
end Queue
end B62
