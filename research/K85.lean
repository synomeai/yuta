import research.K84

namespace Research.K85
open K84 K81.Ticket K70.Rights K76.Shares

-- A scheduler can suspend a pending request indefinitely. Resume requires
-- the same escrow. A crash is a pause only if that escrow is durable.
structure State where
  phase : Private
  ledger : Ledger

def step (s : State) (event : Option Bool) : State :=
  match s.phase with
  | .boundary (.held i) => ⟨.pending i, take s.ledger⟩
  | .pending i => match event with
    | none => s
    | some r => ⟨.boundary (exit i r), settle s.ledger r⟩
  | .boundary .spent => s

def run (s : State) (schedule : Nat → Option Bool) : Nat → State
  | 0 => s
  | t+1 => step (run s schedule t) (schedule t)

variable {f : Part (n+1)}
def Safe (f : Part (n+1)) (s : State) := Inv f s.phase s.ledger

theorem progressStep (s : State) (e : Option Bool) (h : Safe f s) :
    Safe f (step s e) := by
  obtain ⟨p,l⟩ := s
  match p with
  | .boundary (.held _) => exact hold h
  | .boundary .spent => exact h
  | .pending _ =>
    cases e with
    | none => exact h
    | some r => exact finish h r

theorem prefixes (s : State) (a : Nat → Option Bool) (h : Safe f s) (t : Nat) :
    Safe f (run s a t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact progressStep _ _ ih

def init (l : Ledger) : State := ⟨.boundary (.held 0),l⟩
theorem starve (l : Ledger) (t : Nat) :
    run (init l) (fun _ => none) (t+1) = ⟨.pending 0,take l⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih]; rfl

-- Even a responsive service can refuse forever.
theorem retry (l : Ledger) (t : Nat) :
    (run (init l) (fun _ => some false) (2*t)).phase = .boundary (.held t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,run,run]
    simp [step,ih,exit]

def busy : Private → Bool
  | .pending _ => true
  | _ => false
theorem distinguisher (l : Ledger) (e : Option Bool) (p : Public) :
    busy (step (init l) e).phase ≠ busy (.boundary p) := by change true ≠ false; decide

-- Crash after dispatch. Volatile state is identical for two histories
-- with different external commit status. No blind retry can ensure exactly once.
def commits (already retryNow : Bool) := already.toNat + retryNow.toNat
theorem blind : ¬ ∃ choose : Unit → Bool, ∀ already, commits already (choose ()) = 1 := by
  rintro ⟨choose,h⟩
  have a := h true
  have b := h false
  cases e : choose () <;> simp [commits,e] at a b

theorem withReceipt (already : Bool) : commits already (!already) = 1 := by
  cases already <;> rfl

-- Two independently validated snapshots cannot be used as two resources.
theorem race (w : Current) (k : Key) :
    ¬ valid w (add (full k) (full k) : Part 1) := by
  intro h
  have z := (h k 0).1
  simp [add,full] at z
end Research.K85
