import research.K76Resource
import research.K81Ticket

namespace Research.K84
open K70.Rights K76.Shares K81.Ticket

-- Exactly one location for the full claim, including while suspended.
structure Ledger where
  world : Current
  key : Key
  client : Nat
  escrow : Nat
  retired : Nat

def counts : Private → Nat × Nat × Nat
  | .boundary (.held _) => (1,0,0)
  | .pending _ => (0,1,0)
  | .boundary .spent => (0,0,1)

def Inv (f : Part (n+1)) (i : Private) (l : Ledger) :=
  (l.client,l.escrow,l.retired) = counts i ∧ valid l.world (add (full l.key) f)

def take (l : Ledger) := {l with client := 0, escrow := 1}
def settle (l : Ledger) (r : Bool) : Ledger :=
  ⟨advance l.world l.key, next l.key, if r then 0 else 1, 0, if r then 1 else 0⟩

variable {f : Part (n+1)} {l : Ledger} {m : Nat}
theorem conserved (h : Inv f i l) : l.client + l.escrow + l.retired = 1 := by
  have e := h.1
  match i with
  | .boundary (.held _) | .boundary .spent | .pending _ =>
    simp [counts] at e
    omega

theorem hold (h : Inv f (.boundary (.held m)) l) : Inv f (.pending m) (take l) := by
  have e := h.1
  simp [counts] at e
  exact ⟨by simp [take,counts,e],h.2⟩

theorem finish (h : Inv f (.pending m) l) (r : Bool) :
    Inv f (.boundary (exit m r)) (settle l r) :=
  ⟨by cases r <;> rfl, recover _ _ _ h.2⟩

theorem oldGone (h : Inv f (.pending m) l) (r : Bool) (j : Fin (n+1)) :
    add (full (settle l r).key) f l.key j = 0 := by
  apply stale _ _ (finish h r).2
  simp [settle,advance,next]
  intro e
  have z := congrArg Key.epoch e
  exact Nat.succ_ne_self _ z

theorem noAlias (h : Inv f i l) (j : Fin (n+1)) : f l.key j = 0 :=
  exclusive _ _ _ h.2 j

theorem authentic (h : Inv f i l) : l.world l.key.address = l.key :=
  (h.2 l.key 0).2 (by simp [add,full]; omega)

theorem frame (l : Ledger) (r : Bool) (a : Nat) (hne : a ≠ l.key.address) :
    (settle l r).world a = l.world a := by simp [settle,advance,hne]

-- Validity of a subfragment alone permits loss.
theorem loss (w : Current) : valid w (empty : Part 1) := by simp [valid,empty]
theorem lostInvalid (w : Current) (k : Key) (i : Private) :
    ¬ Inv f i ⟨w,k,0,0,0⟩ := by
  intro h
  have := conserved h
  contradiction
end Research.K84

namespace Research.K84
open K81 K81.Ticket K76 K76.Shares OpenBoundary
abbrev Concrete (_ : Private) := Ledger
def rules (f : Part (n+1)) : Rule low Concrete
  | _,.take m x,l,k => inspect m x = true ∧ Inv f (.pending m) (take l) ∧ k () (take l)
  | _,.settle _,l,k => ∀ r : Bool, k r (settle l r)

def relates (f : Part (n+1)) : RelAt Private.boundary AState Concrete :=
  fun i _ l => Inv f (.boundary i) l

theorem certified (f : Part (n+1)) :
    Implements (relates f) d (rules f) (translate fresh) := by
  intro i c s l inv P Q post pre
  change Ask i at c
  cases c with
  | submit m ref =>
    have eq : ref = m := pre.1
    have pending := hold (m := m) (f := f) (l := l) inv
    exact ⟨by rw [eq]; exact freshOK m, pending,
      fun r => post r () _ (finish pending r) (pre.2 r)⟩

theorem clients (f : Part (n+1)) (p : Comp high V i) (l : Ledger)
    (initial : Inv f (.boundary i) l) (ok : wpOf d (fun _ _ _ => True) p ()) :
    wpOf (rules f) (fun q _ t => Inv f q t) (lower (translate fresh) p) l :=
  K81.lift (certified f) p (fun _ _ _ => True) (fun q _ t => Inv f q t)
    (fun _ _ _ _ h _ => h) initial ok
end Research.K84
