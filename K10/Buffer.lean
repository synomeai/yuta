import research.K70Rights
import research.K76Interaction

namespace Yuta.K10.Buffer
open Research.K70.Rights Research.K76

structure Reader where
  get : {n : Nat} → Vector Nat n → Fin n → Nat
  correct : ∀ {n} (v : Vector Nat n) (i : Fin n), get v i = v[i]

def indexed : Reader := ⟨fun v i => v[i],fun _ _ => rfl⟩

def sequential : Reader where
  get v i := v.toArray.toList[i.val]?.getD 0
  correct := by
    intro n v i
    simp

def fresh (k : Key) : Key := {k with generation := k.generation + 1, epoch := 0}

inductive Phase | free | owned | loan | returned deriving DecidableEq
inductive Cmd (n : Nat) : Phase → Type
  | acquire : Cmd n .free
  | lend (owner : Ticket) : Cmd n .owned
  | peek (t : Ticket) (i : Fin n) : Cmd n .loan
  | recover (l r : Ticket) : Cmd n .loan
  | release (owner : Ticket) : Cmd n .returned

def api (n : Nat) : Interface Phase where
  Cmd := Cmd n
  Reply
    | .acquire | .recover .. => Ticket
    | .lend .. => Ticket × Ticket
    | .peek .. => Nat
    | .release .. => Unit
  next
    | .acquire,_ => .owned
    | .lend ..,_ | .peek ..,_ => .loan
    | .recover ..,_ => .returned
    | .release ..,_ => .free

-- External storage can be stale, even for a well-formed client.
inductive Slot (n : Nat)
  | vacant (k : Key)
  | held (k : Key) (v : Vector Nat n)
  | lent (k : Key) (v : Vector Nat n)

variable {n : Nat}
def owner (k : Key) : Ticket := ⟨k,.owner⟩
def left (k : Key) : Ticket := ⟨k,.left⟩
def right (k : Key) : Ticket := ⟨k,.right⟩

def step (d : Reader) (v : Vector Nat n) :
    {p : Phase} → (c : Cmd n p) → Slot n → Option ((api n).Reply c × Slot n)
  | _,.acquire,.vacant k => some (owner k,.held k v)
  | _,.lend t,.held k xs =>
    if t = owner k then some ((left k,right k),.lent k xs) else none
  | _,.peek t i,.lent k xs =>
    if t = left k ∨ t = right k then some (d.get xs i,.lent k xs) else none
  | _,.recover l r,.lent k xs =>
    if l = left k ∧ r = right k then some (owner (next k),.held (next k) xs) else none
  | _,.release t,.held k _ =>
    if t = owner k then some ((),.vacant (fresh k)) else none
  | _,_,_ => none

abbrev Answer := Nat × Nat
def handler (d : Reader) (v : Vector Nat n) :
    Handler (api n) (fun _ => Slot n) (fun _ => Answer) Unit (Answer × Slot n) where
  step c s := (step d v c s).map fun (r,t) => ⟨r,(),t⟩
  finish a s := (a,s)

def program (i j : Fin n) : Comp (api n) (fun _ => Answer) .free :=
  .ask (.acquire : Cmd n .free) fun t =>
  .ask (.lend t : Cmd n .owned) fun lr =>
  .ask (.peek lr.1 i : Cmd n .loan) fun a =>
  .ask (.peek lr.2 j : Cmd n .loan) fun b =>
  .ask (.recover lr.1 lr.2 : Cmd n .loan) fun o =>
  .ask (.release o : Cmd n .returned) fun _ => .ret (a,b)

def execute (d : Reader) (v : Vector Nat n) (i j : Fin n) (s : Slot n) :=
  (run (handler d v) (program i j) s).map Prod.snd

theorem cycle (d : Reader) (v : Vector Nat n) (i j : Fin n) (k : Key) :
    execute d v i j (.vacant k) = some ((v[i],v[j]),.vacant (fresh k)) := by
  unfold execute program
  iterate 7
    unfold run
    try simp [handler,step,Option.map,d.correct,prepend,fresh,next]
  done

theorem same (a b : Reader) (v : Vector Nat n) (i j : Fin n) (s : Slot n) :
    execute a v i j s = execute b v i j s := by
  cases s with
  | vacant => rw [cycle,cycle]
  | held | lent => rfl

theorem exactReturn (d : Reader) (v w : Vector Nat n) (k : Key) (l r : Ticket) :
    (step d v (.recover l r) (.lent k w)).isSome = true ↔ l = left k ∧ r = right k := by
  simp [step]

-- A successful return changes the phase and invalidates the old owner.
-- The ledger must be threaded, rather than forked, between calls.
theorem consumeOnce (d : Reader) (v w : Vector Nat n) (k : Key) (l r : Ticket)
    {t s} (ok : step d v (.recover l r) (.lent k w) = some (t,s)) :
    t = owner (next k) ∧ s = .held (next k) w ∧
    (∀ x y, step d v (.recover x y) s = none) ∧
    step d v (.release (owner k)) s = none ∧
    step d v (.release t) s = some ((),.vacant (fresh k)) := by
  cases k
  simp [step] at ok
  obtain ⟨_,rfl,rfl⟩ := ok
  simp [step,owner,next,fresh]
  exact ⟨rfl,rfl⟩

theorem noReplay (d : Reader) (v : Vector Nat n) (k : Key) (i : Fin n) :
    step d v (.recover (left k) (right k)) (.held (next k) v) = none ∧
    step d v (.peek (left k) i) (.lent (next k) v) = none ∧
    step d v (.peek (left k) i) (.vacant (fresh k)) = none ∧
    step d v (.peek (left k) i) (.lent (fresh k) v) = none ∧
    step d v (.release (owner (next k))) (.held (fresh k) v) = none := by
  cases k
  simp [step,left,right,owner,next,fresh]

end Yuta.K10.Buffer
