import YutaB8
import YutaB7Tests
namespace Yuta.B8.Tests
open B7 B7.Tests B7.Tests.Node Wire Cycle
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
example (q : Strategy Nat Bool Nat) :
    ∃ b, b = run q 0 (run (Play.driver (flow true) (checked true).plan) ready b) ∧
    (∀ z, z = run q 0 (run (Play.driver (flow true) (checked true).plan) ready z) → z = b) ∧
    Game.wins (flow true) (Game.state (flow true) (checked true).plan ready b) :=
  Play.adaptive _ _ _ (by decide) _ (physical q 0)

variable {T : Type}
def tick (q : Strategy Nat Bool T) (z : Node × T) :=
  let a := retry.choose z.1
  let r := q z.2 a
  ((flow false).next z.1 a r.1,r.2)
def path (q : Strategy Nat Bool T) (s : T) := orbit (tick q) (ready,s)
def reply (q : Strategy Nat Bool T) (z : Node × T) := (q z.2 (retry.choose z.1)).1
def hit (q : Strategy Nat Bool T) (z : Node × T) := z.1 == waiting && reply q z
def tape (q : Strategy Nat Bool T) (s : T) (n : Nat) := reply q (path q s n)
theorem linked (q : Strategy Nat Bool T) (s : T) (n : Nat) :
    poll (tape q s) n = (path q s n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (flow false).next (poll (tape q s) n) (retry.choose (poll (tape q s) n)) _ = _
    rw [ih]
    rfl

def auditLoop [DecidableEq T] (q : Strategy Nat Bool T) (s : T) (i d : Nat) : Option Bool :=
  if 0 < d ∧ path q s i = path q s (i+d) then
    some ((List.range d).any fun k => hit q (path q s (i+k)))
  else none
theorem sound [DecidableEq T] (q : Strategy Nat Bool T) (s : T) (i d : Nat) (v : Bool)
    (cert : auditLoop q s i d = some v) :
    Game.wins (flow false) (poll (tape q s)) ↔ v = true := by
  unfold auditLoop at cert
  split at cert
  next h =>
    obtain ⟨pos,eq⟩ := h
    cases cert
    rw [exactSupply]
    have a := exactCycle (tick q) (ready,s) (fun z => hit q z = true) i (i+d) (by omega) eq
    change Trace.often (fun n => hit q (path q s n) = true) ↔
      ∃ n, i ≤ n ∧ n < i+d ∧ hit q (path q s n) = true at a
    simp only [hit,Bool.and_eq_true,beq_iff_eq] at a
    simp only [linked,tape,List.any_eq_true,List.mem_range,hit,Bool.and_eq_true,beq_iff_eq]
    rw [a]
    constructor
    · rintro ⟨n,u,w,t⟩
      exact ⟨n-i,by omega,by rwa [show i+(n-i) = n by omega]⟩
    · rintro ⟨k,l,t⟩
      exact ⟨i+k,by omega,by omega,t⟩
  next => contradiction

def synced : Strategy Nat Bool Unit := fun _ a => (decide (a = 1),())
def off : Strategy Nat Bool Unit := fun _ a => (decide (a ≠ 1),())
#eval auditLoop synced () 0 3
#eval auditLoop off () 1 2
#guard auditLoop synced () 0 3 == some true
#guard auditLoop off () 1 2 == some false
#guard auditLoop off () 0 2 == none
theorem rejected : ¬ Game.wins (flow false) (poll (tape off ())) := by
  intro h
  exact Bool.false_ne_true ((sound off () 1 2 false (by decide)).mp h)
theorem accepted : Game.wins (flow false) (poll (tape synced ())) :=
  (sound synced () 0 3 true (by decide)).mpr rfl
#print axioms sound
#print axioms Wire.characterization
#print axioms Play.adaptive
#print axioms Keys.signal
#print axioms Routing.enough
#print axioms Contract.criterion
end Yuta.B8.Tests
namespace Yuta.B8.Tests
open Wire B7 B7.Tests
variable {T : Type} [DecidableEq T]
def search (q : Strategy Nat Bool T) (s : T) : List (Nat × Nat) → Option (Nat × Nat × Bool)
  | [] => none
  | (i,d)::rest => match auditLoop q s i d with
    | none => search q s rest
    | some b => some (i,d,b)
theorem searchSound (q : Strategy Nat Bool T) (s : T) (xs : List (Nat × Nat)) (i d : Nat) (v : Bool)
    (h : search q s xs = some (i,d,v)) :
    Game.wins (flow false) (poll (tape q s)) ↔ v = true := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    simp only [search] at h
    split at h
    · exact ih h
    · cases h
      apply sound
      assumption
def candidates (bound : Nat) :=
  (List.range bound).flatMap fun i => (List.range (bound-i)).map fun d => (i,d+1)
#eval search off () (candidates 4)
#eval search synced () (candidates 4)
#guard search off () (candidates 4) == some (1,2,false)
#guard search synced () (candidates 4) == some (0,3,true)
#guard search synced () (candidates 2) == none
#print axioms searchSound
end Yuta.B8.Tests
