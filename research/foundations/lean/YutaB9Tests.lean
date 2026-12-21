import YutaB9
import YutaB8Tests
namespace Yuta.B9.Service
open B7 B7.Tests B7.Tests.Node B8.Wire B8.Tests B8.Cycle
variable {S : Type} [DecidableEq S]
def precise (q : Strategy Nat Bool S) (s : S) :=
  Game.wins (flow false) (poll (tape q s)) ∧
    ∀ n, tape q s n = true → poll (tape q s) n = waiting

def verify (q : Strategy Nat Bool S) (s : S) (i d : Nat) :=
  auditLoop q s i d == some true &&
    (List.range (i+d)).all fun n => !(tape q s n) || (path q s n).1 == waiting

theorem verified (q : Strategy Nat Bool S) (s : S) (i d : Nat)
    (h : verify q s i d = true) : precise q s := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨(sound q s i d true h.1).mpr rfl,?_⟩
  have a := h.1
  unfold auditLoop at a
  split at a
  next e =>
    obtain ⟨pos,eq⟩ := e
    have period (k : Nat) : path q s (i+k) = path q s (i+d+k) := by
      induction k with
      | zero => exact eq
      | succ k ih => exact congrArg (tick q) ih
    intro n
    rw [linked]
    unfold tape
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases l : n < i+d
      · intro b
        have t := h.2 n l
        simpa [tape,b] using t
      · have p := period (n-(i+d))
        rw [show i+d+(n-(i+d)) = n by omega] at p
        rw [← p]
        exact ih _ (by omega)
  next => contradiction

def late : Strategy Nat Bool (Bool × Bool) := fun (mem,prev) cmd =>
  (mem,(!mem && !prev,cmd == 1))
def clock : Strategy Nat Bool (Fin 3) := fun t _ => (t == 1,t+1)
theorem directOK : precise synced () := verified _ _ 0 3 (by decide)
theorem lateOK : precise late (false,false) := verified _ _ 0 3 (by decide)
theorem clockOK : precise clock 0 := verified _ _ 0 3 (by decide)

def delayedStateless (f : Bool → Bool) : Strategy Nat Bool Bool :=
  fun prev cmd => (f prev,cmd == 1)
theorem needMemory (f : Bool → Bool) : ¬ precise (delayedStateless f) false := by
  intro h
  cases a : f false with
  | true =>
    have bad := h.2 0 a
    contradiction
  | false =>
    have c : auditLoop (delayedStateless f) false 1 2 = some false := by
      have e : f = (fun b => if b then f true else false) := by
        funext b
        cases b <;> simp [a]
      rw [e]
      cases f true <;> decide
    exact Bool.false_ne_true ((sound _ _ _ _ _ c).mp h.1)

def loose : Strategy Nat Bool Unit := fun _ _ => (true,())
theorem looseOK : Game.wins (flow false) (poll (tape loose ())) :=
  (sound loose () 0 3 true (by decide)).mpr rfl
theorem looseBad : ¬ precise loose () := by
  intro h
  have bad := h.2 0 rfl
  contradiction
#print axioms verified
#print axioms lateOK
#print axioms needMemory
#print axioms Time.deadline
#print axioms Rights.place
end Yuta.B9.Service
namespace Yuta.B9.Jitter
open B7.Trace
inductive Phase | ready | held | waiting | fallback | done deriving DecidableEq, Repr
open Phase
def step (p : Phase) (answer stall : Bool) : Phase :=
  match p with
  | ready => if stall then held else waiting
  | held | fallback => waiting
  | waiting => if answer then done else fallback
  | done => ready
abbrev State := Phase × Bool × Bool
def respond (s : State) := s.2.1 && !s.2.2
def advance (s : State) (stall : Bool) : State :=
  (step s.1 (respond s) stall,xor s.2.1 s.2.2,s.1 == waiting)
def exec (stall : Nat → Bool) : Nat → State
  | 0 => (ready,false,false)
  | n+1 => advance (exec stall n) (stall n)
def rank : State → Nat
  | (ready,false,false) => 5
  | (held,false,false) => 4
  | (waiting,false,false) => 3
  | (fallback,false,true) => 2
  | (waiting,true,false) => 1
  | (done,true,true) => 0
  | _ => 6

theorem localStep (s : State) (j : Bool) (h : rank s < 6) :
    rank (advance s j) < 6 ∧ (respond s = true → s.1 = waiting) ∧
    (s.1 ≠ done → rank (advance s j) < rank s) := by
  revert h
  obtain ⟨p,a,b⟩ := s
  cases p <;> cases a <;> cases b <;> cases j <;> decide

theorem robust (j : Nat → Bool) :
    (∀ n, respond (exec j n) = true → (exec j n).1 = waiting) ∧
    (∀ n, ∃ k, n ≤ k ∧ k ≤ n+5 ∧ (exec j k).1 = done) := by
  have inv (n : Nat) : rank (exec j n) < 6 := by
    induction n with
    | zero => exact Nat.lt_succ_self 5
    | succ n ih => exact (localStep _ (j n) ih).1
  refine ⟨fun n => (localStep _ (j n) (inv n)).2.1,?_⟩
  intro n
  apply Classical.byContradiction
  intro no
  have dec (i : Nat) (l : i ≤ 6) : rank (exec j (n+i)) + i ≤ rank (exec j n) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : (exec j (n+i)).1 ≠ done := fun h => no ⟨n+i,by omega,by omega,h⟩
      have t : rank (exec j (n+i+1)) < rank (exec j (n+i)) :=
        (localStep _ (j (n+i)) (inv _)).2.2 e
      have := ih (by omega)
      change rank (exec j (n+i+1)) + (i+1) ≤ rank (exec j n)
      omega
  have := dec 6 (by decide)
  have := inv n
  omega

def blind (a j : Nat → Bool) : Nat → Phase
  | 0 => ready
  | n+1 => step (blind a j n) (a n) (j n)
def valid (a : Nat → Bool) :=
  ∀ j, (∀ n, a n = true → blind a j n = waiting) ∧ often (fun n => blind a j n = done)
def apart (p q : Phase) : Bool :=
  [(ready,ready),(waiting,held),(fallback,waiting),(waiting,fallback)].contains (p,q)
theorem blindImpossible (a : Nat → Bool) : ¬ valid a := by
  intro h
  let l := fun _ : Nat => false
  let r := fun _ : Nat => true
  have inv (n : Nat) : apart (blind a l n) (blind a r n) = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have t : ∀ (p q : Phase) (b : Bool), apart p q = true →
          (b = true → p = waiting) → (b = true → q = waiting) →
          apart (step p b false) (step q b true) = true := by
        intro p q b
        cases p <;> cases q <;> cases b <;> decide
      exact t _ _ _ ih ((h l).1 n) ((h r).1 n)
  obtain ⟨n,_,e⟩ := (h l).2 0
  have t := inv n
  rw [e] at t
  cases blind a r n <;> contradiction
#print axioms robust
#print axioms blindImpossible
end Yuta.B9.Jitter
namespace Yuta.B9.Jitter
open Phase B8.Wire
variable {S : Type}
def attach (q : Strategy Bool Bool S) (s : S) (j : Nat → Bool) :
    Nat → Phase × S × Bool
  | 0 => (ready,s,false)
  | n+1 =>
    let z := attach q s j n
    let r := q z.2.1 z.2.2
    (step z.1 r.1 (j n),r.2,z.1 == waiting)
def safe (q : Strategy Bool Bool S) (s : S) :=
  ∀ j n, let z := attach q s j n; (q z.2.1 z.2.2).1 = true → z.1 = waiting
def found : Strategy Bool Bool Bool := fun m b => (m && !b,xor m b)
theorem matchFound (j : Nat → Bool) (n : Nat) : attach found false j n = exec j n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [attach,ih]; rfl

theorem tight (q : Strategy Bool Bool S) (s : S) (h : safe q s) :
    ∀ n, n < 4 → (attach q s (fun _ => false) n).1 ≠ done := by
  let l := fun _ : Nat => false
  let r := fun _ : Nat => true
  let t := (q s false).2
  have first : (q t false).1 = false := by
    cases e : (q t false).1 with
    | false => rfl
    | true => have bad : held = waiting := h r 1 e; contradiction
  have low : attach q s l 2 = (fallback,(q t false).2,true) := by
    change (step waiting (q t false).1 false,(q t false).2,true) = _
    rw [first]; rfl
  intro n lt
  change (attach q s l n).1 ≠ done
  have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases c with rfl|rfl|rfl|rfl
  · exact show ready ≠ done by decide
  · exact show waiting ≠ done by decide
  · rw [low]; exact show fallback ≠ done by decide
  · rw [attach,low]; exact show waiting ≠ done by decide

inductive M | start | check | fire deriving DecidableEq
open M
def fast : Strategy Bool Bool M
  | start,false => (false,check)
  | check,false => (false,fire)
  | fire,false => (true,start)
  | fire,true => (false,fire)
  | _,true => (false,start)
def dist : Phase × M × Bool → Nat
  | (ready,start,false) => 4
  | (held,check,false) => 2
  | (waiting,check,false) => 3
  | (fallback,fire,true) => 2
  | (waiting,fire,false) => 1
  | (done,start,true) => 0
  | _ => 5
def nextFast (z : Phase × M × Bool) (b : Bool) :=
  let a := fast z.2.1 z.2.2
  (step z.1 a.1 b,a.2,z.1 == waiting)
theorem fastLocal (z : Phase × M × Bool) (b : Bool) (hz : dist z < 5) :
    dist (nextFast z b) < 5 ∧ ((fast z.2.1 z.2.2).1 = true → z.1 = waiting) ∧
    (z.1 ≠ done → dist (nextFast z b) < dist z) := by
  revert hz
  obtain ⟨p,m,v⟩ := z
  cases p <;> cases m <;> cases v <;> cases b <;> decide
theorem optimal : safe fast start ∧ ∀ j n, ∃ k, n ≤ k ∧ k ≤ n+4 ∧
    (attach fast start j k).1 = done := by
  have inv (j : Nat → Bool) (n : Nat) : dist (attach fast start j n) < 5 := by
    induction n with
    | zero => exact Nat.lt_succ_self 4
    | succ n ih => exact (fastLocal _ (j n) ih).1
  refine ⟨fun j n => (fastLocal _ (j n) (inv j n)).2.1,?_⟩
  intro j n
  apply Classical.byContradiction
  intro no
  let r := fun i => dist (attach fast start j i)
  have dec (i : Nat) (l : i ≤ 5) : r (n+i) + i ≤ r n := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : (attach fast start j (n+i)).1 ≠ done := fun h => no ⟨n+i,by omega,by omega,h⟩
      have t : r (n+i+1) < r (n+i) := (fastLocal _ (j (n+i)) (inv j _)).2.2 e
      have := ih (by omega)
      change r (n+i+1) + (i+1) ≤ r n
      omega
  have := dec 5 (by decide)
  have u : r n < 5 := inv j n
  omega
#print axioms tight
#print axioms optimal
end Yuta.B9.Jitter
