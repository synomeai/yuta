import Yuta.Kernel_Recovery_Authority

/-! Something good keeps happening. A rank that never grows and falls again and
again reaches the goal; restarting work at every update, waiting in a circle,
and counting answers in total instead of per request do not suffice.
From YutaB7.lean (tag archive/before-proof-cleanup). -/
namespace Recovery.Progress.Trace

def often (p : Nat → Prop) := ∀ n, ∃ k, n ≤ k ∧ p k

-- A useful step either follows a goal in this interval or lowers the initial rank.
theorem interval {r : Nat → Nat} {goal : Nat → Prop}
    (stay : ∀ n, ¬ goal n → r (n+1) ≤ r n) {i j} (le : i ≤ j)
    (drop : ¬ goal j → r (j+1) < r j) :
    (∃ k, i ≤ k ∧ k ≤ j ∧ goal k) ∨ r (j+1) < r i := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  have pending (k) (a : i ≤ k) (b : k ≤ j) : ¬ goal k := fun g => no ⟨k,a,b,g⟩
  apply Nat.lt_of_lt_of_le (drop (pending j le (Nat.le_refl _)))
  have weak (k) (a : i ≤ k) (b : k ≤ j) : r k ≤ r i := by
    induction a with
    | refl => exact Nat.le_refl _
    | step l ih => exact Nat.le_trans (stay _ (pending _ l (by omega))) (ih (by omega))
  exact weak j le (Nat.le_refl _)

-- Active steps already strictly decrease the rank. Only idle steps need a bound.
theorem stay {r : Nat → Nat} {goal tick : Nat → Prop}
    (idle : ∀ n, ¬ goal n → ¬ tick n → r (n+1) ≤ r n)
    (drop : ∀ n, ¬ goal n → tick n → r (n+1) < r n)
    (n : Nat) (h : ¬ goal n) : r (n+1) ≤ r n :=
  Decidable.byContradiction fun bad => bad (idle n h fun t => bad (Nat.le_of_lt (drop n h t)))

-- The rank itself detects progress. A separate scheduler predicate is optional.
theorem descent {r : Nat → Nat} {goal : Nat → Prop}
    (weak : ∀ n, ¬ goal n → r (n+1) ≤ r n) :
    often goal ↔ often (fun n => ¬ goal n → r (n+1) < r n) := by
  constructor
  · intro h n
    obtain ⟨j,l,g⟩ := h n
    exact ⟨j,l,fun ng => (ng g).elim⟩
  intro fair n
  induction n using (measure r).wf.induction with
  | h n ih =>
    obtain ⟨j,h,t⟩ := fair n
    rcases interval weak h t with ⟨k,l,_,g⟩ | lower
    · exact ⟨k,l,g⟩
    · obtain ⟨k,l,g⟩ := ih (j+1) lower
      exact ⟨k,by omega,g⟩

theorem progress (r : Nat → Nat) (goal tick : Nat → Prop)
    (idle : ∀ n, ¬ goal n → ¬ tick n → r (n+1) ≤ r n)
    (drop : ∀ n, ¬ goal n → tick n → r (n+1) < r n)
    (fair : often tick) : often goal := by
  apply (descent (stay idle drop)).mpr
  intro n
  obtain ⟨j,h,t⟩ := fair n
  exact ⟨j,h,fun e => drop j e t⟩
end Recovery.Progress.Trace

namespace Recovery.Progress.Parts
open Trace
-- Each part states its own milestone and the environment events it needs.
-- Other components may run while waiting. They cannot undo local progress.
variable {I : Type}
structure Network (I : Type) where
  waits : I → I → Prop
  goal : I → Nat → Prop
  rank : I → Nat → Nat
  stay : ∀ i n, ¬ goal i n → rank i (n+1) ≤ rank i n
  supply : ∀ i, (∀ j, waits i j → often (goal j)) →
    often (fun n => ¬ goal i n → rank i (n+1) < rank i n)

theorem compose (d : Network I) (order : WellFounded (fun j i => d.waits i j)) (i : I) :
    often (d.goal i) := by
  induction i using order.induction with
  | h i ih => exact (descent (d.stay i)).mpr (d.supply i ih)

-- Progress of each stage in order, with no simultaneous-event assumption.
inductive Visit (g : I → Nat → Prop) : List I → Nat → Nat → Prop
  | nil (n) : Visit g [] n n
  | cons {i is n m k} (a : n ≤ m) (h : g i m) (rest : Visit g is (m+1) k) :
      Visit g (i::is) n k
theorem pipeline {g : I → Nat → Prop} (live : ∀ i, often (g i))
    (parts : List I) (n : Nat) :
    ∃ k, Visit g parts n k := by
  induction parts generalizing n with
  | nil => exact ⟨n,.nil _⟩
  | cons i is ih =>
    obtain ⟨m,e,h⟩ := live i n
    obtain ⟨k,r⟩ := ih (m+1)
    exact ⟨k,.cons e h r⟩

def cycle : Network Bool where
  waits i j := j = !i
  goal _ _ := False
  rank _ _ := 1
  stay _ _ _ := Nat.le_refl _
  supply i h := by
    obtain ⟨_,_,f⟩ := h (!i) rfl 0
    exact f.elim
theorem circular :
    (¬ ∃ l : Bool → Nat, ∀ i j, cycle.waits i j → l j < l i) ∧
    (∀ i, ¬ often (cycle.goal i)) := by
  constructor
  · rintro ⟨l,h⟩
    exact Nat.lt_asymm (h true false rfl) (h false true rfl)
  · intro i h
    obtain ⟨_,_,f⟩ := h 0
    exact f

-- Each scheduler choice happens infinitely often, but resets the other part.
abbrev flip (i : Bool) (n : Nat) := decide (n%2 = 0) = i
def work (i : Bool) (n : Nat) := if flip i n then 2 else 1
theorem fairReset (i : Bool) :
    often (flip i) ∧ (∀ n, flip i n → work i (n+1) < work i n) ∧
      ¬ often (fun n => work i n = 0) := by
  constructor
  · intro n
    cases i
    · exact ⟨2*n+1,by omega,by simp [flip]⟩
    · exact ⟨2*n,by omega,by simp [flip]⟩
  constructor
  · intro n h
    have e : ¬ flip i (n+1) := by
      cases i <;> simp [flip] at h ⊢ <;> omega
    unfold work; split <;> first | contradiction | decide
  · intro h
    obtain ⟨n,_,u⟩ := h 0
    unfold work at u; split at u <;> contradiction
end Recovery.Progress.Parts

namespace Recovery.Progress.Resource
open Recovery.Authority Recovery.Boundary
/-- Distance back to ownership, using the same rank as ticket safety. -/
def cost (p : Phase) := if p = .owned then 0 else 5 - rank p

def law (x : Nat → Cell) (e : Nat → Request) := ∀ i, x (i+1) = attempt (x i) (e i)
-- Weak fairness for requests that are continuously available in a pending state.
def fair (x : Nat → Cell) (e : Nat → Request) :=
  ∀ (n : Nat) (r : Request), (∀ j, n ≤ j → (x j).phase ≠ .owned ∧ attempt (x j) r ≠ x j) →
    ∃ k, n ≤ k ∧ e k = r

theorem available (s : Cell) (h : s.phase ≠ .owned) : ∃ r, attempt s r ≠ s := by
  obtain ⟨t,p⟩ := s
  cases p with
  | owned => contradiction
  | ready => exact ⟨(t,.start),by simp [attempt,move,edge,terminal]⟩
  | busy => exact ⟨(t,.commit),by simp [attempt,move,edge,terminal]⟩
  | stopping => exact ⟨(t,.fence),by simp [attempt,move,edge,terminal]⟩
  | committed => exact ⟨(t,.resume),by simp [attempt,move,edge,terminal]⟩
  | revoked => exact ⟨(t,.recover),by simp [attempt,move,edge,terminal]⟩

theorem drop (s : Cell) (r : Request) (h : s.phase ≠ .owned) (u : attempt s r ≠ s) :
    cost (attempt s r).phase < cost s.phase := by
  obtain ⟨nt,z,ok⟩ := (attempt_ne_iff s r).mp u
  simp only [attempt,ok,Option.getD_some,cost,ite_eq_right h]
  have := rank_le s.phase
  rcases move_order ok nt with ⟨_,inc⟩ | ⟨_,own⟩
  · split <;> omega
  · rw [ite_eq_left own]; omega

theorem law.stay {x e} (step : law x e) (n) (h : (x n).phase ≠ .owned) :
    cost (x (n+1)).phase ≤ cost (x n).phase := by
  rw [step]
  by_cases eq : attempt (x n) (e n) = x n
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (drop _ _ h eq)

theorem recurring (x : Nat → Cell) (e : Nat → Request) (step : law x e) :
    fair x e ↔ Trace.often (fun n => (x n).phase = .owned) := by
  constructor
  · intro wf
    apply (Trace.descent (r := fun i => cost (x i).phase)
      (goal := fun i => (x i).phase = .owned) step.stay).mpr
    intro n
    apply Classical.byContradiction
    intro no
    have z (j : Nat) (l : n ≤ j) : (x j).phase ≠ .owned ∧ x (j+1) = x j :=
      ⟨fun h => no ⟨j,l,fun g => (g h).elim⟩,by
        apply Classical.byContradiction; intro h
        apply no
        refine ⟨j,l,fun g => ?_⟩
        rw [step] at h ⊢
        exact drop _ _ g h⟩
    have same (j : Nat) (l : n ≤ j) : x j = x n := by
      induction l with
      | refl => rfl
      | step a ih => exact (z _ a).2.trans ih
    obtain ⟨r,u⟩ := available _ (z n (Nat.le_refl _)).1
    obtain ⟨k,l,f⟩ := wf n r (fun j b => ⟨(z j b).1,by rw [same j b]; exact u⟩)
    exact u (by simpa only [step k,same k l,f] using (z k l).2)
  · intro h n r enabled
    obtain ⟨j,l,own⟩ := h n
    exact ((enabled j l).1 own).elim

theorem timeoutOnly (t : Ticket) :
    let x : Nat → Cell := fun _ => ⟨t,.busy⟩
    let e : Nat → Request := fun _ => (t,.timeout)
    law x e ∧ ¬ fair x e ∧ ¬ Trace.often (fun n => (x n).phase = .owned) := by
  intro x e
  have step : law x e := by intro n; simp [x,e,attempt,move,edge,terminal]
  have stuck : ¬ Trace.often (fun n => (x n).phase = .owned) := by
    intro h
    obtain ⟨_,_,bad⟩ := h 0
    cases bad
  exact ⟨step,fun wf => stuck ((recurring x e step).mp wf),stuck⟩

-- Bounded service is an additional quantitative assumption, not weak fairness.
theorem deadline (x : Nat → Cell) (e : Nat → Request) (step : law x e) {B : Nat}
    (wf : ∀ n, (x n).phase ≠ .owned →
      ∃ j, n ≤ j ∧ j < n+B ∧ attempt (x j) (e j) ≠ x j) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ n + cost (x n).phase*B ∧ (x k).phase = .owned := by
  have aux (m i : Nat) (r : cost (x i).phase ≤ m) :
      ∃ k, i ≤ k ∧ k ≤ i + m*B ∧ (x k).phase = .owned := by
    induction m generalizing i with
    | zero =>
      have own : (x i).phase = .owned := by
        apply Classical.byContradiction; intro h
        rw [cost,ite_eq_right h] at r
        have := rank_le (x i).phase
        omega
      exact ⟨i,by omega,by omega,own⟩
    | succ m ih =>
      by_cases own : (x i).phase = .owned
      · exact ⟨i,by omega,by omega,own⟩
      obtain ⟨j,a,b,use⟩ := wf i own
      rw [Nat.succ_mul]
      rcases Trace.interval (goal := fun k => (x k).phase = .owned)
          (r := fun k => cost (x k).phase) step.stay a
          (fun h => by rw [step]; exact drop _ _ h use) with ⟨k,l,u,g⟩ | lower
      · exact ⟨k,l,by omega,g⟩
      · obtain ⟨k,l,g,z⟩ := ih (j+1) (by omega)
        exact ⟨k,by omega,by omega,z⟩
  exact aux _ n (Nat.le_refl _)
end Recovery.Progress.Resource

namespace Recovery.Progress.Update
open Trace
-- A change of version may reset hidden progress even if both versions work in isolation.
inductive Stage | first | second | paid deriving DecidableEq
open Stage
def runOne : Stage → Stage
  | first => second
  | second | paid => paid
def install : Stage → Stage
  | paid => paid
  | _ => first
theorem alone (s : Stage) : runOne (runOne s) = paid := by cases s <;> rfl
def trace : Nat → Stage
  | 0 => first
  | n+1 => if n%2 = 0 then runOne (trace n) else install (trace n)
theorem reset (n : Nat) : trace (2*n) = first ∧ trace (2*n+1) = second := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have a : trace (2*n+2) = first := by
      rw [trace,ih.2]; simp [install]
    rw [Nat.mul_succ]
    exact ⟨a,by rw [trace,a]; simp [runOne]⟩
theorem perpetual : often (fun n => n%2 = 0) ∧ ¬ ∃ n, trace n = paid := by
  refine ⟨fun n => ⟨2*n,by omega,by simp⟩,?_⟩
  rintro ⟨n,h⟩
  by_cases e : n%2 = 0
  · rw [show n = 2*(n/2) by omega,(reset _).1] at h; cases h
  · rw [show n = 2*(n/2)+1 by omega,(reset _).2] at h; cases h

end Recovery.Progress.Update

namespace Recovery.Progress.Blocking
-- A local transition can be enabled with a supplied peer signal. In the closed
-- product neither party can produce the first signal.
inductive Phase | waiting | sent deriving DecidableEq
theorem deadlock :
    let canSend := fun peer : Phase => peer = .sent
    let edge := fun (x y : Phase × Phase) =>
      (x.1 = .waiting ∧ canSend x.2 ∧ y = (.sent,x.2)) ∨
      (x.2 = .waiting ∧ canSend x.1 ∧ y = (x.1,.sent))
    canSend .sent ∧ ¬ ∃ y, edge (.waiting,.waiting) y := by simp
end Recovery.Progress.Blocking

namespace Recovery.Progress.Debt
open Trace
-- Events refer to one stable obligation identity. For distinct obligations
-- instantiate the predicate separately for each ticket.
def due (start finish : Nat → Prop) (n : Nat) :=
  ∃ i, i ≤ n ∧ start i ∧ ∀ k, i ≤ k → k ≤ n → ¬ finish k
def responds (start finish : Nat → Prop) :=
  ∀ i, start i → ∃ k, i ≤ k ∧ finish k

theorem monitor (start finish : Nat → Prop) :
    responds start finish ↔ often (fun n => ¬ due start finish n) := by
  constructor
  · intro h n
    by_cases e : due start finish n
    · obtain ⟨i,l,s,unpaid⟩ := e
      obtain ⟨k,u,f⟩ := h i s
      by_cases q : n ≤ k
      · exact ⟨k,q,fun ⟨_,a,_,r⟩ => r k a (Nat.le_refl _) f⟩
      · -- Recover the unanswered interval to exclude an earlier finish.
        exact False.elim (unpaid k u (by omega) f)
    · exact ⟨n,Nat.le_refl _,e⟩
  · intro h i s
    obtain ⟨n,l,e⟩ := h i
    apply Classical.byContradiction
    exact fun no => e ⟨i,l,s,fun k u _ f => no ⟨k,u,f⟩⟩

theorem perTicket {I : Type} (start finish : I → Nat → Prop)
    (r : I → Nat → Nat) (tick : I → Nat → Prop)
    (idle : ∀ i n, due (start i) (finish i) n → ¬ tick i n → r i (n+1) ≤ r i n)
    (step : ∀ i n, due (start i) (finish i) n → tick i n → r i (n+1) < r i n)
    (fair : ∀ i, often (tick i)) : ∀ i, responds (start i) (finish i) := by
  intro i
  apply (monitor _ _).mpr
  apply progress (r i) _ _ _ _ (fair i)
  · intro n h; exact idle i n (Classical.byContradiction h)
  · intro n h; exact step i n (Classical.byContradiction h)

-- Both stages are obligations for the same ticket, with the handoff shared.
theorem stages {I : Type} (start handoff finish : I → Nat → Prop)
    (first : ∀ i, responds (start i) (handoff i))
    (second : ∀ i, responds (handoff i) (finish i)) :
    ∀ i, responds (start i) (finish i) := by
  intro i n h
  obtain ⟨j,e,k⟩ := first i n h
  obtain ⟨l,f,u⟩ := second i j k
  exact ⟨l,Nat.le_trans e f,u⟩

theorem aggregateInsufficient :
    let start := fun (_ : Bool) (_ : Nat) => True
    let finish := fun (i : Bool) (_ : Nat) => i = true
    Trace.often (fun n => ∃ i, finish i n) ∧
      ¬ (∀ i, responds (start i) (finish i)) := by
  intro start finish
  refine ⟨fun n => ⟨n,Nat.le_refl _,true,rfl⟩,?_⟩
  intro h
  obtain ⟨_,_,impossible⟩ := h false 0 trivial
  cases impossible
end Recovery.Progress.Debt
