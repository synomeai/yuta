import research.WorldRecoveryAuthority

/-! Something good keeps happening. A rank that never grows and falls again and
again reaches the goal; restarting work at every update, waiting in a circle,
and counting answers in total instead of per request do not suffice.
From YutaB7.lean (tag archive/before-proof-cleanup). -/
namespace Recovery.Progress.Trace

def often (p : Nat → Prop) := ∀ n, ∃ k, n ≤ k ∧ p k
theorem descent (r : Nat → Nat) (start : Nat)
    (down : ∀ n, start ≤ n → r (n+1) < r n) : False := by
  have h (k : Nat) : r (start+k) + k ≤ r start := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := down (start+k) (by omega)
      change r (start+k+1) + (k+1) ≤ r start
      omega
  have := h (r start + 1)
  omega

-- The rank cannot increase during a period in which the goal is absent.
theorem progress (r : Nat → Nat) (goal tick : Nat → Prop)
    (stay : ∀ n, ¬ goal n → r (n+1) ≤ r n)
    (drop : ∀ n, ¬ goal n → tick n → r (n+1) < r n)
    (fair : often tick) : often goal := by
  intro n
  apply Classical.byContradiction
  intro no
  have never : ∀ i, n ≤ i → ¬ goal i := fun i e g => no ⟨i,e,g⟩
  have weak (i j : Nat) (e : n ≤ i) (u : i ≤ j) : r j ≤ r i := by
    induction u with
    | refl => exact Nat.le_refl _
    | step v ih => exact Nat.le_trans (stay _ (never _ (Nat.le_trans e v))) ih
  have more (b : Nat) : ∃ i, n ≤ i ∧ r i + b ≤ r n := by
    induction b with
    | zero => exact ⟨n,Nat.le_refl _,Nat.le_refl _⟩
    | succ b ih =>
      obtain ⟨i,u,v⟩ := ih
      obtain ⟨j,h,t⟩ := fair i
      have := weak i j u h
      have := drop j (never j (by omega)) t
      exact ⟨j+1,by omega,by omega⟩
  obtain ⟨i,_,bad⟩ := more (r n+1)
  omega
end Recovery.Progress.Trace

namespace Recovery.Progress.Parts
open Trace
-- Each part states its own milestone and the environment events it needs.
-- Other components may run while waiting. They cannot undo local progress.
variable {I : Type}
structure Network (I : Type) where
  waits : I → I → Prop
  goal : I → Nat → Prop
  tick : I → Nat → Prop
  rank : I → Nat → Nat
  stable : ∀ i n, ¬ goal i n → rank i (n+1) ≤ rank i n
  advance : ∀ i n, ¬ goal i n → tick i n → rank i (n+1) < rank i n
  supply : ∀ i, (∀ j, waits i j → often (goal j)) → often (tick i)

theorem compose (d : Network I) (level : I → Nat)
    (order : ∀ i j, d.waits i j → level j < level i) (i : I) :
    often (d.goal i) := by
  suffices aux : ∀ n j, level j < n → often (d.goal j) from aux _ i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j h
    apply progress _ _ _ (d.stable j) (d.advance j)
    exact d.supply j (fun k r => ih k (by have := order _ _ r; omega))

-- Progress of each stage in order, with no simultaneous-event assumption.
inductive Visit (g : I → Nat → Prop) : List I → Nat → Nat → Prop
  | nil (n) : Visit g [] n n
  | cons {i is n m k} (a : n ≤ m) (h : g i m) (rest : Visit g is (m+1) k) :
      Visit g (i::is) n k
theorem pipeline (d : Network I) (level : I → Nat)
    (order : ∀ i j, d.waits i j → level j < level i) (parts : List I) (n : Nat) :
    ∃ k, Visit d.goal parts n k := by
  induction parts generalizing n with
  | nil => exact ⟨n,.nil _⟩
  | cons i is ih =>
    obtain ⟨m,e,h⟩ := compose d level order i n
    obtain ⟨k,r⟩ := ih (m+1)
    exact ⟨k,.cons e h r⟩

def cycle : Network Bool where
  waits i j := j = !i
  goal _ _ := False
  tick _ _ := False
  rank _ _ := 1
  stable _ _ _ := Nat.le_refl _
  advance _ _ _ e := False.elim e
  supply i h := h (!i) rfl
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
def cost : Phase → Nat
  | .owned => 0
  | .ready => 4
  | .busy => 3
  | .stopping => 2
  | .committed | .revoked => 1
def useful (s : Cell) (r : Request) := r.2 ≠ .timeout ∧ May s r.1 r.2
def law (x : Nat → Cell) (e : Nat → Request) := ∀ i, x (i+1) = attempt (x i) (e i)
-- Weak fairness for requests that are continuously available in a pending state.
def fair (x : Nat → Cell) (e : Nat → Request) :=
  ∀ (n : Nat) (r : Request), (∀ j, n ≤ j → (x j).phase ≠ .owned ∧ useful (x j) r) →
    ∃ k, n ≤ k ∧ e k = r

theorem available (s : Cell) (h : s.phase ≠ .owned) : ∃ r, useful s r := by
  obtain ⟨t,p⟩ := s
  cases p with
  | owned => contradiction
  | ready => exact ⟨(t,.start),by simp,by rw [enabled]; exact ⟨rfl,rfl⟩⟩
  | busy => exact ⟨(t,.commit),by simp,by rw [enabled]; exact ⟨rfl,rfl⟩⟩
  | stopping => exact ⟨(t,.fence),by simp,by rw [enabled]; exact ⟨rfl,rfl⟩⟩
  | committed => exact ⟨(t,.resume),by simp,by rw [enabled]; exact ⟨rfl,rfl⟩⟩
  | revoked => exact ⟨(t,.recover),by simp,by rw [enabled]; exact ⟨rfl,rfl⟩⟩

theorem idle (s : Cell) (r : Request) (h : ¬ useful s r) : attempt s r = s := by
  obtain ⟨t,a⟩ := r
  by_cases ma : May s t a
  · have eq : a = .timeout := Classical.byContradiction fun ne => h ⟨ne,ma⟩
    have ht := ((enabled _ _ _).mp ma).1
    subst a; subst t; simp [attempt,move,edge,terminal]
  · have m : move s t a = none := by
      cases e : move s t a with
      | none => rfl
      | some z => exact False.elim (ma ⟨z,e⟩)
    simp [attempt,m]

theorem drop (s : Cell) (r : Request) (h : s.phase ≠ .owned) (u : useful s r) :
    cost (attempt s r).phase < cost s.phase := by
  obtain ⟨t,p⟩ := s
  obtain ⟨v,a⟩ := r
  obtain ⟨nt,ma⟩ := u
  obtain ⟨rfl,ok⟩ := (enabled _ _ _).mp ma
  cases p <;> cases a <;> simp_all [attempt,move,edge,cost]

theorem recurring (x : Nat → Cell) (e : Nat → Request) (step : law x e) (wf : fair x e) :
    Trace.often (fun n => (x n).phase = .owned) := by
  apply Trace.progress (fun i => cost (x i).phase) _ (fun i => (x i).phase = .owned ∨ useful (x i) (e i))
  · intro n h
    rw [step]
    by_cases u : useful (x n) (e n)
    · exact Nat.le_of_lt (drop _ _ h u)
    · rw [idle _ _ u]; exact Nat.le_refl _
  · intro n h u
    rw [step]
    exact drop _ _ h (u.resolve_left h)
  · intro n
    apply Classical.byContradiction
    intro no
    have z (j : Nat) (l : n ≤ j) : (x j).phase ≠ .owned ∧ ¬ useful (x j) (e j) :=
      ⟨fun h => no ⟨j,l,.inl h⟩,fun h => no ⟨j,l,.inr h⟩⟩
    have same (j : Nat) (l : n ≤ j) : x j = x n := by
      induction l with
      | refl => rfl
      | step a ih => rw [step,idle _ _ (z _ a).2,ih]
    obtain ⟨r,u⟩ := available _ (z n (Nat.le_refl _)).1
    obtain ⟨k,l,f⟩ := wf n r (fun j b => ⟨(z j b).1,by rw [same j b]; exact u⟩)
    exact (z k l).2 (by rw [same k l,f]; exact u)

theorem timeoutOnly (t : Ticket) :
    let x : Nat → Cell := fun _ => ⟨t,.busy⟩
    let e : Nat → Request := fun _ => (t,.timeout)
    law x e ∧ ¬ fair x e ∧ ¬ Trace.often (fun n => (x n).phase = .owned) := by
  intro x e
  refine ⟨?_,?_,?_⟩
  · intro n; simp [x,e,attempt,move,edge,terminal]
  · intro wf
    obtain ⟨_,_,z⟩ := wf 0 (t,.commit) (fun _ _ =>
      ⟨by simp [x],by simp,by rw [enabled]; exact ⟨rfl,rfl⟩⟩)
    cases z
  · intro h
    obtain ⟨_,_,bad⟩ := h 0
    cases bad
end Recovery.Progress.Resource

namespace Recovery.Progress.Resource
open Recovery.Authority Recovery.Boundary
-- Bounded service is an additional quantitative assumption, not weak fairness.
def bounded (x : Nat → Cell) (e : Nat → Request) (B : Nat) :=
  ∀ n, (x n).phase ≠ .owned →
    ∃ j, n ≤ j ∧ j < n+B ∧ useful (x j) (e j)

theorem deadline (x : Nat → Cell) (e : Nat → Request) (step : law x e) {B : Nat}
    (wf : bounded x e B) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ n + 4*B ∧ (x k).phase = .owned := by
  have aux (m i : Nat) (r : cost (x i).phase ≤ m) :
      ∃ k, i ≤ k ∧ k ≤ i + m*B ∧ (x k).phase = .owned := by
    induction m generalizing i with
    | zero =>
      have own : (x i).phase = .owned := by
        cases eq : (x i).phase <;> simp [eq,cost] at r ⊢
      exact ⟨i,by omega,by omega,own⟩
    | succ m ih =>
      by_cases done : ∃ k, i ≤ k ∧ k < i+B ∧ (x k).phase = .owned
      · obtain ⟨k,u,v,w⟩ := done
        exact ⟨k,u,by rw [Nat.succ_mul]; omega,w⟩
      have pending (k) (l : i ≤ k) (h : k < i+B) : (x k).phase ≠ .owned :=
        fun z => done ⟨k,l,h,z⟩
      by_cases own : (x i).phase = .owned
      · exact ⟨i,by omega,by omega,own⟩
      obtain ⟨j,a,b,use⟩ := wf i own
      have weak (k : Nat) (l : i ≤ k) (h : k ≤ j) : cost (x k).phase ≤ m+1 := by
        induction l with
        | refl => exact r
        | @step t le ih =>
          have prev := ih (by omega)
          rw [step]
          by_cases u : useful (x t) (e t)
          · exact Nat.le_trans (Nat.le_of_lt (drop _ _ (pending t le (by omega)) u)) prev
          · rw [idle _ _ u]; exact prev
      have low := drop _ _ (pending j a b) use
      have now := weak j a (by omega)
      obtain ⟨k,l,g,z⟩ := ih (j+1) (by rw [step]; omega)
      exact ⟨k,by omega,by rw [Nat.succ_mul]; omega,z⟩
  exact aux 4 n (by cases (x n).phase <;> decide)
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

-- Rank-preserving changes need not preserve all future observations.
theorem live {S : Type} (rank : S → Nat) (done : S → Prop)
    (active : Nat → Prop) (x : Nat → S) (service : often active)
    (work : ∀ n, ¬ done (x n) → active n → rank (x (n+1)) < rank (x n))
    (edit : ∀ n, ¬ done (x n) → ¬ active n → rank (x (n+1)) ≤ rank (x n)) :
    often (fun n => done (x n)) := by
  apply progress (fun n => rank (x n)) _ active _ work service
  intro n h
  by_cases e : active n
  · exact Nat.le_of_lt (work n h e)
  · exact edit n h e
end Recovery.Progress.Update

namespace Recovery.Progress.Blocking
-- A local transition can be enabled with a supplied peer signal. In the closed
-- product neither party can produce the first signal.
inductive Phase | waiting | sent deriving DecidableEq
def canSend (peer : Phase) := peer = .sent
def edge (x : Phase × Phase) (y : Phase × Phase) :=
  (x.1 = .waiting ∧ canSend x.2 ∧ y = (.sent,x.2)) ∨
  (x.2 = .waiting ∧ canSend x.1 ∧ y = (x.1,.sent))
theorem deadlock : canSend .sent ∧ ¬ ∃ y, edge (.waiting,.waiting) y := by
  simp [edge,canSend]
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
    (stable : ∀ i n, due (start i) (finish i) n → r i (n+1) ≤ r i n)
    (step : ∀ i n, due (start i) (finish i) n → tick i n → r i (n+1) < r i n)
    (fair : ∀ i, often (tick i)) : ∀ i, responds (start i) (finish i) := by
  intro i
  apply (monitor _ _).mpr
  apply progress (r i) _ _ _ _ (fair i)
  · intro n h; exact stable i n (Classical.byContradiction h)
  · intro n h; exact step i n (Classical.byContradiction h)
end Recovery.Progress.Debt

namespace Recovery.Progress.Debt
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
