import YutaB6
namespace Yuta.B7

-- Complete streams. Terminal or blocked states may be represented by stuttering.
namespace Trace
variable {E : Type}
abbrev Stream (E : Type) := Nat → E
def agree (n : Nat) (x y : Stream E) := ∀ i, i < n → x i = y i
def closure (P : Stream E → Prop) (x : Stream E) :=
  ∀ n, ∃ y, agree n x y ∧ P y
def safety (P : Stream E → Prop) := ∀ x, closure P x → P x
def liveness (P : Stream E → Prop) := ∀ x, closure P x
def rest (P : Stream E → Prop) (x : Stream E) := closure P x → P x

theorem split (P : Stream E → Prop) :
    safety (closure P) ∧ liveness (rest P) ∧
    ∀ x, P x ↔ closure P x ∧ rest P x := by
  refine ⟨?_,?_,?_⟩
  · intro x h n
    obtain ⟨y,e,c⟩ := h n
    obtain ⟨z,d,p⟩ := c n
    exact ⟨z,fun i k => (e i k).trans (d i k),p⟩
  · intro x n
    by_cases h : closure P x
    · obtain ⟨y,e,p⟩ := h n
      exact ⟨y,e,fun _ => p⟩
    · exact ⟨x,fun _ _ => rfl,fun a => False.elim (h a)⟩
  · exact fun x => ⟨fun p => ⟨fun _ => ⟨x,fun _ _ => rfl,p⟩,fun _ => p⟩,fun h => h.2 h.1⟩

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
end Trace

namespace Game
open Trace
-- At each round the controller selects a command, then the environment replies.
structure Arena (S : Type) where
  safe : S → Bool
  goal : S → Bool
  next : S → Nat → Bool → S
  actions : List Nat
variable {S : Type} (g : Arena S)
def wins (x : Nat → S) := (∀ n, g.safe (x n) = true) ∧ often (fun n => g.goal (x n) = true)

structure Plan (S : Type) where
  inside : S → Bool
  rank : S → Nat
  choose : S → Nat

def goodAt (p : Plan S) (s : S) : Bool :=
  !p.inside s || (g.safe s && g.actions.contains (p.choose s) &&
    [false,true].all (fun b =>
      let t := g.next s (p.choose s) b
      p.inside t && (g.goal s || decide (p.rank t < p.rank s))))

theorem step (p : Plan S) (ok : ∀ s, goodAt g p s = true) (s : S)
    (h : p.inside s = true) :
    g.safe s = true ∧ p.choose s ∈ g.actions ∧ ∀ b, p.inside (g.next s (p.choose s) b) = true ∧
      (g.goal s = true ∨ p.rank (g.next s (p.choose s) b) < p.rank s) := by
  have z := ok s
  simp only [goodAt,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at z
  exact ⟨z.1.1,z.1.2,fun b => z.2 b (by cases b <;> simp)⟩

theorem winning (p : Plan S) (ok : ∀ s, goodAt g p s = true) (x : Nat → S)
    (start : p.inside (x 0) = true)
    (law : ∀ n, ∃ b, x (n+1) = g.next (x n) (p.choose (x n)) b) :
    wins g x := by
  have inv (n : Nat) : p.inside (x n) = true := by
    induction n with
    | zero => exact start
    | succ n ih =>
      obtain ⟨b,e⟩ := law n
      rw [e]
      exact ((step g p ok _ ih).2.2 b).1
  refine ⟨fun n => (step g p ok _ (inv n)).1,?_⟩
  intro n
  apply Classical.byContradiction
  intro no
  apply descent (fun i => p.rank (x i)) n
  intro i hi
  obtain ⟨b,e⟩ := law i
  rw [e]
  exact ((step g p ok _ (inv i)).2.2 b).2.resolve_left (fun h => no ⟨i,hi,h⟩)

def machine (p : Plan S) : B6.Check.CPU Unit S :=
  fun s => .req (p.choose s) (fun b => g.next s (p.choose s) b)
end Game
end Yuta.B7

namespace Yuta.B7.Game
open Trace
variable {S : Type} (g : Arena S)

def blocks (p : Plan S) (s : S) (a : Nat) (b : Bool) :=
  let t := g.next s a b
  !p.inside t && decide (p.rank t ≤ p.rank s) &&
    (!g.goal s || decide (p.rank t < p.rank s))
def defend (p : Plan S) (s : S) (a : Nat) := if blocks g p s a false then false else true
def badAt (p : Plan S) (s : S) :=
  p.inside s || !g.safe s ||
    g.actions.all (fun a => blocks g p s a (defend g p s a))

theorem losing (p : Plan S) (ok : ∀ s, badAt g p s = true) (x : Nat → S)
    (start : p.inside (x 0) = false)
    (law : ∀ n, ∃ a ∈ g.actions, x (n+1) = g.next (x n) a (defend g p (x n) a)) :
    ¬ wins g x := by
  rintro ⟨safe,live⟩
  have one (i : Nat) (h : p.inside (x i) = false) :
      p.inside (x (i+1)) = false ∧ p.rank (x (i+1)) ≤ p.rank (x i) ∧
      (g.goal (x i) = true → p.rank (x (i+1)) < p.rank (x i)) := by
    obtain ⟨a,m,e⟩ := law i
    have r := ok (x i)
    simp only [badAt,h,safe,Bool.not_true,Bool.false_or,List.all_eq_true] at r
    have k := r a m
    unfold blocks at k
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Bool.or_eq_true] at k
    rw [e]
    exact ⟨k.1.1,k.1.2,fun v => k.2.resolve_left (by simp [v])⟩
  have inv (i : Nat) : p.inside (x i) = false := by
    induction i with
    | zero => exact start
    | succ i ih => exact (one i ih).1
  obtain ⟨_,_,f⟩ := progress (fun i => p.rank (x i)) (fun _ => False) _
    (fun i _ => (one i (inv i)).2.1) (fun i _ => (one i (inv i)).2.2) live 0
  exact f

-- Outer descending sets exclude non-recurrent states. The inner expansion
-- computes distances to a goal that can safely start the next round.
variable [DecidableEq S]
def pre (z : List S) (s : S) (a : Nat) :=
  [false,true].all fun b => z.contains (g.next s a b)
def target (z : List S) (s : S) :=
  g.goal s && g.actions.any (pre g z s)
def attract (all z : List S) : Nat → List S
  | 0 => all.filter fun s => g.safe s && target g z s
  | n+1 =>
    let last := attract all z n
    all.filter fun s => g.safe s && (target g z s || g.actions.any (pre g last s))
def outer (all : List S) : Nat → List S
  | 0 => all
  | n+1 => attract g all (outer all n) all.length

def synth (all : List S) : Plan S :=
  let n := all.length
  let z := outer g all n
  let yes := fun s => z.contains s
  let dist := fun s => ((List.range (n+1)).find? fun i => (attract g all z i).contains s).getD (n+1)
  let lost := fun s => ((List.range (n+1)).find? fun i => !(outer g all i).contains s).getD (n+1)
  let rank := fun s => if yes s then dist s else lost s
  let choose := fun s =>
    let dst := if target g z s then z else attract g all z (dist s - 1)
    (g.actions.find? (pre g dst s)).getD 0
  ⟨yes,rank,choose⟩

def audit (all : List S) (p : Plan S) : Bool :=
  !g.actions.isEmpty && all.all fun s => goodAt g p s && badAt g p s

structure Certificate (S : Type) (g : Arena S) where
  plan : Plan S
  legal : g.actions ≠ []
  yes : ∀ s, goodAt g plan s = true
  no : ∀ s, badAt g plan s = true

def certify (all : List S) (cover : ∀ s, s ∈ all) : Option (Certificate S g) :=
  let p := synth g all
  if h : audit g all p then
    have ok := (Bool.and_eq_true _ _).mp h
    have each := fun s => (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok.2 s (cover s))
    some ⟨p,by simpa using ok.1,fun s => (each s).1,fun s => (each s).2⟩
  else none
end Yuta.B7.Game

namespace Yuta.B7.Parts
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
end Yuta.B7.Parts

namespace Yuta.B7.Live
open B6.Check B6.Online
variable {S X L : Type} [DecidableEq S] [DecidableEq X]
def history (events : Nat → Input S) : Nat → List (Input S)
  | 0 => []
  | n+1 => history events n ++ [events n]
def cleared (p : CPU X S) (h : Pool S L) (i : Nat) (xs : List (Input S)) :=
  (play p xs h).1 i = none
theorem transfer (p : CPU X S) (states : List S) (pairs : List (S × S))
    (all : ∀ s, s ∈ states) (cover : ∀ s t, (s,t) ∈ pairs)
    (e : Nat → Input S) (h : Pool S L)
    (ok : ∀ n, pass p states pairs (e n) = true) (i : Nat) :
    (∃ n, cleared p h i (history e n)) ↔
    (∃ n, cleared p h i (skip (history e n))) := by
  have cert (n) : (history e n).all (pass p states pairs) = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [history,ih,ok]
  apply exists_congr
  intro n
  have r := (verified p states pairs all cover _ h (cert n)).1 i
  unfold cleared
  generalize (play p (history e n) h).1 i = a at r ⊢
  generalize (play p (skip (history e n)) h).1 i = b at r ⊢
  cases r <;> simp
end Yuta.B7.Live

namespace Yuta.B7.Resource
open K11.H.Authority K11.H.Boundary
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
end Yuta.B7.Resource

namespace Yuta.B7.Game
open Trace
variable {S : Type} (g : Arena S)
-- Execution for any sequence of responses.
def state (p : Plan S) (s : S) (b : Nat → Bool) : Nat → S
  | 0 => s
  | n+1 => let u := state p s b n; g.next u (p.choose u) (b n)

theorem generated (c : Certificate S g) (s : S) (h : c.plan.inside s = true)
    (b : Nat → Bool) : wins g (state g c.plan s b) :=
  winning g c.plan c.yes _ h (fun n => ⟨b n,rfl⟩)

-- No program choosing legal commands can win outside. Memory can encode history.
def controllerRun {M : Type} (p : Plan S) (init : S × M)
    (choose : S → M → Nat) (update : S → M → Bool → M) : Nat → S × M
  | 0 => init
  | n+1 =>
    let (s,m) := controllerRun p init choose update n
    let a := choose s m
    let b := defend g p s a
    (g.next s a b, update s m b)

theorem impossible (c : Certificate S g) (s : S) (h : c.plan.inside s = false)
    {M : Type} (m : M) (choose : S → M → Nat) (update : S → M → Bool → M)
    (legal : ∀ x u, choose x u ∈ g.actions) :
    ¬ wins g (fun n => (controllerRun g c.plan (s,m) choose update n).1) := by
  apply losing g c.plan c.no _ h
  intro n
  let u := controllerRun g c.plan (s,m) choose update n
  exact ⟨_,legal u.1 u.2,rfl⟩

-- Interpret the generated B6 machine with a response stream.
def stepCPU (p : B6.Check.CPU Unit S) (s : S) (b : Bool) :=
  match p s with
  | .ret _ => s
  | .req _ k => k b
def runCPU (p : B6.Check.CPU Unit S) (s : S) (b : Nat → Bool) : Nat → S
  | 0 => s
  | n+1 => stepCPU p (runCPU p s b n) (b n)

theorem compiled (c : Certificate S g) (s : S) (h : c.plan.inside s = true)
    (b : Nat → Bool) : wins g (runCPU (machine g c.plan) s b) :=
  winning g c.plan c.yes _ h (fun n => ⟨b n,rfl⟩)
end Yuta.B7.Game

namespace Yuta.B7.Resource
open K11.H.Authority K11.H.Boundary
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
end Yuta.B7.Resource

namespace Yuta.B7.Update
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
end Yuta.B7.Update

namespace Yuta.B7.Blocking
-- A local transition can be enabled with a supplied peer signal. In the closed
-- product neither party can produce the first signal.
inductive Phase | waiting | sent deriving DecidableEq
def canSend (peer : Phase) := peer = .sent
def edge (x : Phase × Phase) (y : Phase × Phase) :=
  (x.1 = .waiting ∧ canSend x.2 ∧ y = (.sent,x.2)) ∨
  (x.2 = .waiting ∧ canSend x.1 ∧ y = (x.1,.sent))
theorem deadlock : canSend .sent ∧ ¬ ∃ y, edge (.waiting,.waiting) y := by
  simp [edge,canSend]
end Yuta.B7.Blocking
#print axioms Yuta.B7.Trace.split
#print axioms Yuta.B7.Parts.pipeline
#print axioms Yuta.B7.Live.transfer
#print axioms Yuta.B7.Game.compiled
#print axioms Yuta.B7.Game.impossible
#print axioms Yuta.B7.Resource.recurring
#print axioms Yuta.B7.Resource.deadline
#print axioms Yuta.B7.Update.live

namespace Yuta.B7.Debt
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
end Yuta.B7.Debt
#print axioms Yuta.B7.Debt.perTicket

namespace Yuta.B7.Debt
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
end Yuta.B7.Debt
