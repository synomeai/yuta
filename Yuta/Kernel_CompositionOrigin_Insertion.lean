import Yuta.Kernel_CompositionOrigin_Context

/-! Interventions between host steps. The generic experiment contains
neither addresses nor generations. A tick exposes one host step; a probe
may fail or change the continuation. Tests can stop at any cut. -/
namespace CompositionOrigin.Insertion

variable {A S T P : Type}

structure Machine (A S : Type) where
  tick : S → S
  probe : A → S → Option S

namespace Machine
variable (M : Machine A S)

def pass (s : S) : List (Option A) → Prop
  | [] => True
  | none :: xs => pass (M.tick s) xs
  | some a :: xs => ∃ t, M.probe a s = some t ∧ pass t xs

def Same (s t : S) := ∀ xs, M.pass s xs ↔ M.pass t xs

theorem sufficient (f : S → T) :
    (∀ xs, ∃ test : T → Prop, ∀ s, test (f s) ↔ M.pass s xs) ↔
    ∀ s t, f s = f t → M.Same s t := by
  simp only [Yuta.Information.factor,Same]
  exact ⟨fun h s t e xs => h xs s t e,fun h xs s t e => h s t e xs⟩

/-- A projection commuting with every intervention hides its fibres
even against arbitrarily many state-changing insertions. -/
theorem project (N : Machine A T) (f : S → T)
    (step : ∀ s, f (M.tick s) = N.tick (f s))
    (act : ∀ a s, (M.probe a s).map f = N.probe a (f s))
    (s : S) (xs : List (Option A)) :
    M.pass s xs ↔ N.pass (f s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | none => simp only [pass,ih,step]
    | some a =>
      simp only [pass,← act]
      cases h : M.probe a s <;> simp [ih]

def atCut (s : S) : Nat → S
  | 0 => s
  | n+1 => M.tick (atCut s n)

def enabled (s : S) (a : A) (n : Nat) := ∃ t, M.probe a (M.atCut s n) = some t

theorem wait (s : S) (n : Nat) (xs : List (Option A)) :
    M.pass s (List.replicate n none ++ xs) ↔ M.pass (M.atCut s n) xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    have e : List.replicate (n+1) (none : Option A) =
        List.replicate n none ++ [none] := by
      clear ih
      induction n with
      | zero => rfl
      | succ n h => rw [List.replicate_succ, List.replicate_succ, List.cons_append, ← h, List.replicate_succ]
    rw [e,List.append_assoc,ih]
    rfl

theorem observe {s t : S} (e : M.Same s t) (a : A) (n : Nat) :
    M.enabled s a n ↔ M.enabled t a n := by
  have u := e (List.replicate n none ++ [some a])
  rw [M.wait,M.wait] at u
  simpa only [enabled,pass,and_true] using u

/-- Holding is unique successful access in the specified operation
family. It says nothing about other operation families. -/
def sole (op : P → A) (s : S) (p : P) (n : Nat) :=
  M.enabled s (op p) n ∧ ∀ q, M.enabled s (op q) n → q = p

theorem soleUnique {op : P → A} {s : S} {p q : P} {n : Nat}
    (h : M.sole op s p n) (k : M.sole op s q n) : p = q := k.2 _ h.1

theorem soleSame {s t : S} (e : M.Same s t) (op : P → A) (p : P) (n : Nat) :
    M.sole op s p n ↔ M.sole op t p n := by
  simp only [sole,M.observe e]

/-- A bounded excursion of exclusive access, immediately bracketed
by the same lender. The borrower holds cuts l+1 through r-1. -/
def loan (op : P → A) (s : S) (p q : P) (l r : Nat) :=
  p ≠ q ∧ l+1 < r ∧ M.sole op s p l ∧ M.sole op s p r ∧
    ∀ n, l < n → n < r → M.sole op s q n

theorem loanSame {s t : S} (e : M.Same s t) (op : P → A) (p q : P) (l r : Nat) :
    M.loan op s p q l r ↔ M.loan op t p q l r := by
  simp only [loan,M.soleSame e]

theorem endpoints {op : P → A} {s : S} {p q p' q' : P} {l r u v i : Nat}
    (a : M.loan op s p q l r) (b : M.loan op s p' q' u v)
    (h : l < i ∧ i < r) (k : u < i ∧ i < v) :
    l = u ∧ r = v ∧ p = p' ∧ q = q' := by
  obtain ⟨ne,_,al,ar,ax⟩ := a
  obtain ⟨ne',_,bu,bv,bx⟩ := b
  have eq := M.soleUnique (ax i h.1 h.2) (bx i k.1 k.2)
  subst q'
  have left : l = u := by
    rcases Nat.lt_trichotomy l u with e|e|e
    · exact (ne' (M.soleUnique bu (ax u e (by omega)))).elim
    · exact e
    · exact (ne (M.soleUnique al (bx l e (by omega)))).elim
  subst u
  have right : r = v := by
    rcases Nat.lt_trichotomy r v with e|e|e
    · exact (ne (M.soleUnique ar (bx r (by omega) e))).elim
    · exact e
    · exact (ne' (M.soleUnique bv (ax v (by omega) e))).elim
  exact ⟨rfl,right,M.soleUnique al bu,rfl⟩

end Machine

namespace Machine
variable (M : Machine A S)

/-- With nondestructive probes, a table of availability at each cut
is already complete, including for multiple probes at different cuts. -/
theorem passive (read : ∀ a x y, M.probe a x = some y → y = x) (s t : S) :
    M.Same s t ↔ ∀ a n, M.enabled s a n ↔ M.enabled t a n := by
  refine ⟨M.observe,fun h xs => ?_⟩
  suffices ∀ n, M.pass (M.atCut s n) xs ↔ M.pass (M.atCut t n) xs from this 0
  induction xs with
  | nil => exact fun _ => .rfl
  | cons o xs ih =>
    intro n
    cases o with
    | none => exact ih (n+1)
    | some a =>
      have e (x : S) : M.pass (M.atCut x n) (some a :: xs) ↔
          M.enabled x a n ∧ M.pass (M.atCut x n) xs := by
        rw [pass]
        constructor
        · rintro ⟨y,u,v⟩; exact ⟨⟨y,u⟩,read a _ _ u ▸ v⟩
        · rintro ⟨⟨y,u⟩,v⟩; exact ⟨y,u,(read a _ _ u).symm ▸ v⟩
      exact (e s).trans ((and_congr (h a n) (ih n)).trans (e t).symm)

/-- Instrument a machine with a ghost fact about the original object.
The host may preserve it or replace the object on its first step.
The client never reads this fact. -/
def hidden : Machine A (S × Bool × Bool) where
  tick x := (M.tick x.1,x.2.1,x.2.1 && x.2.2)
  probe a x := (M.probe a x.1).map fun y => (y,x.2)

theorem noIdentity (s : S) :
    M.hidden.Same (s,true,true) (s,false,true) ∧
    (M.hidden.tick (s,true,true)).2.2 ≠ (M.hidden.tick (s,false,true)).2.2 := by
  have h := M.hidden.project M Prod.fst (fun _ => rfl)
    (fun a x => by simp only [hidden]; cases M.probe a x.1 <;> rfl)
  exact ⟨fun xs => (h (s,true,true) xs).trans (h (s,false,true) xs).symm,by change true ≠ false; decide⟩
end Machine

/- A handle is an interaction, not a name. A client may save a witness
and try it later. Survival is an operational property of that witness.
No connection to physical identity is assumed here. -/
structure Trace (P : Type) where
  allow : Nat → P → Bool
  survives : Nat → Bool

inductive Probe (P : Type) where
  | use (p : P)
  | save
  | check

structure State (P : Type) where
  host : Trace P
  cut : Nat
  live : Bool

def watch (P : Type) : Machine (Probe P) (State P) where
  tick x := ⟨x.host,x.cut+1,x.live && x.host.survives x.cut⟩
  probe a x := match a with
    | .use p => if x.host.allow x.cut p then some x else none
    | .save => some { x with live := true }
    | .check => if x.live then some x else none

def beginAt (x : Trace P) (n : Nat) : State P := ⟨x,n,false⟩

theorem advance (x : Trace P) (n : Nat) :
    (watch P).atCut (beginAt x 0) n = beginAt x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Machine.atCut,ih]; rfl

theorem useIff (x : Trace P) (n : Nat) (p : P) :
    (watch P).enabled (beginAt x 0) (.use p) n ↔ x.allow n p = true := by
  rw [Machine.enabled,advance]
  cases h : x.allow n p <;> simp [watch,beginAt,h]

def across (P : Type) (n : Nat) : List (Option (Probe P)) :=
  List.replicate n none ++ [some .save,none,some .check]

theorem acrossIff (x : Trace P) (n : Nat) :
    (watch P).pass (beginAt x 0) (across P n) ↔ x.survives n = true := by
  rw [across,Machine.wait,advance]
  cases h : x.survives n <;> simp [Machine.pass,watch,beginAt,h]

/-- These two families of experiments suffice for every interleaving
in the single-witness protocol. -/
theorem full (x y : Trace P) :
    (watch P).Same (beginAt x 0) (beginAt y 0) ↔ x = y := by
  constructor
  · intro h
    have a : x.allow = y.allow := by
      funext n p
      exact Bool.eq_iff_iff.mpr ((useIff x n p).symm.trans
        (((watch P).observe h (.use p) n).trans (useIff y n p)))
    have b : x.survives = y.survives := by
      funext n
      exact Bool.eq_iff_iff.mpr ((acrossIff x n).symm.trans
        ((h (across P n)).trans (acrossIff y n)))
    cases x; cases y; simp_all
  · rintro rfl; exact fun _ => .rfl

def oneCut (x y : Trace P) :=
  ∀ n (xs : List (Probe P)),
    (watch P).pass (beginAt x n) (xs.map some) ↔
    (watch P).pass (beginAt y n) (xs.map some)

theorem oneCutIff (x y : Trace P) : oneCut x y ↔ x.allow = y.allow := by
  constructor
  · intro h
    funext n p
    have e := h n [.use p]
    cases a : x.allow n p <;> cases b : y.allow n p <;>
      simp_all [Machine.pass,watch,beginAt]
  · intro h n xs
    suffices ∀ b, (watch P).pass ⟨x,n,b⟩ (xs.map some) ↔
        (watch P).pass ⟨y,n,b⟩ (xs.map some) from this false
    induction xs with
    | nil => exact fun _ => .rfl
    | cons o xs ih =>
      intro b
      unfold watch at ih
      cases o with
      | save => simp [Machine.pass,watch,ih]
      | use p => cases e : y.allow n p <;> simp [Machine.pass,watch,h,e,ih]
      | check => cases b <;> simp [Machine.pass,watch,ih]

def survivesOn (x : Trace P) (l r : Nat) :=
  ∀ k, l ≤ k → k < r → x.survives k = true

theorem spanTest (x : Trace P) (l n : Nat) :
    (watch P).pass (beginAt x l)
      (some .save :: (List.replicate n none ++ [some .check])) ↔
        survivesOn x l (l+n) := by
  have gen (m : Nat) (b : Bool) :
      (watch P).pass ⟨x,l,b⟩ (List.replicate m none ++ [some .check]) ↔
        b = true ∧ survivesOn x l (l+m) := by
    induction m generalizing l b with
    | zero =>
      have h : survivesOn x l l := fun k u v => by omega
      cases b <;> simp [Machine.pass,watch,h]
    | succ m ih =>
      rw [List.replicate_succ,List.cons_append,Machine.pass]
      change (watch P).pass ⟨x,l+1,b && x.survives l⟩ _ ↔ _
      rw [ih,Bool.and_eq_true]
      unfold survivesOn
      constructor
      · rintro ⟨⟨e,f⟩,h⟩
        refine ⟨e,fun k u v => ?_⟩
        by_cases p : k = l
        · exact p.symm ▸ f
        · exact h k (by omega) (by omega)
      · rintro ⟨e,h⟩
        exact ⟨⟨e,h l (by omega) (by omega)⟩,fun k u v => h k (by omega) (by omega)⟩
  rw [Machine.pass]
  change (∃ z, some (State.mk x l true) = some z ∧ _) ↔ _
  simp [gen]

/-- Forward survival is a composable test on adjacent intervals. -/
theorem splice (x : Trace P) {l m r : Nat} (a : l ≤ m) (b : m ≤ r) :
    survivesOn x l r ↔ survivesOn x l m ∧ survivesOn x m r := by
  unfold survivesOn
  constructor
  · exact fun h => ⟨fun i u v => h i u (by omega),fun i u v => h i (by omega) v⟩
  · rintro ⟨f,g⟩ i u v
    by_cases j : i < m
    · exact f i u j
    · exact g i (by omega) v

/-- Identity of uninterrupted lifetimes as an equivalence of cuts.
No identity label, counter or address is assigned. -/
def lifetime (x : Trace P) : Setoid Nat where
  r i j := survivesOn x (min i j) (max i j)
  iseqv := by
    refine ⟨fun i k u v => by omega,?_,?_⟩
    · intro i j h
      rw [Nat.min_comm,Nat.max_comm]; exact h
    · intro i j m h g k u v
      by_cases e : min i j ≤ k ∧ k < max i j
      · exact h k e.1 e.2
      · exact g k (by omega) (by omega)

def instanceAt (x : Trace P) (i : Nat) := Quotient.mk (lifetime x) i

theorem identityTest (x : Trace P) (i n : Nat) :
    instanceAt x i = instanceAt x (i+n) ↔
    (watch P).pass (beginAt x i)
      (some .save :: (List.replicate n none ++ [some .check])) := by
  rw [spanTest]
  have e : instanceAt x i = instanceAt x (i+n) ↔
      survivesOn x (min i (i+n)) (max i (i+n)) :=
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  simpa using e

/-- A separate semantic claim about continuity is exactly identified
on every interval iff a single tick validates the witness precisely
when the claim holds. Assumes the claim composes by conjunction. -/
theorem calibration (x : Trace P) (C : Nat → Nat → Prop)
    (unit : ∀ i, C i i)
    (step : ∀ i j, i ≤ j → (C i (j+1) ↔ C i j ∧ C j (j+1))) :
    (∀ i j, i ≤ j → (C i j ↔ instanceAt x i = instanceAt x j)) ↔
      ∀ i, C i (i+1) ↔ x.survives i = true := by
  have test (i n : Nat) : instanceAt x i = instanceAt x (i+n) ↔
      survivesOn x i (i+n) := (identityTest ..).trans (spanTest ..)
  have one (i : Nat) : survivesOn x i (i+1) ↔ x.survives i = true :=
    ⟨fun h => h i (by omega) (by omega),fun h k a b => by
      have : k = i := by omega
      exact this.symm ▸ h⟩
  constructor
  · intro h i
    exact (h i (i+1) (by omega)).trans ((test i 1).trans (one i))
  · intro h i j le
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [test]
    clear le
    induction n with
    | zero => exact ⟨fun _ _ u v => by omega,fun _ => unit _⟩
    | succ n ih =>
      rw [Nat.add_succ,step i (i+n) (by omega),
        splice x (m := i+n) (by omega) (by omega),ih,h,one]

def effectiveLoan (x : Trace P) (p q : P) (l r : Nat) :=
  (watch P).loan Probe.use (beginAt x 0) p q l r ∧ instanceAt x l = instanceAt x r

theorem loanRead (x : Trace P) (p q : P) (l n : Nat) :
    effectiveLoan x p q l (l+n) ↔
      (watch P).loan Probe.use (beginAt x 0) p q l (l+n) ∧
      (watch P).pass (beginAt x l)
        (some .save :: (List.replicate n none ++ [some .check])) := by
  rw [effectiveLoan,identityTest]

/-- A concrete round trip. Two parties share no operation at a cut.
The saved witness can expire on the return step. -/
def roundTrip (kept : Bool) : Trace Bool where
  allow n p := decide (p = decide (n = 1))
  survives n := if n = 1 then kept else true

theorem trip (b : Bool) :
    (watch Bool).loan Probe.use (beginAt (roundTrip b) 0) false true 0 2 := by
  have e (n : Nat) :
      (watch Bool).sole Probe.use (beginAt (roundTrip b) 0) (decide (n = 1)) n := by
    simp [Machine.sole,useIff,roundTrip]
  refine ⟨by decide,by decide,e 0,e 2,fun n u v => ?_⟩
  have : n = 1 := by omega
  subst n; exact e 1

theorem tripIff (b : Bool) : effectiveLoan (roundTrip b) false true 0 2 ↔ b = true := by
  rw [effectiveLoan,and_iff_right (trip b),show 2 = 0 + 2 from rfl,
    identityTest,spanTest]
  constructor
  · exact fun h => h 1 (by decide) (by decide)
  · rintro rfl k _ _; simp [roundTrip]

theorem replacement :
    oneCut (roundTrip true) (roundTrip false) ∧
    effectiveLoan (roundTrip true) false true 0 2 ∧
    ¬ effectiveLoan (roundTrip false) false true 0 2 ∧
    ¬ (watch Bool).Same (beginAt (roundTrip true) 0) (beginAt (roundTrip false) 0) := by
  rw [oneCutIff,tripIff,tripIff,full]
  refine ⟨rfl,rfl,by decide,fun h => ?_⟩
  exact Bool.noConfusion (congrArg (fun x => x.survives 1) h)

/-- General lifetime probes cannot identify an owner if two actors
are simultaneously enabled by the operation family. -/
theorem shared :
    ∃ x : Trace Bool, (∀ i j, instanceAt x i = instanceAt x j) ∧
      ∀ n, (∀ p, (watch Bool).enabled (beginAt x 0) (.use p) n) ∧
        ¬ ∃ p, (watch Bool).sole Probe.use (beginAt x 0) p n := by
  let x : Trace Bool := ⟨fun _ _ => true,fun _ => true⟩
  refine ⟨x,fun _ _ => Quotient.sound (s := lifetime x) (fun _ _ _ => rfl),fun n => ?_⟩
  have h (p : Bool) := (useIff x n p).mpr rfl
  refine ⟨h,?_⟩
  rintro ⟨p,_,u⟩
  exact Bool.noConfusion ((u true (h true)).trans (u false (h false)).symm)

/-- Finite online observation is strictly weaker than observing the
whole trace. No fixed cutoff decides whether access ever returns. -/
def permanent : Trace Bool := ⟨fun n p => decide (p = decide (0 < n)),fun _ => true⟩
def untilCut (r : Nat) : Trace Bool :=
  ⟨fun n p => decide (p = decide (0 < n ∧ n < r)),fun _ => true⟩

theorem delayed (k : Nat) :
    let x := untilCut (k+2)
    (∀ n ≤ k, x.allow n = permanent.allow n ∧ x.survives n = permanent.survives n) ∧
    effectiveLoan x false true 0 (k+2) ∧
    ¬ ∃ r, effectiveLoan permanent false true 0 r := by
  intro x
  refine ⟨fun n h => ⟨?_,rfl⟩,⟨?_,?_⟩,?_⟩
  · simp [x,untilCut,permanent,show n < k+2 by omega]
  · simp only [Machine.loan,Machine.sole,useIff,x,untilCut,decide_eq_true_eq]
    refine ⟨by decide,by omega,by simp,by simp,fun n u v => ?_⟩
    simp [u,v]
  · exact Quotient.sound (s := lifetime x) (fun _ _ _ => rfl)
  · rintro ⟨r,⟨_,h,_,⟨p,_⟩,_⟩,_⟩
    have := (useIff permanent r false).mp p
    simp [permanent,show 0 < r by omega] at this

/-- Bound only the number of host steps, not the number of client
actions at each cut. -/
def ticks : List (Option (Probe P)) → Nat
  | [] => 0
  | none :: xs => ticks xs + 1
  | some _ :: xs => ticks xs

theorem finiteTest (x y : Trace P) (k : Nat)
    (e : ∀ n ≤ k, x.allow n = y.allow n ∧ x.survives n = y.survives n)
    (xs : List (Option (Probe P))) (n : Nat) (b : Bool) (h : n + ticks xs ≤ k) :
    (watch P).pass ⟨x,n,b⟩ xs ↔ (watch P).pass ⟨y,n,b⟩ xs := by
  induction xs generalizing n b with
  | nil => rfl
  | cons o xs ih =>
    obtain ⟨a,r⟩ := e n (by omega)
    cases o with
    | none =>
      rw [ticks] at h
      rw [Machine.pass,Machine.pass]
      change (watch P).pass ⟨x,n+1,b && x.survives n⟩ xs ↔
        (watch P).pass ⟨y,n+1,b && y.survives n⟩ xs
      rw [r]; exact ih _ _ (by omega)
    | some p =>
      rw [ticks] at h
      have z (c : Bool) := ih n c h
      unfold watch at z
      cases p with
      | save => simp [Machine.pass,watch,z]
      | check => cases b <;> simp [Machine.pass,watch,z]
      | use q => cases u : y.allow n q <;> simp [Machine.pass,watch,z,a,u]

theorem noDeadline (k : Nat) :
    ∃ x y : Trace Bool,
      (∀ xs, ticks xs ≤ k →
        ((watch Bool).pass (beginAt x 0) xs ↔ (watch Bool).pass (beginAt y 0) xs)) ∧
      (∃ r, effectiveLoan x false true 0 r) ∧ ¬ ∃ r, effectiveLoan y false true 0 r := by
  obtain ⟨e,l,h⟩ := delayed k
  exact ⟨untilCut (k+2),permanent,
    fun xs b => finiteTest _ _ k e xs 0 false (by omega),⟨_,l⟩,h⟩

end CompositionOrigin.Insertion
