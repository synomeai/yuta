import Yuta.Ownership_CompositionOrigin_EvaluationOrder
import Yuta.Kernel_CompositionOrigin_Insertion

/-! Reordering is relative to the competing computations. We observe both
returned values in their original slots and the final store. Agents may
sequence their own actions freely. Only distinct agents must commute. -/
namespace CompositionOrigin.RelationalBorrow
open EvaluationOrder

section Programs
variable {M : Type → Type} [Monad M] [LawfulMonad M] {A B C E F : Type}
  {Out : E → Type} {Ret : F → Type}

theorem reverseSwap {x : M A} {y : M B} (h : Swap x y) : Swap y x := by
  simpa only [Swap, bind_assoc, pure_bind] using
    congrArg (fun m : M (A × B) => m >>= fun p => pure (p.2,p.1)) h.symm

theorem commuteBind {x : M A} {y : M B} {k : B → M C}
    (h : Swap x y) (g : ∀ b, Swap x (k b)) : Swap x (y >>= k) := by
  have eq := congrArg (fun m : M (A × B) => m >>= fun p =>
    k p.2 >>= fun c => pure (p.1,c)) h
  simp only [bind_assoc, pure_bind] at eq
  unfold Swap at *
  simp only [bind_assoc, g]
  exact eq

def execute (ops : ∀ e, M (Out e)) (t : Tree E Out Unit A) :=
  eval ops (pure ()) t

theorem liftSwap (x : M A) (ops : ∀ e, M (Out e)) (h : ∀ e, Swap x (ops e))
    (t : Tree E Out Unit B) : Swap x (execute ops t) := by
  unfold execute
  induction t with
  | ret => simp [eval, Swap]
  | read k ih => simpa only [eval,pure_bind] using ih ()
  | act e k ih => rw [eval]; exact commuteBind (h e) ih

/-- Complete even for programs that branch on earlier replies. -/
theorem programs_iff (l : ∀ e, M (Out e)) (r : ∀ f, M (Ret f)) :
    (∀ (X Y : Type) (t : Tree E Out Unit X) (u : Tree F Ret Unit Y),
      Swap (execute l t) (execute r u)) ↔ ∀ e f, Swap (l e) (r f) := by
  constructor
  · intro h e f
    simpa [execute,eval] using h (Out e) (Ret f) (.act e .ret) (.act f .ret)
  · intro h _ _ t u
    exact liftSwap _ r (fun f => reverseSwap (liftSwap _ l
      (fun e => reverseSwap (h e f)) t)) u
end Programs

section Heap
variable {I H : Type} [DecidableEq I]
abbrev Heap (I : Type) := I → Bool
abbrev Action := Option Bool

def put (i : I) (b : Bool) (s : Heap I) : Heap I := fun j => if j = i then b else s j

/-- None reads. A blind write returns a constant and never reveals the old bit. -/
def op (i : I) : Action → StateM (Heap I) Bool
  | none => peek fun s => s i
  | some b => fun s => (false,put i b s)

theorem readWrite (i j : I) (b : Bool) :
    Swap (op i none) (op j (some b)) ↔ i ≠ j := by
  rw [op, peek_swap]
  change (∀ s : Heap I, put j b s i = s i) ↔ _
  constructor
  · intro h e
    subst j
    have := h (fun _ => !b)
    cases b <;> simp [put] at this
  · intro h s; simp [put,h]

theorem writes (i j : I) (b c : Bool) :
    Swap (op i (some b)) (op j (some c)) ↔ i ≠ j ∨ b = c := by
  constructor
  · intro h
    by_cases e : i = j
    · subst j
      right
      have eq := congrArg (fun m : StateM (Heap I) (Bool × Bool) =>
        (m.run (fun _ => false)).2 i) h
      change put i b (put i c _) i = put i c (put i b _) i at eq
      simpa [put] using eq
    · exact .inl e
  · intro h
    apply StateT.ext
    intro s
    change ((false,false),put i b (put j c s)) = ((false,false),put j c (put i b s))
    congr 1
    funext k
    simp only [put]
    grind

theorem alias_iff (loc : H → I) (p q : H) (a b : Action) :
    Swap (op (loc p) a) (op (loc q) b) ↔ loc p ≠ loc q ∨ a = b := by
  cases a <;> cases b
  · exact iff_of_true rfl (.inr rfl)
  · simp [readWrite]
  · rw [show Swap (op (loc p) _) (op (loc q) none) ↔
        Swap (op (loc q) none) (op (loc p) _) from ⟨reverseSwap, reverseSwap⟩]
    simp [readWrite, ne_comm]
  · simp [writes]
end Heap

variable {P : Type}
abbrev Policy (P : Type) := P → Action → Prop

/-- A policy for one alias class. No owner, reader count or mode. -/
def Independent (L : Policy P) :=
  ∀ p q, p ≠ q → ∀ a b, L p a → L q b → a = b

section Handles
variable {I H : Type} [DecidableEq I] (loc : H → I) (allowed : P → H → Action → Prop)

def atCell (i : I) : Policy P := fun p a => ∃ h, loc h = i ∧ allowed p h a

abbrev Cmd (p : P) := {z : H × Action // allowed p z.1 z.2}
def perform (p : P) (c : Cmd allowed p) := op (loc c.val.1) c.val.2

/-- Independent checking is exact per alias class, not per handle. -/
theorem local_iff :
    (∀ p q, p ≠ q → ∀ (X Y : Type)
      (t : Tree (Cmd allowed p) (fun _ => Bool) Unit X)
      (u : Tree (Cmd allowed q) (fun _ => Bool) Unit Y),
      Swap (execute (perform loc allowed p) t) (execute (perform loc allowed q) u)) ↔
    ∀ i, Independent (atCell loc allowed i) := by
  simp only [programs_iff]
  constructor
  · rintro h i p q ne a b ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
    exact ((alias_iff loc x y a b).mp
      (h p q ne ⟨(x,a),ha⟩ ⟨(y,b),hb⟩)).resolve_left (fun n => n (hx.trans hy.symm))
  · rintro h p q ne ⟨⟨x,a⟩,ha⟩ ⟨⟨y,b⟩,hb⟩
    apply (alias_iff loc x y a b).mpr
    by_cases e : loc x = loc y
    · exact .inr (h (loc y) p q ne a b ⟨x,e,ha⟩ ⟨y,rfl,hb⟩)
    · exact .inl e
end Handles

def Includes (K L : Policy P) := ∀ p a, L p a → K p a
def Maximal (L : Policy P) :=
  Independent L ∧ ∀ K, Independent K → Includes K L → Includes L K
def exclusive (p : P) : Policy P := fun q _ => q = p
def common (a : Action) : Policy P := fun _ b => b = a

/-- Two distinct actions suffice to exclude all competitors. -/
theorem exclusion {L : Policy P} (h : Independent L) {p : P} {a b : Action}
    (ha : L p a) (hb : L p b) (ne : a ≠ b) : Includes (exclusive p) L := by
  intro q c hc
  apply Classical.byContradiction
  intro diff
  exact ne ((h q p diff c a hc ha).symm.trans (h q p diff c b hc hb))

theorem exclusiveMax (p : P) : Maximal (exclusive p) := by
  constructor
  · intro x y ne a b hx hy
    exact (ne (hx.trans hy.symm)).elim
  · intro K h inc
    exact exclusion h (inc p none rfl) (inc p (some true) rfl) (by decide)

theorem commonMax (two : ∀ p : P, ∃ q, p ≠ q) (a : Action) :
    Maximal (common a : Policy P) := by
  constructor
  · intro p q _ b c hb hc
    exact hb.trans hc.symm
  · intro K h inc p b hb
    obtain ⟨q,ne⟩ := two p
    exact h p q ne b a hb (inc q a rfl)

theorem covers {L : Policy P} (h : Independent L) :
    (∃ p, Includes (exclusive p) L) ∨ ∃ a, Includes (common a) L := by
  by_cases multi : ∃ p a b, L p a ∧ L p b ∧ a ≠ b
  · obtain ⟨p,_,_,ha,hb,d⟩ := multi
    exact .inl ⟨p,exclusion h ha hb d⟩
  right
  by_cases live : ∃ p a, L p a
  · obtain ⟨p,a,ha⟩ := live
    refine ⟨a,fun q b hb => ?_⟩
    by_cases e : q = p
    · subst q
      exact Classical.byContradiction fun ne => multi ⟨p,b,a,hb,ha,ne⟩
    · exact h q p e b a hb ha
  · exact ⟨none,fun p a ha => (live ⟨p,a,ha⟩).elim⟩

theorem maximal_iff (two : ∀ p : P, ∃ q, p ≠ q) (L : Policy P) :
    Maximal L ↔ (∃ p, L = exclusive p) ∨ ∃ a, L = common a := by
  constructor
  · intro h
    have eq (K : Policy P) (ok : Maximal K) (inc : Includes K L) : L = K := by
      funext p a
      exact propext ⟨inc p a,h.2 K ok.1 inc p a⟩
    rcases covers h.1 with ⟨p,i⟩ | ⟨a,i⟩
    · exact .inl ⟨p,eq _ (exclusiveMax p) i⟩
    · exact .inr ⟨a,eq _ (commonMax two a) i⟩
  · rintro (⟨p,rfl⟩ | ⟨a,rfl⟩)
    · exact exclusiveMax p
    · exact commonMax two a

/-- A write permission permits the caller to choose the payload.
No assumption that a writer also has permission to read. -/
def ArbitraryWrites (L : Policy P) :=
  ∀ p b, L p (some b) → ∀ c, L p (some c)

theorem writer {L : Policy P} (h : Independent L) (a : ArbitraryWrites L)
    {p : P} {b : Bool} (w : L p (some b)) : Includes (exclusive p) L :=
  exclusion h (a p b w true) (a p b w false) (by decide)

theorem readers_writer (two : ∀ p : P, ∃ q, p ≠ q) (L : Policy P) :
    Maximal L ∧ ArbitraryWrites L ↔ (∃ p, L = exclusive p) ∨ L = common none := by
  rw [maximal_iff two]
  constructor
  · rintro ⟨(e | ⟨a,rfl⟩),any⟩
    · exact .inl e
    cases a with
    | none => exact .inr rfl
    | some b =>
      by_cases hp : Nonempty P
      · obtain ⟨p⟩ := hp
        have bad : some (!b) = some b := any p b rfl (!b)
        cases b <;> contradiction
      · right; funext p; exact (hp ⟨p⟩).elim
  · rintro (⟨p,rfl⟩ | rfl)
    · exact ⟨.inl ⟨p,rfl⟩,fun _ _ h _ => h⟩
    · exact ⟨.inr ⟨none,rfl⟩,fun _ _ h _ => by cases h⟩

theorem blindSharing :
    Maximal (common (some true) : Policy Bool) ∧
    ¬ ArbitraryWrites (common (some true) : Policy Bool) := by
  refine ⟨commonMax (fun p => ⟨!p,by cases p <;> decide⟩) _, fun h => ?_⟩
  have bad : some false = some true := h false true rfl false
  contradiction

/-- No maximality or choice of payload is needed for this result. -/
theorem freeze {L : Policy P} (h : Independent L) {p q : P}
    (r : L p none) (d : q ≠ p) (b : Bool) : ¬ L q (some b) := by
  intro w
  have := h q p d _ _ w r
  contradiction

section Interval
open Insertion
variable (L : Nat → Policy P)

/-- Snapshot stability at any cut, including interference by the reader
itself. Each cut has its own set of possible intervening operations. -/
abbrev Offered (n : Nat) := {a : Action // ∃ p, L n p a}
def event (n : Nat) (a : Offered L n) := op () a.val

def StableAt (n : Nat) :=
  ∀ (B : Type) (t : Tree (Offered L n) (fun _ => Bool) Bool B),
    eval (event L n) (op () none) t = once (event L n) (op () none) t

theorem stable_iff (n : Nat) :
    StableAt L n ↔ ∀ p b, ¬ L n p (some b) := by
  unfold StableAt
  rw [exactTests]
  constructor
  · rintro ⟨_,_,sw⟩ p b w
    exact (readWrite () () b).mp (sw ⟨some b,p,w⟩) rfl
  · intro h
    refine ⟨rfl,rfl,?_⟩
    rintro ⟨(_ | b),p,a⟩
    · rfl
    · exact (h p b a).elim

theorem sharedWindow (safe : ∀ n, Independent (L n)) {p q : P} (ne : p ≠ q)
    {l r : Nat} (reads : ∀ n, l ≤ n → n < r → L n p none ∧ L n q none) :
    ∀ n, l ≤ n → n < r → StableAt L n := by
  intro n lo hi
  obtain ⟨a,b⟩ := reads n lo hi
  apply (stable_iff L n).mpr
  intro z
  by_cases e : z = p
  · subst z; exact freeze (safe n) b ne
  · exact freeze (safe n) a e

/- Project only the availability of writes. Survival is a distinct test. -/
variable (x : Trace P)
def Tracks := ∀ n p, x.allow n p = true ↔ ∃ b, L n p (some b)

theorem sole_iff (safe : ∀ n, Independent (L n)) (any : ∀ n, ArbitraryWrites (L n))
    (obs : Tracks L x) (n : Nat) (p : P) :
    (watch P).sole Probe.use (beginAt x 0) p n ↔ ∃ b, L n p (some b) := by
  unfold Tracks at obs
  simp only [Machine.sole,useIff,obs]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨b,w⟩ := h
  rintro q ⟨c,v⟩
  exact writer (safe n) (any n) w q _ v

theorem loan_iff (safe : ∀ n, Independent (L n)) (any : ∀ n, ArbitraryWrites (L n))
    (obs : Tracks L x) (p q : P) (l r : Nat) :
    effectiveLoan x p q l r ↔
      p ≠ q ∧ l+1 < r ∧ (∃ b, L l p (some b)) ∧ (∃ b, L r p (some b)) ∧
      (∀ n, l < n → n < r → ∃ b, L n q (some b)) ∧ instanceAt x l = instanceAt x r := by
  simp only [effectiveLoan,Machine.loan,sole_iff L x safe any obs,and_assoc]

theorem suspended (safe : ∀ n, Independent (L n)) (any : ∀ n, ArbitraryWrites (L n))
    (obs : Tracks L x) {p q : P} {l r : Nat} (h : effectiveLoan x p q l r)
    {n : Nat} (lo : l < n) (hi : n < r) (a : Action) : ¬ L n p a := by
  obtain ⟨ne,_,_,_,during,_⟩ := (loan_iff L x safe any obs p q l r).mp h
  obtain ⟨_,w⟩ := during n lo hi
  exact fun hp => ne (writer (safe n) (any n) w p a hp)

end Interval

/-- Forget time only for the snapshot test. The union need not itself
be an independent policy. Any ordering of actions offered in [l,r)
is allowed in this test, with repetitions and response-dependent branches. -/
def window (L : Nat → Policy P) (l r : Nat) : Policy P :=
  fun p a => ∃ n, l ≤ n ∧ n < r ∧ L n p a

theorem window_iff (L : Nat → Policy P) (l r : Nat) :
    StableAt (fun _ => window L l r) 0 ↔ ∀ n, l ≤ n → n < r → StableAt L n := by
  simp only [stable_iff,window]
  constructor
  · exact fun h n a b p c w => h p c ⟨n,a,b,w⟩
  · rintro h p c ⟨n,a,b,w⟩
    exact h n a b p c w

theorem selfWrite :
    ∃ L : Nat → Policy Bool, (∀ n, Independent (L n)) ∧
      L 0 true none ∧ ¬ StableAt L 0 := by
  refine ⟨fun _ => exclusive true,fun _ => (exclusiveMax true).1,rfl,?_⟩
  rw [stable_iff]
  exact fun h => h true false rfl

open Insertion

/-- Identical maximal permissions, including the actual write payloads,
do not prove uninterrupted identity. -/
theorem samePolicies :
    ∃ L : Nat → Policy Bool,
      (∀ n, Maximal (L n) ∧ ArbitraryWrites (L n)) ∧
      (∀ kept, Tracks L (roundTrip kept)) ∧
      effectiveLoan (roundTrip true) false true 0 2 ∧
      ¬ effectiveLoan (roundTrip false) false true 0 2 := by
  refine ⟨fun n => exclusive (decide (n = 1)),
    fun _ => ⟨exclusiveMax _,fun _ _ h _ => h⟩,?_,
    replacement.2.1,replacement.2.2.1⟩
  intro kept n p
  simp [roundTrip,exclusive]

/-- Checking only endpoints misses an intervening change. -/
theorem restored :
    Swap (peek (id : Bool → Bool)) (toggle >>= fun _ => toggle) ∧
    ¬ Swap (peek (id : Bool → Bool)) toggle := by
  refine ⟨(peek_swap _ _).mpr ?_,lateRead.2.2⟩
  intro s
  cases s <;> rfl

/-- Weaker than arbitrary payloads on partial policies. A writer can do
something distinguishable from that one write, possibly just a read. -/
def Alternative (L : Policy P) :=
  ∀ p b, L p (some b) → ∃ a, L p a ∧ a ≠ some b

theorem boundary (two : ∀ p : P, ∃ q, p ≠ q) (L : Policy P) :
    Maximal L ∧ Alternative L ↔ (∃ p, L = exclusive p) ∨ L = common none := by
  rw [← readers_writer two]
  constructor
  · rintro ⟨h,alt⟩
    refine ⟨h,fun p b w c => ?_⟩
    obtain ⟨a,v,d⟩ := alt p b w
    exact h.2 _ (exclusiveMax p).1 (exclusion h.1 v w d) p (some c) rfl
  · rintro ⟨h,any⟩
    refine ⟨h,fun p b w => ⟨some (!b),any p b w (!b),?_⟩⟩
    cases b <;> decide

theorem partialGap :
    ∃ L : Policy Bool, Independent L ∧ Alternative L ∧ ¬ ArbitraryWrites L := by
  refine ⟨fun p a => p = true ∧ a ≠ some false,?_,?_,?_⟩
  · exact fun _ _ ne _ _ h k => (ne (h.1.trans k.1.symm)).elim
  · exact fun _ _ h => ⟨none,⟨h.1,by decide⟩,by simp⟩
  · exact fun h => (h true true ⟨rfl,by decide⟩ false).2 rfl

end CompositionOrigin.RelationalBorrow
