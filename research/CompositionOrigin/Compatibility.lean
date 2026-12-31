import research.CompositionOrigin.Sharing

/-! Finite multisets presented by lists modulo permutation. No join,
resource counts, ownership tags or extraction operation are inputs.
The quotient further identifies bags with the same admissible additions. -/
namespace CompositionOrigin.Compatibility
open Sharing Comprehension

variable {A B : Type}
structure Policy (A : Type) where
  ok : List A → Prop
  perm : ∀ {x y}, List.Perm x y → (ok x ↔ ok y)

namespace Policy
variable (P : Policy A)

def Same (x y : List A) := ∀ z, P.ok (x ++ z) ↔ P.ok (y ++ z)

theorem sound {x y} (h : P.Same x y) : P.ok x ↔ P.ok y := by
  simpa using h []

theorem permSame {x y} (e : List.Perm x y) : P.Same x y :=
  fun z => P.perm (e.append_right z)

theorem congr {x y u v} (a : P.Same x y) (b : P.Same u v) :
    P.Same (x ++ u) (y ++ v) := by
  have right {l r : List A} (h : P.Same l r) (s t : List A) :
      P.ok (l ++ s ++ t) ↔ P.ok (r ++ s ++ t) := by
    simpa only [List.append_assoc] using h (s ++ t)
  intro z
  exact (right a u z).trans ((P.permSame List.perm_append_comm z).trans
    ((right b y z).trans (P.permSame List.perm_append_comm z)))

def rel : Setoid (List A) where
  r := P.Same
  iseqv := ⟨fun _ _ => .rfl,fun h z => (h z).symm,fun h k z => (h z).trans (k z)⟩

abbrev Resource := Quotient P.rel
def obs (x : List A) : P.Resource := Quotient.mk P.rel x
def zero : P.Resource := P.obs []
def plus : P.Resource → P.Resource → P.Resource :=
  Quotient.lift₂ (fun x y => P.obs (x ++ y))
    (fun _ _ _ _ h k => Quotient.sound (P.congr h k))
def valid : P.Resource → Prop :=
  Quotient.lift P.ok (fun _ _ h => propext (P.sound h))

theorem exactObs (x y : List A) : P.obs x = P.obs y ↔ P.Same x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem unit (x : P.Resource) : P.plus P.zero x = x :=
  Quotient.inductionOn x (fun _ => rfl)

theorem comm (x y : P.Resource) : P.plus x y = P.plus y x :=
  Quotient.inductionOn₂ x y (fun _ _ => Quotient.sound (P.permSame List.perm_append_comm))

theorem assoc (x y z : P.Resource) :
    P.plus (P.plus x y) z = P.plus x (P.plus y z) :=
  Quotient.inductionOn₃ x y z (fun a b c => congrArg P.obs (List.append_assoc a b c))

/-- Any summary that can answer every future compatibility query
determines this quotient, even if the summary has no composition. -/
theorem minimal (f : List A → B) :
    (∀ x y, f x = f y → P.obs x = P.obs y) ↔
    ∃ test : B → List A → Prop, ∀ x z, test (f x) z ↔ P.ok (x ++ z) := by
  constructor
  · intro h
    refine ⟨fun b z => ∃ x, f x = b ∧ P.ok (x ++ z), fun x z => ?_⟩
    exact ⟨fun ⟨y,e,p⟩ => ((P.exactObs y x).mp (h y x e) z).mp p,
      fun p => ⟨x,rfl,p⟩⟩
  · rintro ⟨t,h⟩ x y e
    apply (P.exactObs x y).mpr
    intro z; rw [← h,← h y,e]

/-- Partial version: retain only valid inputs and valid result. -/
def join : Join P.Resource := fun a b c =>
  P.valid a ∧ P.valid b ∧ P.valid c ∧ P.plus a b = c

theorem unique {x y u v} (p : P.join x y u) (q : P.join x y v) : u = v :=
  p.2.2.2.symm.trans q.2.2.2

theorem parenthesis (x y z w : P.Resource) :
    (∃ u, P.join x y u ∧ P.join u z w) ↔
    P.valid x ∧ P.valid y ∧ P.valid z ∧ P.valid w ∧
    P.plus (P.plus x y) z = w ∧ P.valid (P.plus x y) := by
  constructor
  · rintro ⟨_,⟨a,b,d,rfl⟩,_,c,e,k⟩; exact ⟨a,b,c,e,k,d⟩
  · rintro ⟨a,b,c,e,k,d⟩; exact ⟨_,⟨a,b,d,rfl⟩,d,c,e,k⟩

theorem partialIff :
    (∀ x y z w, (∃ u, P.join x y u ∧ P.join u z w) ↔
      ∃ v, P.join y z v ∧ P.join x v w) ↔
    ∀ x y z, P.valid x → P.valid y → P.valid z → P.valid (P.plus x (P.plus y z)) →
      (P.valid (P.plus x y) ↔ P.valid (P.plus y z)) := by
  have swap (x v w) : P.join x v w ↔ P.join v x w := by
    unfold join; rw [P.comm x v]; exact and_left_comm
  simp only [show ∀ x y z w, (∃ v, P.join y z v ∧ P.join x v w) ↔
      (∃ v, P.join y z v ∧ P.join v x w) from
        fun x y z w => exists_congr fun v => and_congr_right fun _ => swap x v w,
    parenthesis]
  constructor
  · intro h x y z a b c d
    simpa only [P.assoc x y z,P.comm (P.plus y z) x,a,b,c,d,true_and,eq_self] using
      h x y z (P.plus x (P.plus y z))
  · intro h x y z w
    rw [P.assoc x y z,P.comm (P.plus y z) x]
    grind


def Down := ∀ x y : P.Resource, P.valid (P.plus x y) → P.valid x

theorem partialAssoc (h : P.Down) :
    ∀ x y z w, (∃ u, P.join x y u ∧ P.join u z w) ↔
      ∃ v, P.join y z v ∧ P.join x v w := by
  apply P.partialIff.mpr
  intro x y z _ _ _ ok
  exact ⟨fun _ => h _ x (by rw [P.comm]; exact ok),
    fun _ => h _ z (by rw [P.assoc]; exact ok)⟩

def copies (x : P.Resource) : Nat → P.Resource
  | 0 => P.zero
  | n+1 => P.plus (copies x n) x

theorem sum (x : P.Resource) (m n : Nat) :
    P.copies x (m+n) = P.plus (P.copies x m) (P.copies x n) := by
  induction n with
  | zero => simp only [copies,Nat.add_zero,P.comm _ P.zero,P.unit]
  | succ n ih => rw [← Nat.add_assoc,copies,ih,copies,P.assoc]

theorem product (x : P.Resource) (m n : Nat) :
    P.copies x (m*n) = P.copies (P.copies x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih => rw [Nat.mul_succ,P.sum,ih]; rfl

/-- Safe replacement in every surrounding multiset. -/
def permits (x : P.Resource) (n : Nat) :=
  ∀ f, P.valid (P.plus x f) → P.valid (P.plus (P.copies x n) f)

theorem once (x : P.Resource) : P.permits x 1 := by
  simp [permits,copies,P.unit]

theorem drop (h : P.Down) (x : P.Resource) : P.permits x 0 := by
  intro f ok
  rw [copies,P.unit]
  exact h f x (by rw [P.comm]; exact ok)

theorem copyAll (x : P.Resource) :
    P.permits x 2 ↔ ∀ n, P.permits x (n+1) := by
  refine ⟨fun h n => ?_,fun h => h 1⟩
  induction n with
  | zero => exact P.once x
  | succ n ih =>
    intro f ok
    have twice := h f ok
    simp only [copies,P.unit,P.assoc] at twice
    rw [copies,P.assoc]
    exact ih _ twice

theorem distinguish (x y : P.Resource) :
    x = y ↔ ∀ f, P.valid (P.plus x f) ↔ P.valid (P.plus y f) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      refine ⟨fun e f => by rw [e],fun h => (P.exactObs a b).mpr fun z => h (P.obs z)⟩

theorem idempotent (h : P.Down) (x : P.Resource) :
    P.permits x 2 ↔ P.plus x x = x := by
  simp only [permits,copies,P.unit,P.distinguish (P.plus x x) x]
  constructor
  · intro k f
    exact ⟨fun e => h _ x (by rw [P.assoc] at e; rw [P.comm]; exact e),k f⟩
  · exact fun k f => (k f).mpr

end Policy




/-- Capacity is an example of a compatibility policy, not part of
the quotient construction. -/
def cap (k : Nat) : Policy Unit where
  ok x := x.length ≤ k
  perm h := by rw [h.length_eq]

def batch (k n : Nat) := (cap k).obs (List.replicate n ())

theorem capDown (k : Nat) : (cap k).Down := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ a b =>
    change (a ++ b).length ≤ k → a.length ≤ k
    rw [List.length_append]; omega

theorem amount (k m n : Nat) :
    (cap k).plus (batch k m) (batch k n) = batch k (m+n) := by
  apply ((cap k).exactObs _ _).mpr
  intro z
  simp [cap]

theorem fits (k n : Nat) : (cap k).valid (batch k n) ↔ n ≤ k := by
  change (List.replicate n ()).length ≤ k ↔ _
  rw [List.length_replicate]

theorem count (k m n : Nat) :
    (cap k).copies (batch k m) n = batch k (m*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih => rw [Policy.copies,ih,amount,Nat.mul_succ]

/-- Counts up to k are distinct. All overflow amounts form one class. -/
theorem classes (k : Nat) (x y : List Unit) :
    (cap k).obs x = (cap k).obs y ↔
    min x.length (k+1) = min y.length (k+1) := by
  rw [Policy.exactObs]
  simp only [Policy.Same,cap,List.length_append]
  constructor
  · intro h
    have u := h (List.replicate (k-x.length) ())
    have v := h (List.replicate (k-y.length) ())
    simp only [List.length_replicate] at u v
    omega
  · intro e z; omega

theorem spectrum (k m n : Nat) (ok : m ≤ k) :
    (cap k).permits (batch k m) n ↔ m*n ≤ m := by
  constructor
  · intro h
    have e := h (batch k (k-m))
    rw [count,amount,amount,fits,fits] at e
    omega
  · intro h f
    rw [count]
    induction f using Quotient.inductionOn with
    | _ z =>
      change (List.replicate m () ++ z).length ≤ k →
        (List.replicate (m*n) () ++ z).length ≤ k
      simp only [List.length_append,List.length_replicate]
      omega

theorem twoSlots :
    (cap 2).valid ((cap 2).copies (batch 2 1) 2) ∧
    ¬ (cap 2).valid ((cap 2).copies (batch 2 1) 3) ∧
    ¬ (cap 2).permits (batch 2 1) 2 := by
  rw [count,count,fits,fits,spectrum 2 1 2 (by decide)]; decide

theorem noFixedArity (k : Nat) :
    (∀ x : List Unit, x.length ≤ k → ((cap k).ok x ↔ (cap (k+1)).ok x)) ∧
    ∃ y, (cap (k+1)).ok y ∧ ¬ (cap k).ok y := by
  refine ⟨fun x h => ⟨fun _ => Nat.le.step h,fun _ => h⟩,List.replicate (k+1) (),?_⟩
  simp [cap]


/- Each operation claims one slot at its address. No owner map. -/
section Slots
variable [DecidableEq A] (k : A → Nat)

def slots : Policy A where
  ok x := ∀ i, x.count i ≤ k i
  perm h := by simp only [h.count_eq]

theorem probe (x : List A) (ok : (slots k).ok x) (i : A) (n : Nat) :
    (slots k).ok (x ++ List.replicate n i) ↔ x.count i + n ≤ k i := by
  constructor
  · intro h; simpa using h i
  · intro h j
    by_cases e : j = i
    · subst j; simpa using h
    · rw [List.count_append,show List.count j (List.replicate n i) = 0 from List.count_eq_zero.mpr (by simp [e])]
      exact ok j

/-- All per-address usage counts can be read from legal additions. -/
theorem recover (x y : List A) (hx : (slots k).ok x) (hy : (slots k).ok y) :
    (slots k).obs x = (slots k).obs y ↔ ∀ i, x.count i = y.count i := by
  rw [Policy.exactObs]
  constructor
  · intro h i
    have e (n : Nat) := (probe k x hx i n).symm.trans
      ((h (List.replicate n i)).trans (probe k y hy i n))
    have := e (k i - x.count i)
    have := e (k i - y.count i)
    have := hx i
    have := hy i
    omega
  · intro h z; simp only [slots,List.count_append,h]

def blocks (x : List A) (i : A) := ¬ (slots k).ok (x ++ [i])

theorem full (x : List A) (h : (slots k).ok x) (i : A) :
    blocks k x i ↔ x.count i = k i := by
  change ¬ (slots k).ok (x ++ List.replicate 1 i) ↔ _
  rw [probe k x h]
  have := h i
  omega

theorem exclusive (x : List A) (h : (slots (fun _ => 1)).ok x) (i : A) :
    blocks (fun _ => 1) x i ↔ i ∈ x := by
  rw [full _ x h,← List.count_pos_iff]
  have e : x.count i ≤ 1 := h i
  omega

theorem oneSide (x y : List A) (h : (slots (fun _ => 1)).ok (x ++ y))
    (i : A) (sat : blocks (fun _ => 1) (x ++ y) i) :
    (i ∈ x ∧ i ∉ y) ∨ (i ∈ y ∧ i ∉ x) := by
  have e := (full _ _ h i).mp sat
  rw [List.count_append] at e
  simp only [← List.count_pos_iff]
  omega
end Slots



namespace Limits

/-- Empty and all sizes except one are allowed. Copy succeeds for
a pair, but erasing that pair may leave a forbidden singleton. -/
def gap : Policy Unit where
  ok x := x.length ≠ 1
  perm h := by rw [h.length_eq]

theorem copyWithoutDrop :
    let x := gap.obs [(),()]
    gap.valid x ∧ gap.permits x 2 ∧ ¬ gap.permits x 0 := by
  refine ⟨by change 2 ≠ (1 : Nat); decide,?_,?_⟩
  · intro f _
    induction f using Quotient.inductionOn with
    | _ z =>
      change ([(),(),(),()] ++ z).length ≠ 1
      simp
  · intro h
    have bad := h (gap.obs [()]) (by change 3 ≠ (1 : Nat); decide)
    exact bad rfl

def exact : Policy Unit where
  ok x := x.length = 1
  perm h := by rw [h.length_eq]

theorem linear (n : Nat) :
    exact.permits (exact.obs [()]) n ↔ n = 1 := by
  have size (m : Nat) : exact.copies (exact.obs [()]) m =
      exact.obs (List.replicate m ()) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Policy.copies,ih]
      apply (exact.exactObs _ _).mpr
      intro z
      simp [exact]; omega
  constructor
  · intro h
    have e := h exact.zero rfl
    rw [size,exact.comm,exact.unit] at e
    change (List.replicate n ()).length = 1 at e
    simpa using e
  · rintro rfl; exact exact.once _

def hole : Policy Unit where
  ok x := x.length ≠ 2
  perm h := by rw [h.length_eq]

theorem broken :
    ¬ (∀ a b c w, (∃ u, hole.join a b u ∧ hole.join u c w) ↔
        ∃ v, hole.join b c v ∧ hole.join a v w) := by
  intro h
  have e := hole.partialIff.mp h (hole.obs [()]) (hole.obs [()]) (hole.obs [(),(),()])
    (by change 1 ≠ (2 : Nat); decide) (by change 1 ≠ (2 : Nat); decide)
    (by change 3 ≠ (2 : Nat); decide) (by change 5 ≠ (2 : Nat); decide)
  exact (e.mpr (by change 4 ≠ (2 : Nat); decide)) rfl

/-- The same compatible whole can grant all authority to either side.
No test on the aggregate resource recovers a designated side. -/
theorem hiddenOwner :
    ¬ ∃ localHas : (slots (fun _ : Unit => 1)).Resource → Prop,
      ∀ x y, (slots (fun _ => 1)).ok (x ++ y) →
        (localHas ((slots (fun _ => 1)).obs (x ++ y)) ↔ () ∈ x) := by
  rintro ⟨f,h⟩
  have live : (slots (fun _ => 1)).ok [()] := by intro i; cases i; decide
  have bad := (h [] [()] live).mp ((h [()] [] live).mpr (by simp))
  simp at bad

end Limits



namespace Policy
variable (P : Policy A)

/-- Deleting a single occurrence from a permissible replacement. -/
theorem fewer (h : P.Down) (x : P.Resource) (n : Nat)
    (p : P.permits x (n+1)) : P.permits x n := by
  intro f ok
  have e := p f ok
  rw [copies,P.assoc,P.comm x f,← P.assoc] at e
  exact h _ x e

/-- Under hereditary compatibility, uniform arity tests alone give
only two spectra. Finite capacities still affect standalone counts. -/
theorem dichotomy (h : P.Down) (x : P.Resource) (n : Nat) :
    P.permits x n ↔ n ≤ 1 ∨ P.plus x x = x := by
  constructor
  · intro e
    by_cases small : n ≤ 1
    · exact .inl small
    right
    apply (P.idempotent h x).mp
    have sub (m : Nat) (p : P.permits x m) (b : 2 ≤ m) : P.permits x 2 := by
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases u : m = 1
        · subst m; exact p
        exact ih (P.fewer h x m p) (by omega)
    exact sub n e (by omega)
  · intro e
    cases n with
    | zero => exact P.drop h x
    | succ n =>
      rcases e with b | i
      · have : n = 0 := by omega
        subst n; exact P.once x
      · exact (P.copyAll x).mp ((P.idempotent h x).mpr i) n

end Policy



/-- The quotient really has exactly k+2 states, including overflow. -/
theorem finite (k : Nat) :
    (∀ r : (cap k).Resource, ∃ i : Fin (k+2), r = batch k i.val) ∧
    ∀ i j : Fin (k+2), batch k i.val = batch k j.val → i = j := by
  constructor
  · intro r
    induction r using Quotient.inductionOn with
    | _ x =>
      refine ⟨⟨min x.length (k+1),by omega⟩,?_⟩
      apply (classes k x _).mpr
      rw [List.length_replicate]
      simp
  · intro i j h
    have e := (classes k _ _).mp h
    simp only [List.length_replicate] at e
    exact Fin.ext (by omega)

/-- A partial unit requires permission for the empty batch. -/
theorem partialUnit (P : Policy A) (e : P.valid P.zero) (x y : P.Resource) :
    P.join P.zero x y ↔ P.valid x ∧ x = y := by
  unfold Policy.join
  rw [P.unit]
  exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩,fun ⟨a,b⟩ => ⟨e,a,b ▸ a,b⟩⟩

theorem partialComm (P : Policy A) (x y z : P.Resource) :
    P.join x y z ↔ P.join y x z := by
  unfold Policy.join
  rw [P.comm x y]
  exact and_left_comm

end CompositionOrigin.Compatibility
