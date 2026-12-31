import research.CompositionOrigin.Sharing

/-! Spatial composition recovered from independent computations.
The input is a binary test on computations. The result describes their
footprints, not their return values. No extraction operation is used.
The final section records the separate reconstruction by residual tests. -/
namespace CompositionOrigin.Independence
open Sharing Comprehension

variable {A B S : Type} (I : A → A → Prop)

def Symmetric := ∀ a b, I a b → I b a
def Same (a b : A) := ∀ t, I a t ↔ I b t
def Separates := ∀ a b, Same I a b → a = b

/-- A candidate result conflicts with exactly the union of the conflicts
of its components. This is a substantive hypothesis on observations. -/
def Profile (a b w : A) := ∀ t, I w t ↔ I a t ∧ I b t
def Closed := ∀ a b, I a b → ∃ w, Profile I a b w
def join : Join A := fun a b w => I a b ∧ Profile I a b w

theorem existsIff :
    (∀ a b, (∃ w, join I a b w) ↔ I a b) ↔ Closed I := by
  constructor
  · intro h a b e
    obtain ⟨w,_,p⟩ := (h a b).mpr e
    exact ⟨w,p⟩
  · intro h a b
    exact ⟨fun ⟨_,e,_⟩ => e,fun e => (h a b e).imp fun _ p => ⟨e,p⟩⟩

theorem uniqueView {a b x y : A} (p : join I a b x) (q : join I a b y) :
    Same I x y := fun t => (p.2 t).trans (q.2 t).symm

theorem unique (sep : Separates I) {a b x y : A}
    (p : join I a b x) (q : join I a b y) : x = y :=
  sep x y (uniqueView I p q)

/-- With an idle computation, uniqueness for all pairs is also
necessary for the tests to separate computations. -/
theorem uniqueIff (e : A) (idle : ∀ t, I e t) :
    (∀ a b x y, join I a b x → join I a b y → x = y) ↔ Separates I := by
  constructor
  · intro h x y eq
    exact h e x x y ⟨idle _,fun t => by simp [idle]⟩
      ⟨idle _,fun t => by simp only [idle,true_and]; exact (eq t).symm⟩
  · exact fun s _ _ _ _ => unique I s

/-- Any implementation with exact domain and no new or hidden
conflicts has this graph, provided observations distinguish outputs. -/
theorem forced (sep : Separates I) (J : Join A)
    (dom : ∀ a b, (∃ w, J a b w) ↔ I a b)
    (law : ∀ a b w, J a b w → Profile I a b w) : J = join I := by
  funext a b w
  apply propext
  constructor
  · intro j; exact ⟨(dom a b).mp ⟨w,j⟩,law a b w j⟩
  · rintro ⟨i,p⟩
    obtain ⟨x,h⟩ := (dom a b).mpr i
    exact unique I sep (a := a) (b := b) (x := x) (y := w)
      ⟨i,law a b x h⟩ ⟨i,p⟩ ▸ h

theorem comm (sym : Symmetric I) (a b w : A) :
    join I a b w ↔ join I b a w := by
  have rev (x y : A) (h : join I x y w) : join I y x w :=
    ⟨sym _ _ h.1,fun t => (h.2 t).trans and_comm⟩
  exact ⟨rev a b,rev b a⟩

/-- Three independent inputs plus the profile of the whole describe
either bracketing, even without separation. -/
theorem triple (closed : Closed I) (a b c w : A) :
    (∃ x, join I a b x ∧ join I x c w) ↔
    I a b ∧ I a c ∧ I b c ∧ ∀ t, I w t ↔ (I a t ∧ I b t) ∧ I c t := by
  constructor
  · rintro ⟨x,⟨ab,p⟩,xc,q⟩
    exact ⟨ab,((p c).mp xc).1,((p c).mp xc).2,fun t => by rw [q t,p t]⟩
  · rintro ⟨ab,ac,bc,q⟩
    obtain ⟨x,p⟩ := closed a b ab
    exact ⟨x,⟨ab,p⟩,(p c).mpr ⟨ac,bc⟩,fun t => by rw [p t,q t]⟩

theorem assoc (sym : Symmetric I) (closed : Closed I) (a b c w : A) :
    (∃ x, join I a b x ∧ join I x c w) ↔ ∃ y, join I b c y ∧ join I a y w := by
  simp only [comm I sym a _ w, triple I closed]
  have ba : I b a ↔ I a b := ⟨sym _ _,sym _ _⟩
  have ca : I c a ↔ I a c := ⟨sym _ _,sym _ _⟩
  simp only [ba,ca,and_comm,and_left_comm]

theorem spatial (sym : Symmetric I) (closed : Closed I) :
    ∀ P Q T, combine (join I) (combine (join I) P Q) T =
      combine (join I) P (combine (join I) Q T) :=
  (assocIff _).mpr (assoc I sym closed)

/-- Supply missing composites by finite internally independent batches.
Only pairwise tests on atoms are used. -/
abbrev Batch := { xs : List A // xs.Pairwise I }
def cross (x y : Batch I) := ∀ a ∈ x.val, ∀ b ∈ y.val, I a b

theorem crossSym (sym : Symmetric I) : Symmetric (cross I) :=
  fun _ _ h a ha b hb => sym _ _ (h b hb a ha)

def merge (x y : Batch I) (h : cross I x y) : Batch I :=
  ⟨x.val ++ y.val,List.pairwise_append.mpr ⟨x.property,y.property,h⟩⟩

theorem mergeLaw (x y : Batch I) (h : cross I x y) :
    join (cross I) x y (merge I x y h) := by
  refine ⟨h,fun z => ?_⟩
  simp only [cross,merge,List.mem_append]
  grind

theorem completed : Closed (cross I) :=
  fun x y h => ⟨_,(mergeLaw I x y h).2⟩

theorem batchAssoc (sym : Symmetric I) (a b c w : Batch I) :
    (∃ x, join (cross I) a b x ∧ join (cross I) x c w) ↔
    ∃ y, join (cross I) b c y ∧ join (cross I) a y w :=
  assoc _ (crossSym I sym) (completed I) ..

theorem atom (x y : A) :
    cross I ⟨[x],by simp⟩ ⟨[y],by simp⟩ ↔ I x y := by simp [cross]

/-- The observational quotient needs only single-operation tests. -/
theorem batchSame (x y : Batch I) :
    Same (cross I) x y ↔ ∀ b, (∀ a ∈ x.val, I a b) ↔ ∀ a ∈ y.val, I a b := by
  constructor
  · intro h b
    simpa [cross] using h ⟨[b],by simp⟩
  · intro h z
    exact ⟨fun p a ha b hb => (h b).mp (fun c hc => p c hc b hb) a ha,
      fun p a ha b hb => (h b).mpr (fun c hc => p c hc b hb) a ha⟩

namespace Paint

/-- Two commands on a footprint, one for each paint colour. The
observations are equality of final stores in opposite execution orders. -/
abbrev Mask (X : Type) := X → Bool
def paint (a : Mask A) (v : Bool) (s : Mask A) : Mask A :=
  fun i => if a i then v else s i

def apart (a b : Mask A) := ∀ u v s,
  paint a u (paint b v s) = paint b v (paint a u s)

theorem disjoint (a b : Mask A) :
    apart a b ↔ ∀ i, a i = false ∨ b i = false := by
  constructor
  · intro h i
    have e := congrFun (h true false a) i
    cases ha : a i <;> cases hb : b i <;> simp_all [paint]
  · intro h u v s
    funext i
    rcases h i with e | e <;> simp [paint,e]

def probe [DecidableEq A] (i : A) : Mask A := fun j => decide (j = i)

theorem test [DecidableEq A] (a : Mask A) (i : A) :
    apart a (probe i) ↔ a i = false := by
  rw [disjoint]
  constructor
  · intro h; simpa [probe] using h i
  · intro h j
    by_cases e : j = i
    · exact .inl (e.symm ▸ h)
    · exact .inr (by simp [probe,e])

theorem separated [DecidableEq A] : Separates (@apart A) := by
  intro a b h
  funext i
  have eq := h (probe i)
  rw [test,test] at eq
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem unionLaw (a b : Mask A) : Profile apart a b (fun i => a i || b i) := by
  intro t
  simp only [disjoint,Bool.or_eq_false_iff]
  grind

theorem closed : Closed (@apart A) :=
  fun a b _ => ⟨_,unionLaw a b⟩

/-- Recovered, without a primitive operation on masks. -/
theorem recovered [DecidableEq A] (a b w : Mask A) :
    join apart a b w ↔ (∀ i, a i = false ∨ b i = false) ∧
      w = fun i => a i || b i := by
  constructor
  · intro h
    exact ⟨(disjoint ..).mp h.1,unique _ separated h ⟨h.1,unionLaw a b⟩⟩
  · rintro ⟨h,rfl⟩
    exact ⟨(disjoint ..).mpr h,unionLaw a b⟩

theorem symmetric : Symmetric (@apart A) :=
  fun _ _ h u v s => (h v u s).symm

theorem associative (a b c w : Mask A) :
    (∃ x, join apart a b x ∧ join apart x c w) ↔
    ∃ y, join apart b c y ∧ join apart a y w :=
  assoc _ symmetric closed ..

end Paint

namespace Limits

theorem missing : Symmetric (@Ne Bool) ∧ Separates (@Ne Bool) ∧ ¬ Closed (@Ne Bool) := by
  refine ⟨fun _ _ h => Ne.symm h,?_,?_⟩
  · intro x y h
    apply Classical.byContradiction
    intro e
    exact ((h y).mp e) rfl
  · intro h
    obtain ⟨w,p⟩ := h true false (by decide)
    cases w <;> first | simpa using p true | simpa using p false

/-- Even two commutative cancellative positive monoids on the same
states can have identical compatibility and different results. -/
def swap : Nat → Nat
  | 2 => 3
  | 3 => 2
  | n => n

theorem invol (n : Nat) : swap (swap n) = n := by
  match n with
  | 0 | 1 | 2 | 3 | _+4 => rfl

def law (f : Nat → Nat → Nat) :=
  (∀ a, f 0 a = a) ∧ (∀ a b, f a b = f b a) ∧
  (∀ a b c, f (f a b) c = f a (f b c)) ∧
  (∀ a b c, f a b = f a c → b = c) ∧
  (∀ a b, f a b = 0 → a = 0 ∧ b = 0) ∧
  (∀ a b, ∃ w, join (fun _ _ => True) a b w ∧ f a b = w)

theorem conjugate (s : Nat → Nat) (z : s 0 = 0) (inv : ∀ n, s (s n) = n) :
    law (fun a b => s (s a + s b)) := by
  have inj {a b} (h : s a = s b) : a = b := by simpa only [inv] using congrArg s h
  refine ⟨by simp [z,inv],fun a b => congrArg s (Nat.add_comm (s a) (s b)),
    by simp [inv,Nat.add_assoc],fun _ _ _ e => inj (Nat.add_left_cancel (inj e)),?_,
    fun _ _ => ⟨_,⟨trivial,fun _ => by simp⟩,rfl⟩⟩
  intro a b e
  have h := inj (e.trans z.symm)
  exact ⟨inj (by omega),inj (by omega)⟩

theorem ambiguity :
    law Nat.add ∧ law (fun a b => swap (swap a + swap b)) ∧
    1 + 1 ≠ swap (swap 1 + swap 1) :=
  ⟨conjugate id rfl (fun _ => rfl),conjugate swap rfl invol,by decide⟩

/-- Commutation of two deterministic computations does not make
composition restricted to commuting pairs associative. -/
def serial : Join (Bool → Bool) :=
  fun f g h => f ∘ g = g ∘ f ∧ h = f ∘ g

theorem cancellation :
    (∃ x, serial Bool.not Bool.not x ∧ serial x (fun _ => false) (fun _ => false)) ∧
    ¬ ∃ y, serial Bool.not (fun _ => false) y ∧ serial Bool.not y (fun _ => false) := by
  refine ⟨⟨_,⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
  rintro ⟨_,⟨h,_⟩,_⟩
  exact Bool.noConfusion (congrFun h true)

/-- Pairwise feasibility alone misses a three-way capacity constraint. -/
theorem capacity : (∀ a b : Fin 2, a.val + b.val ≤ 2) ∧
    ¬ (1 + 1 + 1 ≤ (2 : Nat)) := ⟨by intros; omega,by decide⟩

end Limits

namespace Residual

/-- Independent comparison baseline. These tests require an extraction
operation, unlike the footprint construction above. -/
def probes (read : B → S → Prop) (cut : S → S → S → Prop) (a w : S) (i : B) :=
  ∃ b, cut a w b ∧ read i b

theorem residualTest (read : B → S → Prop) :
    (∀ x y, (∀ i, read i x ↔ read i y) → x = y) ↔
    ∀ cut : S → S → S → Prop, (∀ a w x y, cut a w x → cut a w y → x = y) →
      ∀ a b w, cut a w b ↔ (∃ r, cut a w r) ∧ ∀ i, (probes read cut a w i ↔ read i b) := by
  constructor
  · intro sep cut det a b w
    constructor
    · intro h
      exact ⟨⟨b,h⟩,fun i => ⟨fun ⟨r,k,e⟩ => det a w r b k h ▸ e,fun e => ⟨b,h,e⟩⟩⟩
    · rintro ⟨⟨r,k⟩,h⟩
      have e : r = b := sep r b fun i => ⟨fun p => (h i).mp ⟨r,k,p⟩,fun p => by
        obtain ⟨s,l,q⟩ := (h i).mpr p
        exact det a w s r l k ▸ q⟩
      exact e ▸ k
  · intro allCuts x y eq
    exact ((allCuts (fun _ _ r => r = x) (by grind) x y x).mpr
      ⟨⟨x,rfl⟩,fun i => by simpa [probes] using eq i⟩).symm

end Residual

/-- Realised independence observations. The representation stores no
chosen list, so order and redundant representatives are unobservable. -/
def tests (x : Batch I) (t : Batch I) := cross I x t
abbrev Foot := { p : Batch I → Prop // ∃ x, tests I x = p }
def observe (x : Batch I) : Foot I := ⟨tests I x,x,rfl⟩

theorem onto (p : Foot I) : ∃ x, observe I x = p := by
  obtain ⟨x,e⟩ := p.property
  exact ⟨x,Subtype.ext e⟩

def free (p q : Foot I) := ∃ y, observe I y = q ∧ p.val y

theorem reflect (sym : Symmetric I) (x y : Batch I) :
    free I (observe I x) (observe I y) ↔ cross I x y := by
  constructor
  · rintro ⟨z,e,k⟩
    have eq : tests I z = tests I y := congrArg Subtype.val e
    exact crossSym I sym _ _ ((congrFun eq x).mp (crossSym I sym _ _ k))
  · intro h; exact ⟨y,rfl,h⟩

theorem freeSym (sym : Symmetric I) : Symmetric (free I) := by
  intro p q h
  obtain ⟨x,rfl⟩ := onto I p
  obtain ⟨y,rfl⟩ := onto I q
  exact (reflect I sym ..).mpr (crossSym I sym _ _ ((reflect I sym ..).mp h))

theorem freeSep (sym : Symmetric I) : Separates (free I) := by
  intro p q h
  obtain ⟨x,rfl⟩ := onto I p
  obtain ⟨y,rfl⟩ := onto I q
  apply Subtype.ext
  funext z
  exact propext ((reflect I sym x z).symm.trans
    ((h (observe I z)).trans (reflect I sym y z)))

theorem freeClosed (sym : Symmetric I) : Closed (free I) := by
  intro p q h
  obtain ⟨x,rfl⟩ := onto I p
  obtain ⟨y,rfl⟩ := onto I q
  have e := (reflect I sym x y).mp h
  refine ⟨observe I (merge I x y e),?_⟩
  intro t
  obtain ⟨z,rfl⟩ := onto I t
  simp only [reflect I sym]
  exact (mergeLaw I x y e).2 z

theorem reconstruction (sym : Symmetric I) :
    (∀ p q, free I p q ↔ ∃ r, join (free I) p q r ∧
      ∀ s, join (free I) p q s → s = r) ∧
    (∀ a b c w, (∃ x, join (free I) a b x ∧ join (free I) x c w) ↔
      ∃ y, join (free I) b c y ∧ join (free I) a y w) := by
  refine ⟨fun p q => ?_,assoc _ (freeSym I sym) (freeClosed I sym)⟩
  constructor
  · intro h
    obtain ⟨r,j⟩ := ((existsIff _).mpr (freeClosed I sym) p q).mpr h
    exact ⟨r,j,fun _ k => unique _ (freeSep I sym) k j⟩
  · rintro ⟨_,j,_⟩; exact j.1

def empty : Foot I := observe I ⟨[],by simp⟩

theorem unit (sym : Symmetric I) (p q : Foot I) :
    join (free I) (empty I) p q ↔ q = p := by
  have idle (r : Foot I) : free I (empty I) r := by
    obtain ⟨x,rfl⟩ := onto I r
    exact (reflect I sym _ x).mpr (by simp [cross])
  have j : join (free I) (empty I) p p :=
    ⟨idle p,fun t => by simp [idle]⟩
  exact ⟨fun k => unique _ (freeSep I sym) k j,fun e => e.symm ▸ j⟩

end CompositionOrigin.Independence
