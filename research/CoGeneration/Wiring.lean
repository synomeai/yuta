import research.CoGeneration.Observation

/-! Occurrences are input ports. Each has a producer and a consumer.
Parallel edges are distinct. There is no built-in resource or clock. -/
namespace CoGeneration.Wiring
open CompositionOrigin.Incidence
variable {P V W : Type}

structure Net (P V : Type) where
  src : P → V
  dst : P → V

variable (G : Net P V)

def edge (a b : V) := ∃ p, G.src p = a ∧ G.dst p = b
def share (p q : P) := G.src p = G.src q

/-- Reconstruct sharing by success at a single producer. -/
def sees (p : P) (v : V) := G.src p = v

theorem shared (p q : P) :
    share G p q ↔ le (sees G) p q :=
  ⟨fun h _ k => Eq.trans (Eq.symm h) k,fun h => (h _ rfl).symm⟩

/-- Aliasing a producer can merge but cannot split sharing classes. -/
theorem alias (f : V → W) :
    (∀ p q, f (G.src p) = f (G.src q) → share G p q) ↔
    ∀ a b, (∃ p, G.src p = a) → (∃ q, G.src q = b) → f a = f b → a = b := by
  constructor
  · rintro h _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact h p q
  · exact fun h p q => h _ _ ⟨p,rfl⟩ ⟨q,rfl⟩

/-- Up to unused names, sharing alone gives a universal set of producers. -/
def rel : Setoid P where
  r := share G
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

theorem factor (f : P → W) :
    (∀ p q, share G p q → f p = f q) ↔
    ∃ g : Quotient (rel G) → W, (∀ p, g (Quotient.mk _ p) = f p) ∧
      ∀ h : Quotient (rel G) → W, (∀ p, h (Quotient.mk _ p) = f p) → h = g := by
  constructor
  · intro k
    refine ⟨Quotient.lift f k,fun _ => rfl,fun h e => ?_⟩
    funext x
    exact Quotient.inductionOn x e
  · rintro ⟨g,h,_⟩ p q k
    exact (h p).symm.trans ((congrArg g (Quotient.sound k)).trans (h q))

inductive Reach : V → V → Prop where
  | refl (x) : Reach x x
  | more {x y z} : Reach x y → edge G y z → Reach x z

theorem trans {x y z} (h : Reach G x y) (k : Reach G y z) : Reach G x z := by
  induction k with
  | refl => exact h
  | more _ a ih => exact .more ih a

def cut (D : V → Prop) := ∀ p, D (G.dst p) → D (G.src p)
def doneAt (v : V) (c : {D // cut G D}) := c.val v

/-- All dependency-closed cuts recover exactly causal reachability. -/
theorem causal (x y : V) :
    Reach G x y ↔ le (doneAt G) y x := by
  constructor
  · intro e c
    induction e with
    | refl => exact id
    | more _ a ih =>
      obtain ⟨p,rfl,rfl⟩ := a
      exact fun k => ih (c.property p k)
  · intro h
    exact h ⟨fun v => Reach G v y,fun p e =>
      trans G (.more (.refl _) ⟨p,rfl,rfl⟩) e⟩ (.refl _)

def clock (t : V → Nat) := ∀ p, t (G.src p) < t (G.dst p)

/-- A single feasible clock suffices. Delay the complement of a cut to
separate any pair not forced into order. No finiteness assumption. -/
theorem clocks (t : V → Nat) (ht : clock G t) (x y : V) :
    Reach G x y ↔ ∀ s, clock G s → s x ≤ s y := by
  classical
  constructor
  · intro e s k
    induction e with
    | refl => exact Nat.le_refl _
    | more _ a ih =>
      obtain ⟨p,rfl,rfl⟩ := a
      exact Nat.le_trans ih (Nat.le_of_lt (k p))
  · intro h
    apply (causal G x y).mpr
    intro c cy
    let s := fun v => if c.val v then t v else t v + t y + 1
    have k : clock G s := by
      intro p
      have a := ht p
      have b := c.property p
      unfold s
      split <;> split <;> first | omega | exact (absurd (b (by assumption)) (by assumption))
    have e := h s k
    change c.val y at cy
    change c.val x
    apply Classical.byContradiction
    intro n
    simp only [s,ite_eq_right n,ite_eq_left cy] at e
    omega

theorem noCycle (t : V → Nat) (ht : clock G t) (p : P) :
    ¬ Reach G (G.dst p) (G.src p) :=
  fun h => Nat.not_le_of_gt (ht p) ((clocks G t ht ..).mp h t ht)

/-- Bind one new name, leaving old sources explicit. -/
def extend (f : V → W) : Option V → Option W
  | none => none
  | some a => some (f a)

theorem unique (f : V → W) (g : Option V → Option W) :
    g = extend f ↔ g none = none ∧ ∀ x, g (some x) = some (f x) := by
  constructor
  · rintro rfl; exact ⟨rfl,fun _ => rfl⟩
  · exact fun h => funext fun | none => h.1 | some x => h.2 x

theorem forced (f : V → W) (g : Option V → Option W)
    (old : ∀ x, g (some x) = some (f x)) (onto : ∀ w, ∃ v, f v = w) :
    g = extend f ↔ ∀ x, g none ≠ g (some x) := by
  constructor
  · rintro rfl x; simp [extend]
  · intro h
    refine (unique f g).mpr ⟨?_,old⟩
    cases e : g none with
    | none => rfl
    | some w =>
      obtain ⟨x,rfl⟩ := onto w
      exact (h x (e.trans (old x).symm)).elim

/-- The freshness argument forces the new slot for *all* extensions
exactly when there is no unused old target to impersonate it. -/
theorem freshIff (f : V → W) :
    (∀ g : Option V → Option W, (∀ x, g (some x) = some (f x)) →
      (∀ x, g none ≠ g (some x)) → g = extend f) ↔ ∀ w, ∃ v, f v = w := by
  constructor
  · intro h w
    apply Classical.byContradiction
    intro n
    let g : Option V → Option W := fun | none => some w | some x => some (f x)
    have e := h g (fun _ => rfl) (fun x a => n ⟨x,(Option.some.inj a).symm⟩)
    have bad : some w = none := congrFun e none
    contradiction
  · exact fun h g a => (forced f g a h).mpr

namespace Limits
-- Identical direct relation and hence identical cuts, but a different
-- number of ports even at the very same consumer.
def parallel (A : Type) : Net A Bool := ⟨fun _ => false,fun _ => true⟩

theorem lostPorts :
    edge (parallel Unit) = edge (parallel Bool) ∧
    clock (parallel Unit) = clock (parallel Bool) ∧
    Observation.Limits.demands Unit 1 ∧ ¬ Observation.Limits.demands Bool 1 := by
  refine ⟨?_,?_,Observation.Limits.multiplicity.2.1,Observation.Limits.multiplicity.2.2.1⟩
  · funext x y
    exact propext ⟨fun ⟨_,h⟩ => ⟨false,h⟩,fun ⟨_,h⟩ => ⟨(),h⟩⟩
  · funext t
    exact propext ⟨fun h _ => h (),fun h _ => h false⟩

-- Swapping the two inputs of one consumer leaves the same incidence
-- relation. Their labels still matter for an ordered observation.
def pair (f : Bool → Bool) : Net Bool (Option Bool) :=
  ⟨fun p => some (f p),fun _ => none⟩
theorem orderedInputs :
    edge (pair id) = edge (pair Bool.not) ∧
    share (pair id) = share (pair Bool.not) ∧
    (pair id).src false ≠ (pair Bool.not).src false := by
  refine ⟨?_,?_,by decide⟩
  · funext x y
    apply propext
    constructor <;> rintro ⟨p,h⟩ <;> exact ⟨!p,by simpa [pair] using h⟩
  · funext x y
    simp [share,pair]

-- Identical clocks, different direct edges: add a shortcut to the chain.
def chain (shortcut : Bool) : Net (Fin 3) Nat where
  src p := if p = 1 then 1 else 0
  dst p := if p = 1 ∨ (p = 2 ∧ shortcut) then 2 else 1

theorem shortcut :
    clock (chain false) = clock (chain true) ∧
    ¬ edge (chain false) 0 2 ∧ edge (chain true) 0 2 := by
  refine ⟨?_,?_,⟨2,rfl,rfl⟩⟩
  · funext t
    apply propext
    constructor
    · intro h p
      have a : t 0 < t 1 := h 0
      have b : t 1 < t 2 := h 1
      simp [chain]
      split <;> split <;> simp_all <;> omega
    · intro h p
      have a : t 0 < t 1 := h 0
      have b : t 1 < t 2 := h 1
      simp [chain]
      split <;> assumption
  · rintro ⟨p,h,k⟩
    simp [chain] at h k
    grind

end Limits

/-- Original one-step counterexample, with the obstruction to a
surjection explicit. Unit and Bool have the same logical behaviour. -/
theorem positionGap :
    (∀ P i, Observation.step (Observation.Limits.need Unit) P i ↔
      Observation.step (Observation.Limits.need Bool) P i) ∧
    ¬ ∃ f : Unit → Bool, ∀ b, ∃ a, f a = b := by
  refine ⟨Observation.Limits.multiplicity.1,?_⟩
  rintro ⟨f,h⟩
  obtain ⟨⟨⟩,a⟩ := h false
  obtain ⟨⟨⟩,b⟩ := h true
  exact Bool.false_ne_true (a.symm.trans b)

/-- One constructor with explicit occurrences. next labels the source
by its judgment. Equality of judgments need not identify occurrences. -/
def star {I : Type} (S : Sig I) (i : I) (a : S.Rule i) :
    Net (S.Pos i a) (Option (S.Pos i a)) := ⟨some,fun _ => none⟩

theorem distinct {I : Type} (S : Sig I) (i : I) (a : S.Rule i) (p q : S.Pos i a) :
    share (star S i a) p q ↔ p = q := Option.some.injEq .. |>.to_iff

theorem sameJudgment :
    let S := Observation.Limits.need Bool
    S.next () () true = S.next () () false ∧
    ¬ share (star S () ()) true false := by
  exact ⟨rfl,fun h => Bool.false_ne_true (Option.some.inj h).symm⟩

/-- A request crosses a cut when the producer has finished but the
consumer has not. This is per-port liveness, not a retention policy. -/
def live (p : P) (c : {D // cut G D}) :=
  c.val (G.src p) ∧ ¬ c.val (G.dst p)

theorem liveIff (p : P) :
    (∃ c, live G p c) ↔ ¬ Reach G (G.dst p) (G.src p) := by
  constructor
  · exact fun ⟨c,a,b⟩ h => b ((causal G ..).mp h c a)
  · intro h
    exact ⟨⟨fun v => Reach G v (G.src p),fun q e =>
      trans G (.more (.refl _) ⟨q,rfl,rfl⟩) e⟩,.refl _,h⟩

/-- Exact overlap criterion. No ordering of the two producers is assumed. -/
theorem overlap (p q : P) :
    (∃ c, live G p c ∧ live G q c) ↔
    ∀ u v, (u = p ∨ u = q) → (v = p ∨ v = q) → ¬ Reach G (G.dst u) (G.src v) := by
  constructor
  · rintro ⟨c,a,b⟩ u v l r e
    have k : live G u c := by rcases l with rfl|rfl <;> assumption
    have j : live G v c := by rcases r with rfl|rfl <;> assumption
    exact k.2 ((causal G ..).mp e c j.1)
  · intro h
    let D := fun x => ∃ v, (v = p ∨ v = q) ∧ Reach G x (G.src v)
    have k : cut G D := by
      rintro r ⟨v,a,e⟩
      exact ⟨v,a,trans G (.more (.refl _) ⟨r,rfl,rfl⟩) e⟩
    have l (u : P) (a : u = p ∨ u = q) : live G u ⟨D,k⟩ :=
      ⟨⟨u,a,.refl _⟩,fun ⟨v,b,e⟩ => h u v a b e⟩
    exact ⟨⟨D,k⟩,l p (.inl rfl),l q (.inr rfl)⟩


theorem unordered (t : V → Nat) (ht : clock G t) (x y : V) :
    (¬ Reach G x y ∧ ¬ Reach G y x) ↔
    (∃ s, clock G s ∧ s y < s x) ∧ (∃ s, clock G s ∧ s x < s y) := by
  have k (a b : V) : ¬ Reach G a b ↔ ∃ s, clock G s ∧ s b < s a := by
    rw [clocks G t ht]
    constructor
    · intro n
      apply Classical.byContradiction
      exact fun h => n fun s u => Nat.le_of_not_gt (fun e => h ⟨s,u,e⟩)
    · exact fun ⟨s,u,e⟩ n => Nat.not_le_of_gt e (n s u)
  rw [k,k]
end CoGeneration.Wiring
