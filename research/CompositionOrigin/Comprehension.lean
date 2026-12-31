import research.CompositionOrigin.Telescope

/-! Context extension in Type. Only the observations are specified.
No kernel typing, substitution or weakening theorem is imported. -/
namespace CompositionOrigin.Comprehension

variable {G D E C B : Type} {A : G → Type}

/-- Every old environment and term over it have a unique pairing. -/
def Represents (p : C → G) (v : ∀ c, A (p c)) :=
  ∀ (D : Type) (s : D → G) (t : ∀ d, A (s d)),
    ∃ f : D → C, (∀ d, p (f d) = s d ∧ HEq (v (f d)) (t d)) ∧
      ∀ g : D → C, (∀ d, p (g d) = s d ∧ HEq (v (g d)) (t d)) → g = f

def view (p : C → G) (v : ∀ c, A (p c)) (c : C) : Sigma A := ⟨p c,v c⟩

def Invertible (f : C → B) :=
  ∃ k : B → C, (∀ b, f (k b) = b) ∧ ∀ c, k (f c) = c

/-- One generic pair suffices. Its inverse is obtained constructively
by instantiating the universal property at the dependent sum. -/
theorem representation (p : C → G) (v : ∀ c, A (p c)) :
    Represents p v ↔ Invertible (view p v) := by
  constructor
  · intro h
    obtain ⟨k,hk,_⟩ := h (Sigma A) Sigma.fst Sigma.snd
    obtain ⟨_,_,u⟩ := h C p v
    exact ⟨k,fun b => Sigma.ext (hk b).1 (hk b).2,
      congrFun ((u (k ∘ view p v) (fun c => hk (view p v c))).trans
        (u id (fun _ => ⟨rfl,HEq.rfl⟩)).symm)⟩
  · rintro ⟨k,r,l⟩ D s t
    refine ⟨fun d => k ⟨s d,t d⟩,fun d => Sigma.mk.inj (r ⟨s d,t d⟩),?_⟩
    intro g h
    funext d
    exact (l (g d)).symm.trans (congrArg k (Sigma.ext (h d).1 (h d).2))

theorem canonical (A : G → Type) :
    Represents (A := A) Sigma.fst Sigma.snd :=
  (representation ..).mpr ⟨id,fun _ => rfl,fun _ => rfl⟩

/-- Weakening a dependent term is precomposition with the old projection. -/
def weak (p : C → G) (t : ∀ g, A g) : ∀ c, A (p c) := fun c => t (p c)

def lift (A : G → Type) (s : D → G) (z : Sigma (A ∘ s)) : Sigma A :=
  ⟨s z.1,z.2⟩

theorem natural (s : D → G) (t : ∀ g, A g) :
    (fun z => weak (A := A) Sigma.fst t (lift A s z)) =
      weak (A := A ∘ s) Sigma.fst (fun d => t (s d)) := rfl

/-- The entire square is a pullback, including non-injective base maps. -/
theorem pullback (A : G → Type) (s : D → G) (r : E → D) (q : E → Sigma A)
    (h : ∀ e, s (r e) = (q e).1) :
    ∃ f : E → Sigma (A ∘ s), (∀ e, (f e).1 = r e ∧ lift A s (f e) = q e) ∧
      ∀ g : E → Sigma (A ∘ s), (∀ e, (g e).1 = r e ∧ lift A s (g e) = q e) → g = f := by
  let x (e : E) : A (s (r e)) := cast (congrArg A (h e).symm) (q e).2
  refine ⟨fun e => ⟨r e,x e⟩,fun e => ⟨rfl,Sigma.ext (h e) (cast_heq ..)⟩,?_⟩
  intro g u
  funext e
  exact Sigma.ext (u e).1 ((Sigma.mk.inj (u e).2).2.trans (cast_heq ..).symm)

open Telescope in
theorem telescopeLift (t : Tel G) (p : Col D t) (A : G → Type) :
    read (t.snoc A) (extend t p A) = lift A (read t p) := readExtend ..

/-- A resource allocation may depend on both the old context and the term. -/
abbrev Decorated (A : G → Type) (R : ∀ g, A g → Type) (g : G) :=
  Sigma (R g)

variable (R : ∀ g, A g → Type)

def base (z : Sigma (Decorated A R)) := z.1
def value (z : Sigma (Decorated A R)) : A (base R z) := z.2.1

/-- Forgetting allocation preserves the original universal property
exactly when each underlying pair admits one and only one allocation. -/
theorem forgetIff :
    Represents (A := A) (base R) (value R) ↔
      ∀ g x, ∃ a : R g x, ∀ b : R g x, b = a := by
  rw [representation]
  constructor
  · rintro ⟨k,r,l⟩ g x
    let fibre (z : Sigma A) := R z.1 z.2
    let pick (z : Sigma A) : fibre z :=
      cast (congrArg fibre (r z)) (k z).2.2
    refine ⟨pick ⟨g,x⟩,fun b => ?_⟩
    let c : Sigma (Decorated A R) := ⟨g,x,b⟩
    have he : HEq (k ⟨g,x⟩).2.2 b :=
      (show HEq (k (view (base R) (value R) c)).2.2 c.2.2 from
        by rw [l c])
    exact eq_of_heq (he.symm.trans (cast_heq (congrArg fibre (r ⟨g,x⟩)) (k ⟨g,x⟩).2.2).symm)
  · intro h
    classical
    let a g x := Classical.choose (h g x)
    refine ⟨fun z => ⟨z.1,z.2,a z.1 z.2⟩,fun _ => rfl,?_⟩
    rintro ⟨g,x,b⟩
    exact congrArg (fun y => (⟨g,x,y⟩ : Sigma (Decorated A R)))
      (Classical.choose_spec (h g x) b).symm

/-- Exactly the extra condition needed to lift a substitution that
already acts on the underlying dependent pair. -/
theorem liftIff (s : D → G) (q : ∀ d, A (s d)) :
    (∃ f : D → Sigma (Decorated A R), ∀ d,
      view (base R) (value R) (f d) = ⟨s d,q d⟩) ↔
    ∀ d, Nonempty (R (s d) (q d)) := by
  constructor
  · rintro ⟨f,h⟩ d
    exact ⟨cast (congrArg (fun z : Sigma A => R z.1 z.2) (h d)) (f d).2.2⟩
  · intro h
    exact ⟨fun d => ⟨s d,q d,Classical.choice (h d)⟩,fun _ => rfl⟩

/-- Arbitrary spatial composition, with tests on each share. -/
abbrev Split {S : Type} (join : S → S → S → Prop) (total : S)
    (P Q : S → Prop) :=
  { p : S × S // join p.1 p.2 total ∧ P p.1 ∧ Q p.2 }

abbrev Coins (n a b : Nat) :=
  Split (fun i j k : Nat => i + j = k) n (a ≤ ·) (b ≤ ·)

theorem feasible (n a b : Nat) : Nonempty (Coins n a b) ↔ a + b ≤ n := by
  constructor
  · rintro ⟨⟨⟨i,j⟩,h,p,q⟩⟩
    exact h ▸ Nat.add_le_add p q
  · intro h
    exact ⟨⟨(a,n-a), by simp; omega⟩⟩

theorem tight (n a b : Nat) :
    (∃ x : Coins n a b, ∀ y : Coins n a b, y = x) ↔ a + b = n := by
  constructor
  · rintro ⟨x,h⟩
    have e := (feasible n a b).mp ⟨x⟩
    let u : Coins n a b := ⟨(a,n-a),by simp; omega⟩
    let v : Coins n a b := ⟨(n-b,b),by simp; omega⟩
    have t : a = n-b := congrArg (fun z : Coins n a b => z.val.1) ((h u).trans (h v).symm)
    omega
  · rintro rfl
    refine ⟨⟨(a,b),rfl,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    rintro ⟨⟨i,j⟩,e,p,q⟩
    apply Subtype.ext
    change i + j = a + b at e
    change a ≤ i at p
    change b ≤ j at q
    exact Prod.ext (show i = a by omega) (show j = b by omega)

abbrev funding (A : G → Type) (n a : G → Nat) (b : ∀ g, A g → Nat)
    (g : G) (x : A g) := Coins (n g) (a g) (b g x)

theorem fundingIff (n a : G → Nat) (b : ∀ g, A g → Nat) :
    Represents (A := A) (base (funding A n a b)) (value (funding A n a b)) ↔
      ∀ g x, a g + b g x = n g := by
  rw [forgetIff]
  simp only [funding,tight]

/-- Keeping only admissibility identifies all allocations over a pair. -/
abbrev admitted (g : G) (x : A g) := { _u : Unit // Nonempty (R g x) }

theorem admittedIff :
    Represents (A := A) (base (admitted R)) (value (admitted R)) ↔
      ∀ g x, Nonempty (R g x) := by
  rw [forgetIff]
  exact ⟨fun h g x => (h g x).choose.property,
    fun h g x => ⟨⟨(),h g x⟩,fun _ => Subtype.ext (Subsingleton.elim ..)⟩⟩

theorem doubleSpend : Nonempty (Coins 1 1 0) ∧ Nonempty (Coins 1 0 1) ∧
    ¬ Nonempty (Coins 1 1 1) := by simp [feasible]

theorem slack : Nonempty (Coins 3 1 1) ∧
    ¬ ∃ x : Coins 3 1 1, ∀ y : Coins 3 1 1, y = x := by rw [feasible,tight]; decide

/-- A residual account gives a canonical third component. -/
theorem residual (n a b : Nat) :
    Nonempty (Coins n a b) ↔ ∃ r, a + b + r = n ∧ ∀ s, a + b + s = n → s = r := by
  rw [feasible]
  constructor
  · intro h
    exact ⟨n-(a+b),by omega,by intros; omega⟩
  · rintro ⟨_,h,_⟩
    omega

/-- Nested pairing has the same feasibility in either order precisely
when the underlying split relation reassociates. -/
def combine {S : Type} (J : S → S → S → Prop) (P Q : S → Prop) (n : S) :=
  Nonempty (Split J n P Q)

theorem assocIff {S : Type} (J : S → S → S → Prop) :
    (∀ P Q T, combine J (combine J P Q) T = combine J P (combine J Q T)) ↔
    ∀ a b c n, (∃ i, J a b i ∧ J i c n) ↔ ∃ j, J b c j ∧ J a j n := by
  have eq (P Q : S → Prop) (n : S) :
      combine J P Q n ↔ ∃ a b, J a b n ∧ P a ∧ Q b := by
    constructor
    · rintro ⟨⟨⟨a,b⟩,h⟩⟩; exact ⟨a,b,h⟩
    · rintro ⟨a,b,h⟩; exact ⟨⟨(a,b),h⟩⟩
  constructor
  · intro h a b c n
    have e := congrFun (h (· = a) (· = b) (· = c)) n
    simp [eq] at e
    constructor
    · rintro ⟨i,v,u⟩
      obtain ⟨_,j,z,rfl,w⟩ := e.mp ⟨i,u,v⟩
      exact ⟨j,w,z⟩
    · rintro ⟨j,w,z⟩
      obtain ⟨i,u,v⟩ := e.mpr ⟨a,j,z,rfl,w⟩
      exact ⟨i,v,u⟩
  · intro h P Q T
    funext n
    apply propext
    simp only [eq]
    constructor
    · rintro ⟨i,c,u,⟨a,b,v,p,q⟩,t⟩
      obtain ⟨j,w,z⟩ := (h a b c n).mp ⟨i,v,u⟩
      exact ⟨a,j,z,p,b,c,w,q,t⟩
    · rintro ⟨a,j,z,p,b,c,w,q,t⟩
      obtain ⟨i,v,u⟩ := (h a b c n).mpr ⟨j,w,z⟩
      exact ⟨i,c,u,⟨a,b,v,p,q⟩,t⟩

/-- Weakening exists even over empty fibres. Reflection of equality
for all predicates, in contrast, needs every old state to extend. -/
theorem faithful (p : C → G) :
    (∀ f g : G → Prop, f ∘ p = g ∘ p → f = g) ↔ ∀ y, ∃ c, p c = y := by
  constructor
  · intro h y
    have e := h (fun z => ∃ c, p c = z) (fun _ => True)
      (funext fun c => propext ⟨fun _ => trivial,fun _ => ⟨c,rfl⟩⟩)
    exact (congrFun e y).mpr trivial
  · intro h f g e
    funext y
    obtain ⟨c,rfl⟩ := h y
    exact congrFun e c

theorem emptyFibre :
    Represents (A := fun _ : Bool => Empty) (@Sigma.fst Bool (fun _ => Empty)) Sigma.snd ∧
    ¬ (∀ f g : Bool → Prop, f ∘ (@Sigma.fst Bool (fun _ => Empty)) =
      g ∘ Sigma.fst → f = g) := by
  refine ⟨canonical _,?_⟩
  rw [faithful]
  intro h
  obtain ⟨c,_⟩ := h true
  exact c.2.elim

/-- The same pullback transports the term and its allocation together.
Reindexing carries the resource test along the base map. -/
theorem fundedSquare (s : D → G) (r : E → D) (q : E → Sigma (Decorated A R))
    (h : ∀ e, s (r e) = (q e).1) :
    ∃ f : E → Sigma (Decorated (A ∘ s) (fun d => R (s d))),
      (∀ e, (f e).1 = r e ∧ lift (Decorated A R) s (f e) = q e) ∧
      ∀ g : E → Sigma (Decorated (A ∘ s) (fun d => R (s d))),
        (∀ e, (g e).1 = r e ∧ lift (Decorated A R) s (g e) = q e) → g = f :=
  pullback (Decorated A R) s r q h

open Telescope in
theorem tabulatedWeak (t : Tel G) (p : Col D t)
    (x : ∀ g, A g) (z : Sigma (A ∘ read t p)) :
    HEq (weak (A := A) Sigma.fst x (read (t.snoc A) (extend t p A) z))
      (x (read t p z.1)) := by
  -- Dependent codomains require transport across the read equation.
  rw [readExtend]
  rfl

end CompositionOrigin.Comprehension
