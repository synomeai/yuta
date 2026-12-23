import YutaLink.Component

/- Worlds of typed substitutions, using the actual resource checked
   components. No quotient by runtime behavior or abstract representation. -/
namespace UK1
open ModuleBoundary
variable {A B C X Y : Interface}

-- An open construction is uniform over all ways to supply its inputs.
abbrev Operation (A B : Interface) :=
  (X : Interface) → Component X A → Component X B

def Uniform (f : Operation A B) : Prop :=
  ∀ (X Y : Interface) (u : Component Y X) (x : Component X A),
    f Y (chain u x) = chain u (f X x)

def act (g : Component A B) : Operation A B := fun _ x => chain x g

theorem represent (f : Operation A B) :
    Uniform f ↔ ∃ g : Component A B, f = act g ∧ ∀ k, f = act k → k = g := by
  constructor
  · intro h
    refine ⟨f A (ident A), ?_, ?_⟩
    · funext X x
      simpa only [right_id,act] using h A X x (ident A)
    · intro g e
      rw [e]; exact (left_id g).symm
  · rintro ⟨g,rfl,_⟩ X Y u x
    exact associative u x g

-- Declarations in a context can reduce the set of legal substitutions.
-- Stable predicates (sieves) survive every valid further substitution.
abbrev Rule (A : Interface) := (X : Interface) → Component X A → Prop
def Stable (R : Rule A) :=
  ∀ (X Y : Interface) (u : Component Y X) (x : Component X A),
    R X x → R Y (chain u x)
def pull (R : Rule B) (x : Component A B) : Rule A :=
  fun _ u => R _ (chain u x)

theorem pullComp (R : Rule C) (x : Component A B) (y : Component B C) :
    pull (pull R y) x = pull R (chain x y) := by
  funext X u
  exact congrArg (R X) (associative u x y)

theorem pullStable (R : Rule B) (h : Stable R) (x : Component A B) :
    Stable (pull R x) := by
  intro X Y u v hv
  unfold pull
  rw [associative]
  exact h X Y u _ hv

-- A private witness must be shared BEFORE projection. A public view may
-- forget it, and need not be the only view compatible with the same rule.
def hide (R : Rule A) (view : Component A B) : Rule B :=
  fun X y => ∃ x, R X x ∧ chain x view = y

theorem hideStable (R : Rule A) (h : Stable R) (v : Component A B) :
    Stable (hide R v) := by
  rintro X Y u _ ⟨x,hx,rfl⟩
  exact ⟨chain u x,h X Y u x hx,associative _ _ _⟩

theorem hidePull (R : Rule A) (S : Rule B) (v : Component A B) :
    (∀ X y, hide R v X y → S X y) ↔ (∀ X x, R X x → pull S v X x) := by
  constructor
  · exact fun h X x hx => h X _ ⟨x,hx,rfl⟩
  · rintro h X _ ⟨x,hx,rfl⟩
    exact h X x hx

abbrev Closed (A : Interface) := Component ModuleBoundary.empty A
-- Two extensions of a closed specification. Compare factorization
-- through a closed witness with universal safety under all completions.
def least (S : Closed A → Prop) : Rule A := fun X x =>
  ∃ (c : Closed A) (u : Component X ModuleBoundary.empty), S c ∧ chain u c = x
def greatest (S : Closed A → Prop) : Rule A := fun _ x =>
  ∀ u : Closed _, S (chain u x)

theorem leastStable (S : Closed A → Prop) : Stable (least S) := by
  rintro X Y v _ ⟨c,u,h,rfl⟩
  exact ⟨c,chain v u,h,associative _ _ _⟩

theorem greatestStable (S : Closed A → Prop) : Stable (greatest S) := by
  intro X Y u x h v
  rw [← associative]
  exact h _

theorem bounds (R : Rule A) (h : Stable R) (X : Interface) (x : Component X A) :
    (least (R ModuleBoundary.empty) X x → R X x) ∧
    (R X x → greatest (R ModuleBoundary.empty) X x) := by
  constructor
  · rintro ⟨c,u,hc,rfl⟩
    exact h _ _ u c hc
  · exact fun hx u => h _ _ u x hx

theorem emptyEnd (u : Closed ModuleBoundary.empty) : u = ident _ := by
  apply same <;> funext i <;> exact Fin.elim0 i

theorem closedAgreement (S : Closed A → Prop) :
    least S ModuleBoundary.empty = S ∧ greatest S ModuleBoundary.empty = S := by
  constructor
  · funext x
    apply propext
    constructor
    · rintro ⟨c,u,h,rfl⟩
      rwa [emptyEnd u,left_id]
    · exact fun h => ⟨x,ident _,h,left_id _⟩
  · funext x
    apply propext
    constructor
    · intro h; simpa only [left_id] using h (ident _)
    · intro h u; rwa [emptyEnd u,left_id]

-- One environment may be legal only under additional equations.
-- A client need not handle inputs outside that environment.
def Realizes (R : Rule A) (S : Rule B) (m : Component A B) :=
  ∀ X x, R X x → S X (chain x m)

theorem compose {R : Rule A} {S : Rule B} {T : Rule C}
    {f : Component A B} {g : Component B C}
    (hf : Realizes R S f) (hg : Realizes S T g) : Realizes R T (chain f g) := by
  intro X x hx
  rw [← associative]
  exact hg X _ (hf X x hx)

end UK1

namespace UK1
open ModuleBoundary
variable {A B U : Interface}

-- An environment with laws can have a generic solution in a larger
-- context U. There may be several private witnesses of the same input.
structure Presentation (R : Rule A) (U : Interface) where
  generic : Component U A
  legal : R U generic
  covers : ∀ X (x : Component X A), R X x → ∃ u : Component X U, chain u generic = x

-- Relative representation on the presenting context, with the extra
-- condition that the implementation cannot observe a hidden choice.
def Independent (p : Component U A) (g : Component U B) :=
  ∀ X (u v : Component X U), chain u p = chain v p → chain u g = chain v g

variable {R : Rule A}
abbrev On (R : Rule A) (B : Interface) :=
  ∀ X (x : Component X A), R X x → Component X B

def NaturalOn (h : Stable R) (f : On R B) :=
  ∀ X Y (u : Component Y X) x (hx : R X x),
    f Y (chain u x) (h X Y u x hx) = chain u (f X x hx)

def Presents (p : Presentation R U) (f : On R B) (g : Component U B) :=
  ∀ X (u : Component X U) (hx : R X (chain u p.generic)),
    f X (chain u p.generic) hx = chain u g

theorem relative (p : Presentation R U) (h : Stable R) (f : On R B) :
    NaturalOn h f ↔ ∃ g, Independent p.generic g ∧ Presents p f g ∧
      ∀ k, Presents p f k → k = g := by
  constructor
  · intro hn
    let g := f U p.generic p.legal
    have hp : Presents p f g := fun X u _ => hn U X u _ p.legal
    refine ⟨g,?_,hp,?_⟩
    · intro X u v e
      rw [← hp X u (h U X u _ p.legal),← hp X v (h U X v _ p.legal)]
      congr 1
    · intro k hk
      have hh := (hk U (ident U) (h U U (ident U) _ p.legal)).symm.trans
        (hp U (ident U) (h U U (ident U) _ p.legal))
      simpa only [left_id] using hh
  · rintro ⟨g,_,hp,_⟩ X Y u x hx
    obtain ⟨v,rfl⟩ := p.covers X x hx
    rw [hp X v hx,← associative u v g,← hp Y (chain u v) (h U Y _ _ p.legal)]
    congr 1
    exact (associative u v p.generic).symm

-- If every closed instance is admitted, that need not imply an open
-- derivation. Exactly the maximal extension validates that reflection.
theorem reflects (R : Rule A) (h : Stable R) :
    R = greatest (R ModuleBoundary.empty) ↔
    ∀ X (x : Component X A), (∀ u : Closed X, R _ (chain u x)) → R X x := by
  constructor
  · intro e X x hx
    exact (congrFun (congrFun e X) x).mpr hx
  · intro r
    funext X x
    exact propext ⟨(bounds R h X x).2,r X x⟩
end UK1

namespace UK1
open ModuleBoundary
variable {A B U : Interface} {R : Rule A}

-- Existence, not a computable solver for finding witnesses.
theorem descend (p : Presentation R U) (h : Stable R) (g : Component U B) :
    Independent p.generic g ↔ ∃ f : On R B, NaturalOn h f ∧ Presents p f g := by
  constructor
  · intro hi
    let f : On R B := fun X x hx => chain (Classical.choose (p.covers X x hx)) g
    have hp : Presents p f g := fun X u hx =>
      hi X _ u (Classical.choose_spec (p.covers X _ hx))
    refine ⟨f,(relative p h f).mpr ⟨g,hi,hp,?_⟩,hp⟩
    intro k hk
    have eq := (hk U (ident U) (h U U _ _ p.legal)).symm.trans
      (hp U (ident U) (h U U _ _ p.legal))
    simpa only [left_id] using eq
  · rintro ⟨f,hf,hp⟩
    obtain ⟨k,hk,_,uniq⟩ := (relative p h f).mp hf
    exact (uniq g hp).symm ▸ hk
end UK1

namespace UK1
open ModuleBoundary
variable {A B X Y : Interface}

-- An open draft maps remaining choices X into a goal B. Allowed choices
-- and the goal are separate: otherwise safety is true by construction.
structure Draft (X B : Interface) where
  allowed : Rule X
  fill : Component X B
  goal : Rule B

def Draft.step (d : Draft X B) (v : Component Y X) : Draft Y B :=
  ⟨pull d.allowed v, chain v d.fill, d.goal⟩

def Draft.remaining (d : Draft X B) : Rule X :=
  fun I x => d.allowed I x ∧ pull d.goal d.fill I x

theorem Draft.stepLaw (d : Draft X B) (v : Component Y X) :
    (d.step v).remaining = pull d.remaining v := by
  funext I i
  simp only [step,remaining,pull,associative]

def Draft.viable (d : Draft X B) :=
  ∃ x : Closed X, d.remaining _ x

theorem Draft.viableBefore (d : Draft X B) (v : Component Y X)
    (h : (d.step v).viable) : d.viable := by
  obtain ⟨u,h⟩ := h
  rw [stepLaw] at h
  exact ⟨chain u v,h⟩

theorem Draft.safeAfter (d : Draft X B) (v : Component Y X)
    (h : Realizes d.allowed d.goal d.fill) :
    Realizes (d.step v).allowed (d.step v).goal (d.step v).fill := by
  intro I x hx
  simp only [step,← associative]
  exact h I (chain x v) hx
end UK1
