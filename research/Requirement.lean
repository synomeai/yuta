import research.ConstructionSpec

namespace Requirement
universe u

-- CS9. The number of declarations is fixed. Later domains may depend
-- on earlier values. This is a semantic model, not a Term quotation.
inductive Tel : Nat → Type (u+1) where
  | nil : Tel 0
  | ask (A : Type u) (tail : A → Tel n) : Tel (n+1)

def Val : {n : Nat} → Tel.{u} n → Type u
  | _, .nil => PUnit
  | _, .ask A k => Σ a : A, Val (k a)

def append : {n : Nat} → (t : Tel n) → (Val t → Tel m) → Tel (m+n)
  | _, .nil, k => k PUnit.unit
  | _, .ask A f, k => .ask A fun a => append (f a) (fun b => k ⟨a,b⟩)

structure Iso (A B : Type u) where
  toB : A → B
  toA : B → A
  left : ∀ a, toA (toB a) = a
  right : ∀ b, toB (toA b) = b

-- Completing in stages and splitting a completed assignment are inverse.
noncomputable def stages {n m} (t : Tel.{u} n) (k : Val t → Tel.{u} m) :
    Iso (Val (append t k)) (Σ a : Val t, Val (k a)) := by
  induction t with
  | nil => exact ⟨fun b => ⟨PUnit.unit,b⟩, fun p => p.2, fun _ => rfl, fun _ => rfl⟩
  | ask A f ih =>
    let e := fun a => ih a (fun b => k ⟨a,b⟩)
    refine ⟨fun ⟨a,r⟩ => ⟨⟨a,((e a).toB r).1⟩,((e a).toB r).2⟩,
      fun ⟨⟨a,b⟩,c⟩ => ⟨a,(e a).toA ⟨b,c⟩⟩,?_,?_⟩
    · rintro ⟨a,r⟩
      exact congrArg (fun z => Sigma.mk a z) ((e a).left r)
    · rintro ⟨⟨a,b⟩,c⟩
      exact congrArg (fun z => (⟨⟨a,z.1⟩,z.2⟩ : Σ x : Val (.ask A f), Val (k x))) ((e a).right ⟨b,c⟩)

-- Fixed decoding of countably named closed specifications cannot cover
-- every external predicate on Nat, even allowing non-decidable decoding.
theorem diagonal (decode : Nat → Nat → Prop) :
    ∃ P : Nat → Prop, ∀ i, ¬ (∀ x, decode i x ↔ P x) := by
  refine ⟨fun n => ¬ decode n n,fun i h => ?_⟩
  have no : ¬ decode i i := fun p => (h i).mp p p
  exact no ((h i).mpr no)

-- CS10. The second field is data when required; proof-only requirements
-- use PLift. Every small family admits a two-field semantic presentation.
structure Request where
  choice : Type u
  need : choice → Type u

abbrev Real (q : Request) := Σ a : q.choice, q.need a
def fields (q : Request) : Tel 2 := .ask q.choice fun a => .ask (q.need a) fun _ => .nil
def present (q : Request) : Iso (Real q) (Val (fields q)) :=
  ⟨fun ⟨a,b⟩ => ⟨a,b,PUnit.unit⟩, fun ⟨a,b,_⟩ => ⟨a,b⟩, fun _ => rfl,fun _ => rfl⟩

def plain (A : Type u) : Request := ⟨A, fun _ => PUnit⟩
def law (A : Type) (P : A → Prop) : Request := ⟨A, fun a => PLift (P a)⟩
def relation (A : Type) (B : A → Type) (R : ∀ a, B a → Prop) : Request :=
  law (Σ a, B a) (fun p => R p.1 p.2)
def transform (A : Type) (B : A → Type) (R : ∀ a, B a → Prop) : Request :=
  law (∀ a, B a) (fun f => ∀ a, R a (f a))

def graph (A : Type) (B : A → Type) (R : ∀ a, B a → Prop) :
    Iso (Real (transform A B R)) (∀ a, {b : B a // R a b}) :=
  ⟨fun p a => ⟨p.1 a,p.2.down a⟩,fun g => ⟨fun a => (g a).1,⟨fun a => (g a).2⟩⟩,
    fun _ => rfl,fun _ => rfl⟩

-- A client may forget evidence exactly when its result is constant
-- on each fiber. Restrict to inhabited choices; no default required.
def forget {q : Request} (p : Real q) : {a // Nonempty (q.need a)} := ⟨p.1,⟨p.2⟩⟩
theorem descends {q : Request} {X : Type} (read : Real q → X) :
    (∃ f : {a // Nonempty (q.need a)} → X, ∀ p, read p = f (forget p)) ↔
    ∀ a (h k : q.need a), read ⟨a,h⟩ = read ⟨a,k⟩ := by
  constructor
  · rintro ⟨f,e⟩ a h k; rw [e,e]; rfl
  · intro e
    exact ⟨fun a => read ⟨a.val,Classical.choice a.property⟩,fun p => e _ _ _⟩

def bit : Request := ⟨Unit,fun _ => Bool⟩
example : ¬ ∃ f : {a // Nonempty (bit.need a)} → Bool, ∀ p : Real bit, p.2 = f (forget p) := by
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h ⟨(),false⟩).trans (h ⟨(),true⟩).symm)

end Requirement

namespace Requirement
open ModuleBoundary YutaCore YutaUsage
variable {I J K O : Interface}

-- Residual obligations on actual, jointly budgeted production components.
def residual (P : Component I O → Prop) (g : Component J O) (f : Component I J) :=
  P (chain f g)

theorem residualChain (P : Component I O → Prop) (g : Component J O) (h : Component K J) :
    residual (residual P g) h = residual P (chain h g) := by
  funext x
  simp only [residual,associative]

theorem exactCompletion (P : Component I O → Prop) (g : Component J O) :
    (∃ f, residual P g f) ↔ ∃ c, P c ∧ ∃ f : Component I J, chain f g = c := by
  constructor
  · rintro ⟨f,h⟩; exact ⟨_,h,f,rfl⟩
  · rintro ⟨_,h,f,rfl⟩; exact ⟨f,h⟩

-- A syntactically typable substitution is not a public implementation.
-- Same two images, each a type variable, both draw the same linear slot.
private def lin := Mode.pass .linear
private def one := Ctx.bind .nil lin (.univ 0)
private def two := Ctx.bind one lin (.univ 0)
private theorem uni {n} {g : Ctx n} : IsType g (.univ 0) :=
  ⟨1,_,.univ,_,.refl,.refl⟩
private def dup : YutaCore.Sub 2 1 := fun _ => .var 0

theorem typedButImpossible : TypedSub two one dup ∧
    ¬ ∃ p : Plan.Images 2 1, (∀ i, Uses one true (dup i) (p i)) ∧
      Safe two one (Plan.columns p) := by
  constructor
  · refine ⟨.bind (.bind .nil uni) uni,.bind .nil uni,?_⟩
    intro i
    rcases (show i = 0 ∨ i = 1 from (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i) with rfl|rfl <;>
      exact ⟨_,.var 0,_,.refl,.refl⟩
  · rintro ⟨p,uses,safe⟩
    have ep : p = fun _ => .var 0 := by
      funext i
      have h := uses i
      unfold dup at h
      generalize p i = r at *
      cases h; rfl
    subst p
    have b : Budget two (fun _ => 1) := by
      intro i c
      rcases (show i = 0 ∨ i = 1 from (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i) with rfl|rfl <;>
        rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide
    exact (by decide : ¬ Fits lin (1 + 1)) (safe _ b 0)

-- Connect the generic presentation to CS2 without losing the witness.
def fromSpec {C W B} (d : ConstructionSpec.Sem C W B) (s : ConstructionSpec.Spec C W B) :=
  law C (ConstructionSpec.Meets d s)

def previous {C W B} (d : ConstructionSpec.Sem C W B) (s : ConstructionSpec.Spec C W B) :
    Iso (ConstructionSpec.Real d s) (Real (fromSpec d s)) :=
  ⟨fun p => ⟨p.val,⟨p.property⟩⟩, fun p => ⟨p.1,p.2.down⟩, fun _ => rfl,fun _ => rfl⟩
end Requirement

namespace Requirement
open ModuleBoundary
variable {I J O : Interface}

-- Fix the base I, including any initial capabilities. The weakest
-- sufficient precondition is forced by the rules for completion.
theorem weakest (P : Component I O → Prop) (g : Component J O)
    (Q : Component I J → Prop) :
    (∀ f, Q f → residual P g f) ↔
    ∀ c, (∃ f, Q f ∧ chain f g = c) → P c := by
  constructor
  · rintro h _ ⟨f,q,rfl⟩; exact h f q
  · exact fun h f q => h _ ⟨f,q,rfl⟩

-- Dropping the implementation field in favor of mere satisfiability
-- destroys executable choice. The collapse is characterized exactly.
theorem recoverChoice (q : Request) :
    (∃ back : Nonempty (Real q) → Real q, ∀ p, back ⟨p⟩ = p) ↔
    Subsingleton (Real q) := by
  constructor
  · rintro ⟨back,h⟩
    exact ⟨fun a b => (h a).symm.trans (h b)⟩
  · intro h
    exact ⟨Classical.choice,fun _ => h.allEq _ _⟩
end Requirement

namespace Requirement
variable {X Y : Type}

-- Exactly when can a two-provider law be replaced by two independent
-- checks without introducing shared information or losing solutions?
theorem independent (R : X → Y → Prop) :
    (∃ P : X → Prop, ∃ Q : Y → Prop, ∀ x y, R x y ↔ P x ∧ Q y) ↔
    ∀ x y u v, R x y → R u v → R x v := by
  constructor
  · rintro ⟨P,Q,h⟩ x y u v a b
    exact (h x v).mpr ⟨((h x y).mp a).1,((h u v).mp b).2⟩
  · intro cross
    refine ⟨fun x => ∃ y, R x y,fun y => ∃ x, R x y,fun x y => ?_⟩
    constructor
    · exact fun e => ⟨⟨y,e⟩,⟨x,e⟩⟩
    · rintro ⟨⟨v,a⟩,⟨u,b⟩⟩; exact cross x v u y a b

example : ¬ ∃ P Q : Bool → Prop, ∀ x y, x = y ↔ P x ∧ Q y :=
  fun h => Bool.false_ne_true ((independent Eq).mp h false false true true rfl rfl)

-- If independent checking is required, what must an export reveal?
-- Equal tags must imply identical compatibility with every decoder.
theorem sufficientTag {T : Type} (tag : X → T) (R : X → Y → Prop) :
    (∃ check : T → Y → Prop, ∀ x y, R x y ↔ check (tag x) y) ↔
    ∀ x u, tag x = tag u → ∀ y, R x y ↔ R u y := by
  constructor
  · rintro ⟨check,h⟩ x u e y; rw [h,h,e]
  · intro same
    refine ⟨fun t y => ∃ u, tag u = t ∧ R u y,fun x y => ?_⟩
    exact ⟨fun h => ⟨x,rfl,h⟩,fun ⟨u,e,h⟩ => (same u x e y).mp h⟩
end Requirement

namespace Requirement
variable {X Y T : Type}

-- The compatibility profile itself is a sufficient view. On reachable
-- tags it can be computed extensionally from ANY lossless view, in fact
-- even on all tags by using the supplied check as a default.
theorem coarsest (tag : X → T) (R : X → Y → Prop) :
    (∃ check : T → Y → Prop, ∀ x y, R x y ↔ check (tag x) y) ↔
    ∃ project : T → (Y → Prop), ∀ x, project (tag x) = R x := by
  constructor
  · rintro ⟨check,h⟩
    exact ⟨check,fun x => funext fun y => propext (h x y).symm⟩
  · rintro ⟨f,h⟩; exact ⟨f,fun x y => by rw [h]⟩

-- Shared tags suffice for the whole relation iff they distinguish
-- incompatible rows. New partners can distinguish rows equal today.
example : let R := fun (x y : Bool) => y = false ∨ x = true
          (∀ x u, R x false ↔ R u false) ∧ ¬ (R false true ↔ R true true) := by
  decide

-- Replace the whole telescope by one bundled value at the semantic
-- level. Does not authorize duplicating or discarding its fields.
def bundleIso {n} (t : Tel.{u} n) : Iso (Val t) (Real (plain (Val t))) :=
  ⟨fun a => ⟨a,PUnit.unit⟩,fun b => b.1,fun _ => rfl,fun _ => rfl⟩

-- The inner requirement is a TYPE. Even an empty fiber can be stated.
example : ¬ Nonempty (Real (law Bool (fun _ => False))) :=
  fun ⟨p⟩ => p.2.down
end Requirement
