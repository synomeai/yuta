import YutaCheck.Check

/- Extension contracts for directed multi-step reduction. Old terms
   are included by 'embed'. Lowering has to simulate every new rule. -/
namespace ExtLaw
universe u
structure Theory where
  Expr : Type u
  red : Expr → Expr → Prop
  refl : ∀ x, red x x
  trans : ∀ {x y z}, red x y → red y z → red x z

variable {A B C : Theory}
def Meet (A : Theory) (x y : A.Expr) := ∃ z, A.red x z ∧ A.red y z
def Confluent (A : Theory) := ∀ x y z, A.red x y → A.red x z → Meet A y z

structure Extension (A B : Theory) where
  embed : A.Expr → B.Expr
  lower : B.Expr → A.Expr
  old : ∀ x, lower (embed x) = x
  lift : ∀ {x y}, A.red x y → B.red (embed x) (embed y)
  sim : ∀ {x y}, B.red x y → A.red (lower x) (lower y)
  realize : ∀ x, B.red x (embed (lower x))

def seq (f : Extension A B) (g : Extension B C) : Extension A C where
  embed := g.embed ∘ f.embed
  lower := f.lower ∘ g.lower
  old x := by simp [g.old,f.old]
  lift h := g.lift (f.lift h)
  sim h := f.sim (g.sim h)
  realize x := C.trans (g.realize x) (g.lift (f.realize _))

theorem conservative (f : Extension A B) (x y : A.Expr) :
    Meet B (f.embed x) (f.embed y) ↔ Meet A x y := by
  constructor
  · rintro ⟨z,p,q⟩
    exact ⟨f.lower z,by simpa only [f.old] using f.sim p,by simpa only [f.old] using f.sim q⟩
  · rintro ⟨z,p,q⟩
    exact ⟨f.embed z,f.lift p,f.lift q⟩

theorem inheritConfluence (f : Extension A B) (h : Confluent A) : Confluent B := by
  intro x y z p q
  obtain ⟨w,a,b⟩ := h _ _ _ (f.sim p) (f.sim q)
  exact ⟨f.embed w,B.trans (f.realize y) (f.lift a),B.trans (f.realize z) (f.lift b)⟩

-- Actual YutaCore.Path; the extra node may be implemented by any
-- lowering. No reduction out of an old term can inspect new syntax.
open YutaCore YutaUsage
def base (n : Nat) : Theory := ⟨Term n,Path,fun _ => .refl,fun h k => .trans h k⟩

inductive Plus (n : Nat) (E : Type) where
  | old (t : Term n)
  | extra (e : E)

variable {n : Nat} {E : Type}
def expand (L : E → Term n) : Plus n E → Term n
  | .old t => t
  | .extra e => L e

def extended (L : E → Term n) : Theory where
  Expr := Plus n E
  red x y := x = y ∨ ∃ t, y = .old t ∧ Path (expand L x) t
  refl _ := .inl rfl
  trans := by
    rintro x y z (rfl|⟨t,rfl,h⟩) b
    · exact b
    rcases b with rfl|⟨w,rfl,k⟩
    · exact .inr ⟨t,rfl,h⟩
    · exact .inr ⟨w,rfl,h.trans k⟩

def derived (L : E → Term n) : Extension (base n) (extended L) where
  embed := Plus.old
  lower := expand L
  old _ := rfl
  lift h := .inr ⟨_,rfl,h⟩
  sim := by
    rintro x y (rfl|⟨t,rfl,h⟩)
    · exact Path.refl
    · exact h
  realize _ := .inr ⟨_,rfl,.refl⟩

theorem derivedConfluent (L : E → Term n) : Confluent (extended L) :=
  inheritConfluence (derived L) (fun _ _ _ p q => confluence p q)

-- Each rule alone normalizes in at most one step, their unchecked
-- union on the SAME new head is not confluent.
def rule (v : Bool) (x y : Option Bool) := x = y ∨ (x = none ∧ y = some v)

theorem single (v : Bool) {x y z} (a : rule v x y) (b : rule v x z) :
    ∃ w, rule v y w ∧ rule v z w := by
  rcases a with rfl|⟨rfl,rfl⟩
  · exact ⟨z,b,.inl rfl⟩
  rcases b with rfl|⟨_,rfl⟩
  · exact ⟨some v,.inl rfl,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨_,.inl rfl,.inl rfl⟩

def both (x y : Option Bool) := rule true x y ∨ rule false x y
example : both none (some true) ∧ both none (some false) ∧
    ¬ ∃ w, both (some true) w ∧ both (some false) w := by
  simp [both,rule]

-- Preserving the type alone does not authorize adding a conversion.
example : ∃ x y A : Term 2, AtType (.bind (.bind .nil .index (.univ 0)) .index (.univ 0)) x A ∧
    AtType (.bind (.bind .nil .index (.univ 0)) .index (.univ 0)) y A ∧ ¬ Join x y := by
  refine ⟨.var 0,.var 1,.univ 0,⟨_,.var 0,_,.refl,.refl⟩,⟨_,.var 1,_,.refl,.refl⟩,?_⟩
  exact YutaCheck.distinct Path.refl Path.refl trivial trivial (by decide)

-- Two independently defined derived heads can coexist by tagging
-- their origins. Old reductions are unchanged, also for the sum.
def install (f : E → Term n) (g : F → Term n) := extended (Sum.elim f g)

theorem together (f : E → Term n) (g : F → Term n) :
    Confluent (install f g) := derivedConfluent (Sum.elim f g)

-- If the two heads are instead exported as the same symbol, a common
-- reduct for ALL instantiations becomes necessary.
theorem overlap (d : Extension A B) (x : B.Expr) (l r : A.Expr)
    (a : B.red x (d.embed l)) (b : B.red x (d.embed r))
    (conf : Confluent A) : Meet A l r :=
  (conservative d l r).mp (inheritConfluence d conf x _ _ a b)

-- A conservative relation can still be presented by a looping step
-- strategy. Reduction of the macro to old code must be provided as
-- a terminating algorithm, not searched in the reflexive closure.
inductive Instruction | macroNode | endNode deriving DecidableEq
def instruction : Theory where
  Expr := Instruction
  red x y := x = y ∨ y = .endNode
  refl _ := .inl rfl
  trans := by
    rintro x y z h (rfl|k)
    · exact h
    · exact .inr k

def trivialTheory : Theory := ⟨Unit,fun _ _ => True,fun _ => trivial,fun _ _ => trivial⟩
def dropMacro : Extension trivialTheory instruction where
  embed _ := .endNode
  lower _ := ()
  old _ := rfl
  lift _ := .inl rfl
  sim _ := trivial
  realize _ := .inr rfl

inductive Step : Instruction → Instruction → Prop where
  | expand : Step .macroNode .endNode
  | repeatMacro : Step .macroNode .macroNode

theorem stepValid {x y} (s : Step x y) : instruction.red x y := by
  cases s
  · exact Or.inr rfl
  · exact Or.inl rfl

example : ∃ trace : Nat → Instruction, (∀ i, Step (trace i) (trace (i+1))) ∧
    (∀ i, trace i ≠ .endNode) :=
  ⟨fun _ => .macroNode,fun _ => .repeatMacro,fun _ => by intro h; cases h⟩

end ExtLaw
