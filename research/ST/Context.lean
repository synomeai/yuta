import research.UK1.Foundation
import K97.Algebra
import research.B62.State

namespace StateReview
-- ST1. The output telescope can depend on the answer. A transition
-- judgment can admit many completions. Only a graph is lossless as a function.
abbrev Out {A : Type} (D : A → Type) := Sigma D
abbrev Judg (X : Type) {A : Type} (D : A → Type) := X → Out D → Prop
variable {X Y Z A B : Type} {D : A → Type}

def graph (f : X → Y) (x : X) (y : Y) := f x = y

theorem graphIff (p : X → Y → Prop) :
    (∃ f, p = graph f) ↔
      ∀ x, ∃ y, p x y ∧ ∀ z, p x z → y = z := by
  constructor
  · rintro ⟨f,rfl⟩ x
    exact ⟨f x,rfl,fun _ h => h⟩
  · intro h
    let f := fun x => Classical.choose (h x)
    refine ⟨f, ?_⟩
    funext x y
    have k := Classical.choose_spec (h x)
    exact propext ⟨k.2 y, fun e => (show f x = y from e) ▸ k.1⟩

-- Constructive compiler input. No choice or search to run a supplied witness.
structure Real (p : X → Y → Prop) where
  code : X → Y
  sound : ∀ x, p x (code x)

def present (f : X → Out D) : Real (graph f) := ⟨f,fun _ => rfl⟩

theorem roundTrip (f : X → Out D) (u : Real (graph f)) : u.code = f :=
  funext fun x => (u.sound x).symm

example : ¬ ∃ f : Unit → Bool, (fun _ _ => True) = graph f := by
  rw [graphIff]
  rintro h
  obtain ⟨y,_,e⟩ := h ()
  exact Bool.false_ne_true ((e false trivial).symm.trans (e true trivial))

example : ¬ ∃ f : Unit → Bool, (fun _ _ => False) = graph f := by
  rw [graphIff]
  intro h
  exact (h ()).choose_spec.1

-- ST2. Preserve identities across the entire partition, including returns.
namespace Ownership
open Yuta.K97
variable {I V : Type} {a b g a' b' g' : Heap I V}

def Transfer (a b a' b' : Heap I V) :=
  ∃ total, Join a b total ∧ Join a' b' total

theorem trans (h : Transfer a b a' b') (k : Transfer a' b' g g') :
    Transfer a b g g' := by
  obtain ⟨_,ab,mid,rfl⟩ := h
  obtain ⟨_,⟨_,rfl⟩,last⟩ := k
  exact ⟨_,ab,last⟩

theorem exactlyOne (h : Transfer a b a' b') (i : I) (v : V) (owns : a i = some v) :
    (a' i = some v ∧ b' i = none) ∨ (a' i = none ∧ b' i = some v) := by
  obtain ⟨_,⟨_,rfl⟩,dis,e⟩ := h
  have eq := congrFun e i
  rcases dis i with l | r
  · exact .inr ⟨l, by simpa [union,owns,l] using eq.symm⟩
  · exact .inl ⟨by simpa [union,owns,r] using eq.symm,r⟩

theorem framed (h : Transfer a b a' b') (j : Join (union a b) g g') :
    Join (union a' b') g g' := by
  obtain ⟨_,⟨_,rfl⟩,_,e⟩ := h
  rwa [← e]

-- A state-preserving map may duplicate the value read from a cell.
example (v : Bool) : (fun x => (x,x)) v = (v,v) := rfl
example : ¬ Apart (fun _ : Unit => some true) (fun _ => some true) :=
  exclusive (i := ()) rfl rfl
example : Apart (fun _ : Unit => (none : Option Bool)) (fun _ => none) :=
  fun _ => .inl rfl

-- A protocol may count two reads even if its endpoints agree.
example : (fun b : Bool => !(!b)) = id := by funext b; cases b <;> rfl
end Ownership

-- ST3. Same composition laws, different arrows.
structure Composition (Obj : Type) where
  Hom : Obj → Obj → Type
  unit : ∀ i, Hom i i
  seq : ∀ {i j k}, Hom i j → Hom j k → Hom i k
  leftId : ∀ {i j} (f : Hom i j), seq (unit i) f = f
  rightId : ∀ {i j} (f : Hom i j), seq f (unit j) = f
  assoc : ∀ {i j k l} (f : Hom i j) (g : Hom j k) (h : Hom k l),
    seq (seq f g) h = seq f (seq g h)

open ModuleBoundary in
def build : Composition Interface :=
  ⟨Component,ident,chain,left_id,right_id,associative⟩

def relSeq (p : X → Y → Prop) (q : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, p x y ∧ q y z

def execute {I : Type} (W : I → Type) : Composition I where
  Hom i j := W i → W j → Prop
  unit _ := Eq
  seq := relSeq
  leftId := by intros; funext x y; simp [relSeq]
  rightId := by intros; funext x y; simp [relSeq]
  assoc := by
    intros
    funext x y
    apply propext
    constructor
    · rintro ⟨b,⟨a,h,k⟩,l⟩; exact ⟨a,h,b,k,l⟩
    · rintro ⟨a,h,b,k,l⟩; exact ⟨b,⟨a,h,k⟩,l⟩

def pull {I : Type} (C : Composition I) {i j : I}
    (P : ∀ k, C.Hom k j → Prop) (f : C.Hom i j) : ∀ k, C.Hom k i → Prop :=
  fun _ u => P _ (C.seq u f)

theorem composePull {I : Type} (C : Composition I) {i j k : I}
    (P : ∀ l, C.Hom l k → Prop) (f : C.Hom i j) (g : C.Hom j k) :
    pull C (pull C P g) f = pull C P (C.seq f g) := by
  funext l u
  exact congrArg (P l) (C.assoc u f g)

theorem graphSeq (f : X → Y) (g : Y → Z) :
    relSeq (graph f) (graph g) = graph (g ∘ f) := by
  funext x z
  simp [relSeq, graph]

-- One evaluation followed by two uses, versus substituting a computation twice.
def fresh (s : Nat) := (s,s+1)
def share (s : Nat) := let (x,t) := fresh s; ((x,x),t)
def inlineTwice (s : Nat) := let (x,t) := fresh s; let (y,u) := fresh t; ((x,y),u)
theorem different (s : Nat) : share s ≠ inlineTwice s := by simp [share,inlineTwice,fresh]
end StateReview
