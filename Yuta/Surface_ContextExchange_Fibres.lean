import Yuta.Surface_ContextExchange_Regulated

namespace Yuta.ContextExchange
open YutaUsage

/-- A schema with no operations isolates what the wires and budgets contribute. -/
theorem noCalls {S : Schema} (empty : ∀ {k} {d : Fin k → S.I} {i}, S.Op d i → False)
    (M N : Model S) (f : Env N M.X) :
    Compatible M N (diag M) f ↔ ∀ i x, M.view i x = N.view i (f i x) := by
  constructor
  · intro h i x
    exact h.observe (.input (i := i) x)
  · exact fun p => Compatible.ofHom p fun o => (empty o).elim

/-- A parent must have one admissible image for all its children. -/
def Nested {X Y : Type} (P : X → Type) (Q : Y → Type)
    (allow : X → Y → Prop) (observe : Sigma P → Sigma Q → Prop) :=
  ∀ x, ∃ y, allow x y ∧ ∀ p : P x, ∃ q : Q y, observe ⟨x,p⟩ ⟨y,q⟩

/-- Choosing witnesses gives exactly the maps commuting with the parent projection. -/
theorem nested_iff {X Y : Type} (P : X → Type) (Q : Y → Type)
    (allow : X → Y → Prop) (observe : Sigma P → Sigma Q → Prop) :
    Nested P Q allow observe ↔ ∃ (b : X → Y) (f : Sigma P → Sigma Q),
      (∀ x, allow x (b x)) ∧ (∀ p, (f p).1 = b p.1) ∧ ∀ p, observe p (f p) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Classical.skolem.mp h
    let f (p : Sigma P) : Sigma Q := ⟨b p.1,Classical.choose ((hb p.1).2 p.2)⟩
    exact ⟨b,f,fun x => (hb x).1,fun _ => rfl,fun p => Classical.choose_spec ((hb p.1).2 p.2)⟩
  · rintro ⟨b,f,ok,square,test⟩ x
    refine ⟨b x,ok x,fun p => ?_⟩
    rw [← show (f ⟨x,p⟩).1 = b x from square ⟨x,p⟩]
    exact ⟨_,test ⟨x,p⟩⟩

namespace Fibres
structure Family where
  Base : Type
  Part : Base → Type
  out : ∀ x, Part x → Bool

def S : Schema := ⟨Bool,fun _ => Bool,fun _ _ => Empty⟩
inductive Wire : Bool → Bool → Type where
  | parent : Wire true false
def R : Rules S := ⟨Wire⟩

variable (A B : Family)
def carrier : Bool → Type
  | false => A.Base
  | true => Sigma A.Part

def read : (i : Bool) → carrier A i → Bool
  | false,_ => false
  | true,p => A.out p.1 p.2

def project : {i j : Bool} → Wire i j → carrier A i → carrier A j
  | _,_,.parent,p => p.1

def world : World R where
  X := carrier A
  view := read A
  run := fun o => nomatch o
  forget := project A
  permits := fun _ _ _ => True

def Flat := ∀ x, ∀ p : A.Part x, ∃ y, ∃ q : B.Part y, A.out x p = B.out y q

theorem nested : Migrate (world A) (world B) ↔
    Nested A.Part B.Part (fun _ _ => True) (fun p q => A.out p.1 p.2 = B.out q.1 q.2) := by
  refine Iff.trans ?_ (nested_iff ..).symm
  constructor
  · rintro ⟨f,l,h⟩
    exact ⟨f false,f true,fun _ => trivial,l.square Wire.parent,
      (noCalls (S := S) (fun o => nomatch o) _ _ _).mp h true⟩
  · rintro ⟨b,c,_,square,test⟩
    let f : ∀ i, carrier A i → carrier B i
      | false => b
      | true => c
    refine ⟨f,⟨?_,fun _ _ _ _ => trivial⟩,(noCalls (S := S) (fun o => nomatch o) _ _ _).mpr ?_⟩
    · intro i j w p
      change Wire i j at w
      cases w
      exact square p
    · intro i p
      change Bool at i
      cases i
      · rfl
      · exact test p

def old : Family := ⟨Unit,fun _ => Bool,fun _ p => p⟩
def split : Family := ⟨Bool,fun _ => Unit,fun y _ => y⟩

theorem gap : Flat old split ∧ Exchange (world old).toModel (world split).toModel ∧
    ¬ Migrate (world old) (world split) := by
  let f : ∀ i, carrier old i → carrier split i
    | false,_ => false
    | true,p => ⟨p.2,()⟩
  refine ⟨fun _ p => ⟨p,(),rfl⟩,⟨f,(noCalls (S := S) (fun o => nomatch o) _ _ _).mpr ?_⟩,?_⟩
  · intro i p
    change Bool at i
    cases i <;> rfl
  · rw [nested]
    intro h
    obtain ⟨y,_,p⟩ := h ()
    obtain ⟨_,l⟩ := p false
    obtain ⟨_,r⟩ := p true
    exact Bool.false_ne_true (l.trans r.symm)
end Fibres
end Yuta.ContextExchange
