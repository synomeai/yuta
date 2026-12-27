import research.ContextExchange.Regulated

namespace Yuta.ContextExchange
open YutaUsage

/-- A schema with no operations isolates what the wires and budgets contribute. -/
theorem noCalls {S : Schema} (empty : ∀ {k} {d : Fin k → S.I} {i}, S.Op d i → False)
    (M N : Model S) (f : Env N M.X) :
    Compatible M N (diag M) f ↔ ∀ i x, M.view i x = N.view i (f i x) := by
  constructor
  · intro h i x
    exact congrFun (congrFun ((local_iff _ _ _ _).mp h) i) (.input x)
  · intro p
    refine ⟨Agree M N,?_,fun _ h => h⟩
    intro q h
    cases h with
    | input x => exact p _ x
    | call o => exact (empty o).elim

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
def Nested := ∀ x, ∃ y, ∀ p : A.Part x, ∃ q : B.Part y, A.out x p = B.out y q

theorem nested : Migrate (world A) (world B) ↔ Nested A B := by
  constructor
  · rintro ⟨f,l,h⟩ x
    have eq := (noCalls (S := S) (fun o => nomatch o) _ _ _).mp h
    refine ⟨f false x,fun p => ?_⟩
    have base : (f true ⟨x,p⟩ : Sigma B.Part).1 = (f false x : B.Base) :=
      l.square Wire.parent ⟨x,p⟩
    have out : A.out x p = B.out (f true ⟨x,p⟩).1 (f true ⟨x,p⟩).2 := eq true ⟨x,p⟩
    rw [← base]
    exact ⟨_,out⟩
  · intro h
    let b (x : A.Base) := Classical.choose (h x)
    have u (x : A.Base) (p : A.Part x) : ∃ q : B.Part (b x), A.out x p = B.out (b x) q :=
      Classical.choose_spec (h x) p
    let f : ∀ i, carrier A i → carrier B i
      | false,x => b x
      | true,p => ⟨b p.1,Classical.choose (u p.1 p.2)⟩
    refine ⟨f,⟨?_,fun _ _ _ _ => trivial⟩,(noCalls (S := S) (fun o => nomatch o) _ _ _).mpr ?_⟩
    · intro i j w p
      change Wire i j at w
      cases w
      rfl
    · intro i p
      change Bool at i
      cases i
      · rfl
      · exact Classical.choose_spec (u p.1 p.2)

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
    obtain ⟨y,p⟩ := h ()
    obtain ⟨_,l⟩ := p false
    obtain ⟨_,r⟩ := p true
    exact Bool.false_ne_true (l.trans r.symm)
end Fibres
end Yuta.ContextExchange
