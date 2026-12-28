import research.ExchangeContextLocal
import research.ExchangePublicSame

namespace Yuta.ContextExchange.Bridge
open Foundation
variable {X Y A O : Type}

inductive Op (A : Type) : {k : Nat} → (Fin k → Unit) → Unit → Type where
  | start : Op A (k := 0) (fun _ => ()) ()
  | step (a : A) : Op A (k := 1) (fun _ => ()) ()

def schema (A O : Type) : Schema := ⟨Unit,fun _ => O,@Op A⟩

def encode (m : PublicSame.Machine X A O) : Model (schema A O) where
  X := fun _ => X
  view := fun _ => m.out
  run := fun o args => match o with
    | .start => m.start
    | .step a => m.step (args 0) a

variable (m : PublicSame.Machine X A O) (n : PublicSame.Machine Y A O)

/-- The old four obligations are exactly closure for the nullary and unary
operations plus input commitments and observation equality. -/
theorem recovers : Exchange (encode m) (encode n) ↔ PublicSame.Possible m n := by
  constructor
  · rintro ⟨f,P,c,v⟩
    refine ⟨f (),fun x y => P ⟨(),x,y⟩,⟨?_,?_⟩,?_,?_⟩
    · intro x y p
      exact v _ p
    · intro x y p a
      have e := c (Layer.call (M := encode m) (N := encode n)
        (a := diag (encode m)) (b := f) (P := P)
        (k := 1) (d := fun _ => ()) (i := ()) (.step a) (fun _ => x) (fun _ => y) (fun _ => p))
      exact e
    · have e := c (Layer.call (M := encode m) (N := encode n)
        (a := diag (encode m)) (b := f) (P := P)
        (k := 0) (d := fun _ => ()) (i := ()) .start (fun i => Fin.elim0 i)
          (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))
      exact e
    · intro x
      exact c (Layer.input (M := encode m) (N := encode n)
        (a := diag (encode m)) (b := f) (P := P) (i := ()) x)
  · rintro ⟨f,P,h⟩
    refine ⟨fun _ => f,fun p => P p.2.1 p.2.2,?_,fun _ p => h.out p⟩
    intro q r
    cases r with
    | input x => exact h.moved x
    | call o x y z =>
      change Op A _ _ at o
      cases o with
      | start => exact h.begin
      | step a => exact h.step (z 0) a

theorem recoversInclusion :
    Included (encode m) (encode n) (encode m).X ↔
    PublicSame.Initial m n ∧ ∀ x, ∃ y, PublicSame.Agree m n x y := by
  rw [← universal,recovers,PublicSame.possible]
end Yuta.ContextExchange.Bridge
