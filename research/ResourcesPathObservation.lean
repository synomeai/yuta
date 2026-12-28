import research.ResourcesPathStructural
import research.PrinciplesRulesLeast
import research.ExchangeContextLocal

namespace Yuta.Origin
open Foundation

def answers (w : Paths) := fun p => Closure.Least Rule (p,w)

theorem sameAnswers (x y : Paths) : answers x = answers y ↔ shape x = shape y := by
  rw [← quotient]
  simp only [answers,funext_iff,eq_iff_iff,permission]

/-- A test may add a neighbour or substitute in either direction. -/
inductive Action where
  | beside (w : Paths)
  | outside (w : Paths)
  | inside (w : Paths)

def act : Action → Paths → Paths
  | .beside w,x => w ++ x
  | .outside w,x => plug w x
  | .inside w,x => plug x w

def observer : System Paths Action (Port → Prop) := ⟨answers,fun x a y => act a x = y⟩

theorem same (x y : Paths) : Same observer x y ↔ shape x = shape y := by
  constructor
  · exact fun h => (sameAnswers x y).mp ((stable observer).see h)
  · intro h
    have step {p q} (e : shape p = shape q) (a : Action) :
        shape (act a p) = shape (act a q) := by
      cases a <;> simp only [act,append,subst,e]
    refine ⟨fun p q => shape p = shape q,⟨fun e => (sameAnswers _ _).mpr e,?_,?_⟩,h⟩
    · intro p q e a z t
      change act a p = z at t
      subst z
      exact ⟨_,rfl,step e a⟩
    · intro p q e a z t
      change act a q = z at t
      subst z
      exact ⟨_,rfl,step e a⟩

namespace Joint
open ContextExchange

inductive Op : {k : Nat} → (Fin k → Unit) → Unit → Type where
  | combine : Op (k := 2) (fun _ => ()) ()
  | replace : Op (k := 2) (fun _ => ()) ()
abbrev S : Schema := ⟨Unit,fun _ => Port → Prop,@Op⟩
abbrev raw : Model S where
  X := fun _ => Paths
  view := fun _ => answers
  run := fun o u => match o with
    | .combine => u 0 ++ u 1
    | .replace => plug (u 0) (u 1)
abbrev small : Model S where
  X := fun _ => Shape
  view := fun _ s p => permits p s
  run := fun o u => match o with
    | .combine => add (u 0) (u 1)
    | .replace => mul (u 0) (u 1)

theorem visible (w : Paths) (s : Shape) (h : shape w = s) :
    answers w = (fun p => permits p s) := by
  subst s
  funext p
  exact propext ((permission p w).trans (reflect p w))

theorem compress : Compatible raw small (diag raw) (fun _ => shape) := by
  refine ⟨fun p => shape p.2.1 = p.2.2,?_,fun p => visible _ _⟩
  intro p a
  cases a with
  | input => rfl
  | call o x y e =>
    change Op _ _ at o
    dsimp only at e
    cases o with
    | combine =>
      change shape (x 0 ++ x 1) = add (y 0) (y 1)
      rw [append,e 0,e 1]
    | replace =>
      change shape (plug (x 0) (x 1)) = mul (y 0) (y 1)
      rw [subst,e 0,e 1]

theorem expand : Compatible small raw (diag small) (fun _ => rep) := by
  refine ⟨fun p => shape p.2.2 = p.2.1,?_,fun _ h => (visible _ _ h).symm⟩
  intro p a
  cases a with
  | input s => exact onto s
  | call o x y e =>
    change Op _ _ at o
    dsimp only at e
    cases o with
    | combine =>
      change shape (y 0 ++ y 1) = add (x 0) (x 1)
      rw [append,e 0,e 1]
    | replace =>
      change shape (plug (y 0) (y 1)) = mul (x 0) (x 1)
      rw [subst,e 0,e 1]

theorem both (V : S.I → Type) : Included raw small V ∧ Included small raw V :=
  ⟨(every _ _).mp ⟨_,compress⟩ V,(every _ _).mp ⟨_,expand⟩ V⟩

end Joint
end Yuta.Origin
