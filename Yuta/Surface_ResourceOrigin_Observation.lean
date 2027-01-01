import Yuta.Kernel_ResourceOrigin_Structural
import Yuta.Kernel_LeastSystem
import Yuta.Surface_ContextExchange_Local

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
    refine ⟨_, Stable.of_forward observer (R := (Information.indist shape).r) Eq.symm
      (fun e => (sameAnswers _ _).mpr e) ?_, h⟩
    intro p q e a z t
    change act a p = z at t
    subst z
    refine ⟨act a q, rfl, ?_⟩
    change shape p = shape q at e
    change shape (act a p) = shape (act a q)
    cases a <;> simp only [act,append,subst,e]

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
  refine Compatible.ofHom (fun _ x => visible x _ rfl) ?_
  intro k d i o x
  change Op _ _ at o
  cases o with
  | combine => exact append _ _
  | replace => exact subst _ _

theorem expand : Compatible small raw (diag small) (fun _ => rep) := by
  have h := (local_iff _ _ _ _).mp (ContextExchange.reuse raw small (fun _ => rep) compress)
  have sectionEq : (fun (_ : S.I) (x : Shape) => shape (rep x)) = diag small :=
    funext fun _ => funext onto
  rw [sectionEq] at h
  exact (local_iff _ _ _ _).mpr h.symm

theorem both (V : S.I → Type) : Included raw small V ∧ Included small raw V :=
  ⟨(every _ _).mp ⟨_,compress⟩ V,(every _ _).mp ⟨_,expand⟩ V⟩

end Joint
end Yuta.Origin
