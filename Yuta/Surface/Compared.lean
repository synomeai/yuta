import Yuta.Surface.Typing
import Yuta.Surface.Branch

/-! **Every function is compared at every argument.** Let `θ` give closed
members of their types to the unknown constants. A comparison that went through
all cases was made in a case that is good for an extension of `θ`, with a source
term of the right type, and the kernel term is equal to it (`compared`). -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)

variable {s : Sig} {L : String → Prop} {θ : SigMap} {v : View} {c d : Case}

attribute [local irreducible] deep

variable {p : Pos} {name : String} {body : Syn} {a t : Expr}

/-- **Every function is compared at every argument.** -/
theorem compared (D : Declared s) (full : s.holes = []) {x} (h : everywhere 256 (sameBody p name body a t) v c = .ok x) (still : c.waiting = []) (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : Ty s.fams (θ.act a)) (R : Rests s v body a) :
    ∃ e r d L' θ', check deep body a v e = .ok (r,d) ∧ d.waiting = [] ∧ (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ e.env.families = c.env.families ∧
      Meets s (θ.act a) (θ.act t) (θ'.act r) := by
  -- A raw Made environment need not provide kernel derivations for its
  -- local values. Keep the reading obligation at the actual interpretation.
  refine comparedAlong D full h still m g kt ka ty R
    (I := fun _ _ e => RetryFrom v body a c e) .startAt ?_ ?_ ?_
  · intro M η e u b ws history st sub ext me ge request
  · intro M η e u b ss d y e' K ξ history _ request shape mem run _ _ _ _
    exact .next history request shape mem run
  · intro M η e history st sub ext me ge
    have expected : IsTy s (Now s (· = η) M v e) M a :=
      ⟨ka.mono sub,by rintro ξ ⟨rfl,_⟩; rw [ext.act ka]; exact ty⟩
#print axioms compared
end Surface.Reread
