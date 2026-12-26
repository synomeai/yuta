import Yuta.Kernel.UK3.SigAction
import Yuta.Kernel.UK3.ResourceSteps
import Yuta.Kernel.UK3.Signature
import Yuta.Kernel.UK3.Meaning
import Yuta.Kernel.UK3.Reduction
import Yuta.Kernel.UK2.Normalization
import Yuta.Kernel.UK25.Payload
import Yuta.Kernel.UK3.Normalization

/-! Identity, composition, budgets, and the four uses of the one action:
local substitution, filling holes, unfolding definitions, linking. -/
namespace UK3
open UK2
open YutaUsage (D Q Mode Fits Rig rank)

variable {d e f : Env} {θ η : SigMap}

/-! Morphisms and substitutions compose -/

theorem SigMap.actComp (η θ : SigMap) (t : Expr) : (η.comp θ).act t = η.act (θ.act t) := by
  induction t using Expr.rec
    (motive_2 := fun xs => xs.map (η.comp θ).act = (xs.map θ.act).map η.act) with
  | _ => simp_all [SigMap.act,SigMap.comp]

/-- `(η,r)` after `(θ,s)`: the images of variables go through both. -/
theorem SigMap.stages (cl : η.Closed) (s r : Sub) (t : Expr) :
    run r (η.act (run s (θ.act t))) = run (run r ∘ η.act ∘ s) ((η.comp θ).act t) := by
  rw [actRun cl,runRun,actComp]

theorem SigMap.compRow (η θ : SigMap) (r : Row) : (η.comp θ).row r = η.row (θ.row r) := by
  have eq : (η.comp θ).act = η.act ∘ θ.act := funext (actComp η θ)
  have fld : (η.comp θ).field = η.field ∘ θ.field := by
    funext x
    cases x <;> simp [SigMap.field,SigMap.binder,eq]
  simp [SigMap.row,eq,fld]

/-! Both halves of the action at once -/

/-! Budgets -/

def endpoint (m : Mode → D) (frame : Ctx) : Uses := fun i => ((frame[i]?).map fun b => m b.mode).getD 0

/-! Normal forms are not preserved -/

theorem stuckOpens : ∃ (θ : SigMap) (t : Expr), θ.Closed ∧ (∃ u, computeAt 9 t = .ok u ∧ u = t) ∧
    step (θ.act t) ≠ none := by
  refine ⟨{glob := fun _ => .lam .many .index (.univ 0) (.var 0)},.app (.global "f") (.univ 0),?_,?_,?_⟩
  · intro _ _; simp [up]
  · exact ⟨_,rfl,rfl⟩
  · simp [SigMap.act,step]

#print axioms stuckOpens
end UK3
