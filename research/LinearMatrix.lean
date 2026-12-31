import Yuta.Kernel.Linear
import research.EliminationPreservation
import research.ResourcePlans
import research.UsageMatrix

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Mode Q D rank Fits)

variable {F : Uses → Uses}

-- Finite matrices include a column for every global as well as each local.
def matrix {n : Nat} (M : Nat → Fin n → D) (u : Uses) : Uses :=
  fun i => YutaUsage.total fun j => M i j * u j.val

theorem matrixLinear {n : Nat} (M : Nat → Fin n → D) : Linear (matrix M) where
  add := by
    intro u v; funext i
    simp only [matrix,plus,YutaUsage.Rig.dist]
    exact YutaUsage.totalPlus _ _
  scale := by
    intro a u; funext i
    unfold times matrix
    rw [← YutaUsage.factor]
    exact congrArg YutaUsage.total (funext fun j => by rw [← YutaUsage.Rig.ma,YutaUsage.Rig.mc (M i j),YutaUsage.Rig.ma])
  arms := by
    intro J ms b k h i c
    suffices ∀ (l : Nat) (j : Fin l → Nat) (w : Fin l → D),
        Fair (fun a => descentCost (ms a) c)
          (fun a => (YutaUsage.total fun x => w x * b a (j x)).get c)
          ((YutaUsage.total fun x => w x * k (j x)).get c) from this n Fin.val (M i)
    intro l
    induction l with
    | zero => intros; exact .zero
    | succ l ih =>
      intro j w
      exact ((h (j 0) c).scale ((w 0).get c)).add (ih (j ∘ Fin.succ) (w ∘ Fin.succ))
#print axioms matrixLinear
/-- A map discarding every demand is a matrix with no source columns.
This says nothing about the lower bounds of a particular context. -/
theorem zeroLinear : Linear (fun _ => zero) :=
  matrixLinear (n := 0) (fun _ => Fin.elim0)

end Yuta.Metatheory
