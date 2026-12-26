import Yuta.Kernel.UK3.Linear
import research.kernel.UK3.Signature
import research.kernel.UK3.Resources
import research.kernel.Usage.Matrix

namespace UK3
open UK2
open YutaUsage (Mode Q D rank Fits)

namespace Fair
variable {J : Type} {r : J → Nat} {b b' : J → Q} {k k' : Q}
end Fair

variable {F : Uses → Uses}

-- Finite matrices include a column for every global as well as each local.
def matrix {n : Nat} (M : Nat → Fin n → D) (u : Uses) : Uses :=
  fun i => YutaUsage.total fun j => M i j * u j.val

theorem matrixLinear {n : Nat} (M : Nat → Fin n → D) : Linear (matrix M) where
  empty := by
    funext i
    simp only [matrix,zero,show ∀ a : D, a * 0 = 0 from fun a => by rw [YutaUsage.Rig.mc,YutaUsage.Rig.zm]]
    exact YutaUsage.totalZero _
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
end UK3
