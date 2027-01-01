import Yuta.Kernel_Primitive_Action
import Yuta.Kernel_Primitive_Judgment
import Tests.Primitive_Context
import Yuta.Kernel_Primitive_Step

namespace Yuta.Primitive
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total

/-- All three observations on the *same* pair of relations. -/
theorem invisible :
    Red ≠ Accelerate Red ∧
    (∀ x y, StepsOf (Accelerate Red) x y ↔ Star x y) ∧
    (∀ x y, (StepsOf (Accelerate Red) x y ∧ Stops (Accelerate Red) y) ↔ Normalizes x y) ∧
    (∀ x, Strong (Accelerate Red) x ↔ SN x) := by
  refine ⟨?_,fun _ _ => paths.trans reds_iff_star,fun _ _ => skipNF,fun _ => strong⟩
  intro e
  exact distinct.2.2 (e.symm ▸ distinct.2.1 : Red (wrap (wrap u)) u)

/-- The variable query for a genuine type can use a formed extension. -/
theorem formedTest {d : Yuta.Typing.Sig} {g : Ctx} {a b : Expr} {l : Nat}
    (f : Yuta.Typing.Formed d g) (j : Yuta.Typing.Types d g a (.univ l)) :
    Yuta.Typing.Formed d (.index a :: g) ∧
    (Join a b ↔ Yuta.Typing.Types d (.index a :: g) (.var 0) (lift 1 b)) :=
  ⟨.cons f j, conversion d g a b⟩

/-- The two-step alternative also preserves every previous typing derivation. -/
theorem skipPreserves {d : Yuta.Typing.Sig} {g : Ctx} {t A y : Expr}
    (ok : Yuta.Typing.Tidy d) (j : Yuta.Typing.Types d g t A) (e : Accelerate Red t y) :
    Yuta.Typing.Types d g y A :=
  Yuta.Typing.multiType ok j (reds_iff_star.mp (paths.mp (.one e)))

#print axioms conversion
#print axioms Yuta.Metatheory.ContextMap.single_iff
#print axioms faithful
#print axioms choices
#print axioms forced
#print axioms looseVar
#print axioms all_iff
#print axioms uniqueRepresentative
#print axioms aliases
#print axioms outcome
#print axioms distinct
#print axioms invisible
#print axioms skipJoin
#print axioms skipPreserves
#print axioms formedTest
end Yuta.Primitive
