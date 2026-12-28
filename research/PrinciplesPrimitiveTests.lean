import research.PrinciplesPrimitiveAction
import research.PrinciplesPrimitiveJudgment
import research.PrinciplesPrimitiveContext
import research.PrinciplesPrimitiveStep

namespace Yuta.Primitive
open UK2 UK3 M1.Total

/-- All three observations on the *same* pair of relations. -/
theorem invisible :
    Red ≠ Accelerate Red ∧
    (∀ x y, Path (Accelerate Red) x y ↔ Star x y) ∧
    (∀ x y, (Path (Accelerate Red) x y ∧ Stops (Accelerate Red) y) ↔ Normalizes x y) ∧
    (∀ x, Strong (Accelerate Red) x ↔ SN x) := by
  refine ⟨?_,fun _ _ => paths.trans basePath,fun _ _ => skipNF,fun _ => strong⟩
  intro e
  exact distinct.2.2 (e.symm ▸ distinct.2.1 : Red (wrap (wrap u)) u)

/-- The variable query for a genuine type can use a formed extension. -/
theorem formedTest {d : Param.Sig} {g : Ctx} {a b : Expr} {l : Nat}
    (f : Param.Formed d g) (j : Param.Types d g a (.univ l)) :
    Param.Formed d (.index a :: g) ∧
    (Join a b ↔ Param.Types d (.index a :: g) (.var 0) (lift 1 b)) :=
  ⟨.cons f j, conversion d g a b⟩

/-- The two-step alternative also preserves every previous typing derivation. -/
theorem skipPreserves {d : Param.Sig} {g : Ctx} {t A y : Expr}
    (ok : Param.Tidy d) (j : Param.Types d g t A) (e : Accelerate Red t y) :
    Param.Types d g y A :=
  Param.multiType ok j (basePath.mp (paths.mp (.more e .nil)))

#print axioms conversion
#print axioms section_iff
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
