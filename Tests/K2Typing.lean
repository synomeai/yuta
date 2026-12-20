import Tests.K2

namespace Yuta.K2.Tests

theorem polyChecked : Checked .nil poly idTy := checkType_exact.mp (by decide)
example : checkType .nil idTy = some (.univ 1) := by decide
example (i : Nat) : ¬ Has Γ (.univ i) (.univ i) := by
  intro h
  have e := unique h .univ
  cases e

-- A closed type in Type 1 cannot be passed to an identity expecting Type 0.
#guard checkType .nil (.app poly (.univ 0)) == none
#guard checkType .nil (.app (.univ 0) (.univ 0)) == none
def badCtx : Ctx 1 := .bind .nil .linear (.app (.univ 0) (.univ 0))
example : ¬ WF badCtx := by rw [← formed_exact]; decide
#guard checkType badCtx (.var 0) == none
#guard checkType badCtx (.univ 0) == none

-- 'A' is a type, 'x' is a term of that type. x is not itself a type.
#guard checkType args (.lam .many .linear (.var 0) (.var 0)) == none
#guard checkType args (.pi .many .linear (.var 1) (.var 0)) == none

def polyIn (n : Nat) : Term n :=
  .lam .many .ghostReuse (.univ 0) (.lam .many .linear (.var 0) (.var 0))
example : checkType args (.app (polyIn 2) (.var 1)) =
    some (.pi .many .linear (.var 1) (.var 2)) := by decide
example : checkType args (.app (.app (polyIn 2) (.var 1)) (.var 0)) =
    some (.var 1) := by decide

-- F : Π X : Type 0. Type 0, f : Π X : Type 0. F X, A : Type 0.
def withFamily : Ctx 1 :=
  .bind .nil .ghostReuse (.pi .many .ghostReuse (.univ 0) (.univ 0))
def withFunction : Ctx 2 :=
  .bind withFamily .linear (.pi .many .ghostReuse (.univ 0) (.app (.var 1) (.var 0)))
def withType : Ctx 3 := .bind withFunction .ghostReuse (.univ 0)
def atType : Term 3 := .app (.var 1) (.var 0)
def familyAt (x : Term 3) : Term 3 := .app (.var 2) x

example : Checked withType atType (familyAt (.var 0)) := checkType_exact.mp (by decide)
example : checkType withType atType ≠ some (familyAt (.var 1)) := by decide
def redex : Term 3 := .app (.lam .many .ghostReuse (.univ 0) (.var 0)) (.var 0)

-- Head beta preserves the exact type. Stepping in a dependent argument
-- instead changes the syntactic index. K2d must recover conversion here.
example : Has withType redex (.univ 0) :=
  sound (by decide)
example : Has withType (.var 0) (.univ 0) :=
  beta (k := .many) (body := .var 0) (b := .ghostReuse) (A := .univ 0) (x := .var 0)
    (sound (by decide))

theorem needsConversion :
    Checked withType (.app (.var 1) redex) (familyAt redex) ∧
    Step (.app (.var 1) redex) atType ∧
    Step (familyAt redex) (familyAt (.var 0)) ∧
    ¬ Checked withType atType (familyAt redex) := by
  refine ⟨checkType_exact.mp (by decide),.arg .beta,.arg .beta,?_⟩
  rw [← checkType_exact]; decide

-- The shape checker alone intentionally accepts an unused linear binder.
example : checkType .nil (.lam .many .linear (.univ 0) (.univ 0)) =
    some (.pi .many .linear (.univ 0) (.univ 1)) := by decide

end Yuta.K2.Tests
