import K2

namespace Yuta.K2.Tests
open Mixed K1

-- A : Type, x : A, y : A. Type lookup crosses the intervening binders.
def types : Ctx 1 := .bind .nil .ghostReuse (.univ 0)
def args : Ctx 2 := .bind types .linear (.var 0)
def more : Ctx 3 := .bind args .reuse (.var 1)
example : lookup more 0 = .var 2 := rfl
example : lookup more 1 = .var 2 := rfl
example : lookup more 2 = .univ 0 := rfl

-- Substitute a free x for the outer variable. The inner variable remains
-- bound and the inserted x must not be captured by the lambda.
example : inst (.lam .many .linear (.var 0) (.app (.var 1) (.var 0))) (.var (0 : Fin 1)) =
    .lam .many .linear (.var 0) (.app (.var 1) (.var 0)) := rfl

-- Π A : Type. Π x : A. A and its identity body.
def idTy : Term 0 := .pi .many .ghostReuse (.univ 0) (.pi .many .linear (.var 0) (.var 1))
def poly : Term 0 := .lam .many .ghostReuse (.univ 0) (.lam .many .linear (.var 0) (.var 0))
example (A : Term 0) : Step (.app poly A) (.lam .many .linear A (.var 0)) := .beta
example (x A : Term n) : Step (.app (.lam .many .linear A (.var 0)) x) x := .beta
example (A : Term n) : Step (.pi .many .linear A (.app (.lam .many .linear (wk A) (.var 0)) (.var 0)))
    (.pi .many .linear A (.var 0)) := .bodyPi .beta

-- Renaming preserves types and modes but adding a required slot violates
-- the lower bound, even with no variables on the source side.
example : Preserves types args Fin.succ := weaken _ _ _
example : ¬ Admissible types args Fin.succ := by
  intro h
  have bad := ((endpoints _).mp h.safe).1 0 0
  contradiction

example : Admissible args more Fin.succ := by
  refine ⟨weaken _ _ _,(endpoints _).mpr ?_⟩
  constructor <;> intro i c <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

-- Same type and mode on both sides do not authorize contraction.
def two (b : Mode) : Ctx 2 := .bind (.bind .nil b (.univ 0)) b (.univ 0)
def one (b : Mode) : Ctx 1 := .bind .nil b (.univ 0)
def merge : Ren 2 1 := fun _ => 0
theorem same (b : Mode) : Preserves (two b) (one b) merge := by
  constructor <;> intro i <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

example : ¬ Admissible (two .erased) (one .erased) merge := by
  intro h
  have bad := ((endpoints _).mp h.safe).2 0 0
  contradiction

theorem reuse : Admissible (two .ghostReuse) (one .ghostReuse) merge := by
  refine ⟨same _,(endpoints _).mpr ?_⟩
  constructor <;> intro i c <;>
    rcases (show i = 0 by omega) with rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

example : Admissible (.bind (two .ghostReuse) .linear (.var 1))
    (.bind (one .ghostReuse) .linear (.var 0)) (up merge) :=
  reuse.lifted .linear (.var 1)

def checkMerge (b : Mode) := checkBounds (modes (two b)) (modes (one b)) (matrix merge)
#guard !checkMerge .linear
#guard !checkMerge .erased
#guard checkMerge .reuse
#guard checkMerge .ghostReuse
#guard checkBounds (modes .nil) (modes .nil) eye

end Yuta.K2.Tests
