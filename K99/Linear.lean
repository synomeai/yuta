import K7
namespace Yuta.K99.Linear
open K7 Mixed

def T : Term n := .pi .many .linear (.univ 0) (.univ 0)
def fn : Term n := .pi .once .linear T T
def fields : Term n := .sigma .linear .erased T T
def bundle : Term n := .sigma .linear .erased fn fn

-- Open the bundle once and apply both functions to the same input.
-- Body context after split (newest first): witness, implementation, input, bundle.
def distribute (u : Mode) : Term 0 :=
  .lam .once .linear bundle (.lam .once u T
    (.split (.var 1) fields
      (.pack fields (.app (.var 1) (.var 2)) (.app (.var 0) (.var 2)))))

theorem doubleInput :
    (checkType .nil (distribute .linear)).isSome = true ∧
    check 16 .nil (distribute .linear) = none := ⟨rfl,rfl⟩

def ident : Term n := .lam .once .linear T (.var 0)
def applied : Term 1 :=
  .app (.app (wk (distribute .reuse)) (.pack bundle ident ident)) (.var 0)
def input := Ctx.bind .nil .reuse T

theorem liveResult (a : Nat) :
    (compile 16 input applied).bind (run 20 [.atom a]) =
      some (.pair (some (.atom a)) none) := rfl

-- In reverse, two projections each invoke the same producer. Its fields
-- are both discardable here, isolating the cost of the producer itself.
def result (b : Mode) : Term n := .sigma .reuse b T T
def producer (b : Mode) : Term n := .pi .many .linear T (result b)
def projectFn (i : Fin 4) : Term 1 :=
  .lam .once .linear T (.split (.app (.var 1) (.var 0)) T (.var i))
def separate (u : Mode) (b : Mode := .reuse) : Term 0 :=
  .lam .once u (producer b) (.pack bundle (projectFn 1) (projectFn 0))

theorem doubleProducer :
    (checkType .nil (separate .linear)).isSome = true ∧
    check 16 .nil (separate .linear) = none ∧
    (compile 16 .nil (separate .reuse)).isSome = true := ⟨rfl,rfl,rfl⟩

-- An erased outer function cannot rescue a locally invalid live projection.
theorem hiddenProjection :
    (checkType .nil (separate .reuse .ghostReuse)).isSome = true ∧
    check 16 .nil (separate .reuse .ghostReuse) = none := ⟨rfl,rfl⟩

-- Even a single projection cannot discard an erased linear field.
def projectFirst (b : Mode) : Term 0 :=
  .lam .once .linear (.sigma .linear b T T) (.split (.var 0) T (.var 1))
theorem erasedIsNotFree :
    check 16 .nil (projectFirst .erased) = none ∧
    (compile 16 .nil (projectFirst .ghostReuse)).isSome = true := ⟨rfl,rfl⟩

end Yuta.K99.Linear
