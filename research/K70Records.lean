import research.K70Borrow

namespace Research.K70.Records
open Yuta.K7 Borrow

-- Editing a field must thread the untouched linear field through.
def ab : Term 2 := pair (.var 1) (.var 0)
def fields := Ctx.bind (.bind types .reuse (arrow (.var 1) (.var 1))) .linear (wk ab)
def edit : Term 4 :=
  .split (.var 0) (wk (wk (wk ab)))
    (.pack (wk (wk (wk (wk ab)))) (.app (.var 3) (.var 1)) (.var 0))

-- Operational test fixture: a provider returns a new atom.
theorem preserveOther (x y z : Nat) :
    (compile 16 fields edit).bind
      (run 12 [.pair (some (.atom x)) (some (.atom y)),.closure (.var 1) [.atom z]]) =
      some (.pair (some (.atom z)) (some (.atom y))) := rfl

-- B : Len → Type, resize : Π n m. B n ⊸ B m, p : Σ n. B n, new : Len
def buffer : Term 1 := .sigma .reuse .linear key (.app (.var 1) (.var 0))
def resize : Term 1 :=
  .pi .many .reuse key (.pi .once .reuse key
    (.pi .once .linear (.app (.var 2) (.var 1)) (.app (.var 3) (.var 1))))
def scope := Ctx.bind (.bind (.bind family .reuse resize) .linear (wk buffer)) .reuse key
def change (repair : Bool) : Term 4 :=
  let bytes := if repair then
    Term.app (.app (.app (.var 4) (.var 1)) (.var 2)) (.var 0) else .var 0
  .split (.var 1) (wk (wk (wk (wk buffer))))
    (.pack (wk (wk (wk (wk (wk buffer))))) (.var 2) bytes)

#guard (check 16 scope (change false)).isNone
#guard (compile 16 scope (change true)).isSome

-- The specification B alone says nothing about element preservation.
end Research.K70.Records
