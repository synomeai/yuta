import K7

namespace Yuta.K7.Tests
open Mixed

-- Same abstract length carrier and family as research/K6.lean.
def len : Term n := .pi .many .linear (.univ 0) (.univ 0)
def family := Ctx.bind .nil .ghostReuse (.pi .many .ghostReuse len (.univ 0))
def package (b : Mode) : Term 1 := .sigma .reuse b len (.app (.var 1) (.var 0))
def fields (b : Mode) := Ctx.bind (.bind family .reuse len) b (.app (.var 1) (.var 0))
def make (b : Mode) : Term 3 := .pack (wk (wk (package b))) (.var 1) (.var 0)
def hidden (b : Mode) := Ctx.bind family .linear (package b)
def relay (b : Mode) : Term 2 :=
  .split (.var 0) (wk (wk (package b))) (rebuilt (wk (package b)))
def immediate (b : Mode) : Term 3 :=
  .split (make b) (wk (wk (wk (package b)))) (rebuilt (wk (wk (package b))))

example : checkType (fields .linear) (immediate .linear) =
    some (wk (wk (package .linear))) := rfl
example : Has (fields .linear) (make .linear) (wk (wk (package .linear))) :=
  splitBeta (Γ := fields .linear) (S := wk (wk (package .linear)))
    (x := .var 1) (y := .var 0) (M := wk (wk (wk (package .linear))))
    (r := rebuilt (wk (wk (package .linear)))) (sound rfl)

#guard (check 10 (hidden .linear) (relay .linear)).isSome
#guard (check 10 (hidden .erased) (relay .erased)).isSome
example : reduce 12 (immediate .linear) = make .linear := rfl
example : compile 10 (hidden .linear) (relay .linear) =
    some (.split (.var 0) (.pack (some (.var 1)) (some (.var 0)))) := rfl
example : compile 10 (hidden .erased) (relay .erased) =
    some (.split (.var 0) (.pack (some (.var 0)) none)) := rfl

theorem roundTrip (n h : Nat) :
    (compile 10 (fields .linear) (immediate .linear)).bind (run 8 [.atom h,.atom n]) =
      some (.pair (some (.atom n)) (some (.atom h))) := rfl
theorem erasedRoundTrip (n : Nat) :
    (compile 10 (fields .erased) (immediate .erased)).bind (run 8 [.atom n]) =
      some (.pair (some (.atom n)) none) := rfl

-- Nonconstant motive: the type of the payload is computed from the package itself.
def motive : Term 3 := .split (.var 0) (.univ 0) (.app (.var 4) (.var 1))
def payload : Term 2 := .split (.var 0) motive (.var 0)
#guard (infer (hidden .linear) payload).isNone
example : (check 12 (hidden .linear) payload).map Prod.fst =
    some (inst motive (.var 0)) := rfl
example : compile 12 (hidden .linear) payload = some (.split (.var 0) (.var 0)) := rfl
#guard (check 12 (hidden .erased) payload).isNone

-- A well-typed length-only projection would abandon the right.
def lose : Term 2 := .split (.var 0) len (.var 1)
#guard (infer (hidden .linear) lose).isSome
#guard (check 10 (hidden .linear) lose).isNone
#guard (check 10 (hidden .erased) lose).isNone

def alias (b : Mode) : Term 1 := .pack (.sigma b b len len) (.var 0) (.var 0)
#guard (infer (.bind .nil .linear len) (alias .linear)).isSome
#guard (check 10 (.bind .nil .linear len) (alias .linear)).isNone
#guard (check 10 (.bind .nil .erased len) (alias .erased)).isNone
#guard (check 10 (.bind .nil .reuse len) (alias .reuse)).isSome
#guard (check 10 (.bind .nil .linear len) (alias .reuse)).isNone

-- An erased right still rules out a reusable package or closure.
def capture (k : Calls) : Term 2 := .lam k .reuse len (.var 1)
#guard (check 10 (hidden .erased) (capture .many)).isNone
#guard (check 10 (hidden .erased) (capture .once)).isSome
#guard (check 10 (.bind family .reuse (package .erased)) (.var 0)).isNone
#guard (check 10 (.bind .nil .reuse (.sigma .reuse .reuse len len)) (.var 0)).isSome

def extra := Ctx.bind (fields .linear) .reuse len
def choose (i : Fin 4) : Term 4 :=
  .pack (wk (wk (wk (package .linear)))) (.var i) (.var 1)
#guard (check 10 extra (choose 2)).isSome
#guard (check 10 extra (choose 0)).isNone
def betaLength : Term 3 := .pack (wk (wk (package .linear)))
  (.app (.lam .once .reuse len (.var 0)) (.var 1)) (.var 0)
#guard (infer (fields .linear) betaLength).isNone
#guard (check 10 (fields .linear) betaLength).isSome
#guard (check 10 (fields .linear) (make .erased)).isNone

-- Split can return a closure, but only once if it captures a right.
def delayed (b : Mode) (k : Calls) : Term 2 :=
  .split (.var 0) (.pi k .reuse len (wk (wk (wk (package b)))))
    (.lam k .reuse len (wk (rebuilt (wk (package b)))))
#guard (check 12 (hidden .linear) (delayed .linear .once)).isSome
#guard (check 12 (hidden .linear) (delayed .linear .many)).isNone
#guard (check 12 (hidden .erased) (delayed .erased .once)).isSome
#guard (check 12 (hidden .erased) (delayed .erased .many)).isNone

def simple (b c : Mode) : Term 0 := .sigma b c len len
def swap (b c : Mode) : Term 1 :=
  .split (.var 0) (wk (wk (simple c b)))
    (.pack (wk (wk (wk (simple c b)))) (.var 0) (.var 1))
def input (b c : Mode) := Ctx.bind .nil .linear (simple b c)
theorem swapped (x y : Nat) :
    (compile 10 (input .linear .linear) (swap .linear .linear)).bind
      (run 8 [.pair (some (.atom x)) (some (.atom y))]) =
    some (.pair (some (.atom y)) (some (.atom x))) := rfl
example : compile 10 (input .erased .linear) (swap .erased .linear) =
    some (.split (.var 0) (.pack (some (.var 0)) none)) := rfl
example : compile 10 (input .erased .erased) (swap .erased .erased) =
    some (.split (.var 0) (.pack none none)) := rfl

-- Nested pairs and a live outer variable under two binders.
def nested : Term 0 := .sigma .linear .reuse (simple .linear .linear) len
def inner : Term 2 := .split (.var 0) (wk (wk (wk (simple .linear .linear))))
  (.pack (wk (wk (wk (wk (simple .linear .linear))))) (.var 1) (.var 0))
def keepOuter : Term 2 := .split (.var 0) (wk (wk (wk (simple .linear .linear))))
  (.pack (wk (wk (wk (wk (simple .linear .linear))))) (.var 0) (.var 3))
def outerCtx := Ctx.bind (.bind .nil .linear len) .linear (wk (simple .reuse .linear))
#guard (check 10 outerCtx keepOuter).isSome
example : (compile 10 outerCtx keepOuter).bind
    (run 8 [.pair (some (.atom 1)) (some (.atom 2)),.atom 3]) =
    some (.pair (some (.atom 2)) (some (.atom 3))) := rfl
def deep : Term 1 := .split (.var 0) (wk (wk (simple .linear .linear)))
    (ren (fun i => i.succ) inner)
#guard (check 10 (.bind .nil .linear nested) deep).isSome
#guard (check 10 (hidden .linear) (.split (.var 0) len (.var 0))).isNone
#guard (check 10 (hidden .linear) (.pack len (.var 0) (.var 0))).isNone
#guard (check 10 (.bind .nil .linear len) (.split (.var 0) len (.var 0))).isNone

end Yuta.K7.Tests
