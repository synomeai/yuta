import research.K74

namespace Research.K75
open Yuta.K7 K70.Borrow

-- Church result in U1. Each handler may be skipped, so must be reusable.
def reply (A B : Term n) : Term n :=
  .pi .once .ghostReuse (.univ 1)
    (.pi .once .reuse (arrow (wk A) (.var 0))
      (.pi .once .reuse (arrow (wk (wk B)) (.var 1)) (.var 2)))

def inj (A B x : Term n) (left : Bool) : Term n :=
  .lam .once .ghostReuse (.univ 1)
    (.lam .once .reuse (arrow (wk A) (.var 0))
      (.lam .once .reuse (arrow (wk (wk B)) (.var 1))
        (.app (if left then .var 1 else .var 0) (wk (wk (wk x))))))
def fold (t R l r : Term n) := Term.app (.app (.app t R) l) r

-- A recovered owner vs two outstanding tickets. Distinct payload types.
def tickets : Term n := pair key key
def closeTy : Term n := reply key tickets
def ownerCtx := Ctx.bind .nil .linear key
def loanCtx := Ctx.bind .nil .linear tickets
def closeResult (ok : Bool) : Term 1 := inj key tickets (.var 0) ok

-- Symmetric payload fixture isolates shared linear capture.
def env := Ctx.bind (.bind .nil .linear key) .linear key
def choose (b : Bool) : Term 2 := inj key key (.var 1) b
def packOrder (swap : Bool) (x y : Term n) :=
  Term.pack tickets (if swap then y else x) (if swap then x else y)
def captures (swap : Bool) : Term 2 :=
  .lam .many .linear key (packOrder swap (.var 0) (.var 1))
def blocked (b : Bool) := fold (choose b) tickets (captures false) (captures true)
def delayed (swap : Bool) : Term 2 :=
  .lam .many .linear key (.lam .once .linear key (packOrder swap (.var 1) (.var 0)))
def factored (b : Bool) := Term.app
  (fold (choose b) (.pi .once .linear key tickets) (delayed false) (delayed true)) (.var 0)

def runChoice (b : Bool) (x y : Nat) :=
  (compile 20 env (factored b)).bind (run 20 [.atom y,.atom x])

theorem chooses (x y : Nat) :
    runChoice true x y = some (.pair (some (.atom x)) (some (.atom y))) ∧
    runChoice false x y = some (.pair (some (.atom y)) (some (.atom x))) := ⟨rfl,rfl⟩

-- K7 Leibniz transport, restricted to small families. X is reusable.
def eqTy (x y : Term n) : Term n :=
  .pi .many .reuse K74.Pure.predTy
    (arrow (.app (.var 0) (wk x)) (.app (.var 0) (wk y)))
def reflAt (x : Term n) :=
  Term.lam .many .reuse K74.Pure.predTy (K74.Pure.identity (.app (.var 0) (wk x)))
def points := Ctx.bind (.bind .nil .reuse key) .reuse key
def evidence := Ctx.bind points .reuse (eqTy (.var 1) (.var 0))
def symm : Term 3 :=
  .lam .many .reuse K74.Pure.predTy
    (.app (.app (.var 1) (.lam .many .reuse key
      (arrow (.app (.var 1) (.var 0)) (.app (.var 1) (.var 4)))))
      (K74.Pure.identity (.app (.var 0) (.var 3))))
def chain := Ctx.bind (.bind evidence .reuse key) .reuse (eqTy (.var 2) (.var 0))
def trans : Term 5 :=
  .lam .many .reuse K74.Pure.predTy
    (.lam .many .linear (.app (.var 0) (.var 5))
      (.app (.app (.var 2) (.var 1)) (.app (.app (.var 4) (.var 1)) (.var 0))))

-- A family returning U0 lives one universe higher than a small predicate.
def largeFamily : Term 3 := .lam .many .reuse key (.univ 0)
def largeHandler : Term 1 := .app (closeResult true) closeTy

-- Type-only evidence has no automatic erasure. A term used to choose live
-- output must travel through a live binder.
def selector := Ctx.bind (.bind (.bind .nil .reuse key) .reuse key) .ghostReuse K74.Pure.program
def leak : Term 3 := K74.Pure.exec (.var 0) (.var 2) (.var 1)

end Research.K75

namespace Research.K75
open Yuta.K7 K70.Borrow

-- Two different computational witnesses. The consumer controls their relevance.
def witness (m : Yuta.Mixed.Mode) (p : Term 1) : Term 1 :=
  .pack (.sigma .linear m key K74.Pure.program) (.var 0) p
def erasedSelect (p : Term 1) := compile 16 ownerCtx (witness .ghostReuse p)
theorem erasedSame :
    erasedSelect K74.Pure.direct = some (.pack (some (.var 0)) none) ∧
    erasedSelect K74.Pure.wrong = some (.pack (some (.var 0)) none) := ⟨rfl,rfl⟩

-- Equal treatment by erasure is not definitional equality of logical terms.
theorem distinct : ¬ Conv.Join (K74.Pure.direct (n := 0)) K74.Pure.wrong := by
  rintro ⟨t,l,r⟩
  have fixed (i : Fin 2) (u : Term 0) (h : Conv.Path (K74.Pure.fn (.var i)) u) :
      u = K74.Pure.fn (.var i) := by
    have s := h.steps
    clear h
    generalize e : K74.Pure.fn (.var i) = a at s
    induction s with
    | refl => rfl
    | cons p _ ih =>
      cases e
      cases p with
      | lam a b =>
        cases a with
        | pi x y =>
          cases x; cases y
          cases b with
          | lam c d =>
            cases c with
            | pi x y =>
              cases x; cases y; cases d
              exact ih rfl
  have e := (fixed 1 t l).symm.trans (fixed 0 t r)
  contradiction

end Research.K75

namespace Research.K75
open Yuta.K7 K70.Borrow

-- The handler arguments and both alternative payloads are erased; the tag is live.
def ignoreSlot (a r : Term n) := Term.pi .many .erased a (wk r)
def proofReply (b : Bool) : Term 1 :=
  .lam .once .ghostReuse (.univ 1)
    (.lam .once .reuse (ignoreSlot key (.var 0))
      (.lam .once .reuse (ignoreSlot tickets (.var 1))
        (.app (if b then .var 1 else .var 0) (.var 3))))

def erasedPayload (b : Bool) := compile 16
  (.bind .nil .erased (if b then key else tickets)) (proofReply b)

theorem keepChoice :
    erasedPayload true = some (.lam (.lam (.var 1))) ∧
    erasedPayload false = some (.lam (.lam (.var 0))) := ⟨rfl,rfl⟩

-- The erased input takes no runtime slot. Only the two live handlers remain.
def dispatch (b : Bool) (x y : Nat) : Option Value := do
  let tag ← erasedPayload b
  run 10 [.atom x,.atom y] (.app (.app tag (.var 0)) (.var 1))
theorem selectExit (x y : Nat) :
    dispatch true x y = some (.atom x) ∧ dispatch false x y = some (.atom y) := ⟨rfl,rfl⟩
end Research.K75
