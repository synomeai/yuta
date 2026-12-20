import K2

-- This file deliberately imports only the production candidate, not a
-- resource model. Every witness below is an object-language K2 term.
namespace Research.K6.Library
open Yuta.K2 Yuta.K2.Conv Yuta.Mixed

def cont (u : Mode) (P Q R : Term n) : Term n :=
  .pi .once u P (.pi .once u (wk Q) (wk (wk R)))

def tensor (u : Mode) (P Q : Term n) : Term n :=
  .pi .once .ghostReuse (.univ 0)
    (.pi .once .linear (cont u (wk P) (wk Q) (.var 0)) (.var 1))

def allTy (t : Term (n+1)) : Term n := .pi .many .ghostReuse (.univ 0) t
def absTy (t : Term (n+1)) : Term n := .lam .many .ghostReuse (.univ 0) t

-- ∀ P Q. P ⊗ Q ⊸ Q ⊗ P
def commuteTy (u : Mode) : Term 0 :=
  allTy (allTy (.pi .once .linear (tensor u (.var 1) (.var 0))
    (tensor u (.var 1) (.var 2))))

def commute (u : Mode) : Term 0 :=
  absTy (absTy (.lam .once .linear (tensor u (.var 1) (.var 0))
    (.lam .once .ghostReuse (.univ 0)
      (.lam .once .linear (cont u (.var 2) (.var 3) (.var 0))
        (.app (.app (.var 2) (.var 1))
          (.lam .once u (.var 4) (.lam .once u (.var 4)
            (.app (.app (.var 2) (.var 0)) (.var 1)))))))))

-- ∀ P Q F. (P ⊸ Q) ⊸ (P ⊗ F) ⊸ (Q ⊗ F)
def frameTy (u : Mode) : Term 0 :=
  allTy (allTy (allTy (.pi .once u (.pi .once u (.var 2) (.var 2))
    (.pi .once .linear (tensor u (.var 3) (.var 1))
      (tensor u (.var 3) (.var 2))))))

def frame (u : Mode) : Term 0 :=
  absTy (absTy (absTy (.lam .once u (.pi .once u (.var 2) (.var 2))
    (.lam .once .linear (tensor u (.var 3) (.var 1))
      (.lam .once .ghostReuse (.univ 0)
        (.lam .once .linear (cont u (.var 4) (.var 3) (.var 0))
          (.app (.app (.var 2) (.var 1))
            (.lam .once u (.var 6) (.lam .once u (.var 5)
              (.app (.app (.var 2) (.app (.var 5) (.var 1))) (.var 0)))))))))))

-- Bad rule: use one P to fill both positions.
def duplicate (u : Mode) : Term 0 :=
  absTy (.lam .once u (.var 0) (.lam .once .ghostReuse (.univ 0)
    (.lam .once .linear (cont u (.var 2) (.var 2) (.var 0))
      (.app (.app (.var 0) (.var 2)) (.var 2)))))

def proves (t A : Term 0) := (verify 18 .nil t A).isSome
#guard proves (commute .linear) (commuteTy .linear)
#guard proves (commute .erased) (commuteTy .erased)
#guard proves (frame .linear) (frameTy .linear)
#guard proves (frame .erased) (frameTy .erased)
#guard (Conv.infer 18 .nil (duplicate .linear)).isSome
#guard (Conv.check 18 .nil (duplicate .linear)).isNone
#guard (Conv.check 18 .nil (duplicate .erased)).isNone

-- Abstract index carrier and Own : Index → Type₀.
def index : Term n := .pi .many .linear (.univ 0) (.univ 0)
def own := Ctx.bind .nil .ghostReuse (.pi .many .ghostReuse index (.univ 0))
def addresses := Ctx.bind (.bind (.bind own .reuse index) .reuse index) .reuse index
def atIndex (i : Fin 4) : Term 4 := .app (.var 3) (.var i)

def specialize (u : Mode) : Term 4 :=
  .app (.app (.app (ren Fin.elim0 (frame u)) (atIndex 2)) (atIndex 1)) (atIndex 0)
def contract (u : Mode) : Term 4 :=
  .pi .once u (.pi .once u (atIndex 2) (wk (atIndex 1)))
    (.pi .once .linear (wk (tensor u (atIndex 2) (atIndex 0)))
      (wk (wk (tensor u (atIndex 1) (atIndex 0)))))

#guard (verify 18 addresses (specialize .linear) (contract .linear)).isSome
#guard (verify 18 addresses (specialize .erased) (contract .erased)).isSome

-- A reusable mint : Π p. Own p can produce two separate terms of the
-- same indexed type. Linearity of the consumer cannot validate issuance.
def issuer := Ctx.bind (.bind own .reuse index) .reuse
  (.pi .many .ghostReuse index (.app (.var 2) (.var 0)))
def claim : Term 3 := .app (.var 2) (.var 1)
def mintedTwice : Term 3 :=
  .lam .once .ghostReuse (.univ 0)
    (.lam .once .linear (cont .linear (wk claim) (wk claim) (.var 0))
      (.app (.app (.var 0) (.app (.var 2) (.var 3))) (.app (.var 2) (.var 3))))

#guard (verify 18 issuer mintedTwice (tensor .linear claim claim)).isSome

theorem checked {t A : Term 0} (ok : proves t A = true) :
    ∃ B p, Accepted .nil t B p ∧ Join A B := by
  unfold proves at ok
  cases h : verify 18 .nil t A with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨_,B,a,j⟩ := verifySound h
    exact ⟨B,p,a,j⟩

end Research.K6.Library
