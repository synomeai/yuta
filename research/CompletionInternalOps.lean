import research.InternalCompletion
namespace CompletionInternalOps
open YutaCore YutaUsage YutaCheck InternalCompletion

-- m. Type-valued relational composition. A R S x y z r s, with
-- r : R x y, s : S y z. Package the same hidden y with both witnesses.
def rel {n : Nat} (i x y : Fin n) : Term n := .app (.app (.var i) (.var x)) (.var y)
def result (mode : Mode) : Term 8 :=
  .sigma mode lin (.var 7) (.sigma lin lin (rel 7 5 0) (rel 7 1 4))
def composeBody (mode : Mode) (mid : Fin 8) : Term 8 :=
  .pack (result mode) (.var mid)
    (.pack (.sigma lin lin (rel 6 4 mid) (rel 6 mid.succ 3)) (.var 1) (.var 0))

-- Same telescope for the type and the lambda abstraction.
def close (asType : Bool) (body : Term 8) : Term 0 :=
  let bind : {n : Nat} → Mode → Term n → Term (n+1) → Term n :=
    fun m t u => if asType then .pi .once m t u else .lam .once m t u
  bind .index (.univ 0) (
  bind .index relation (
  bind .index (wk relation) (
  bind .index (.var 2) (
  bind .index (.var 3) (
  bind .index (.var 4) (
  bind lin (rel 4 2 1) (
  bind lin (rel 4 2 1) body)))))))

def test (mode : Mode) (mid : Fin 8) :=
  check 8 .nil (close false (composeBody mode mid)) (close true (result mode))
def composePlan : Plan 0 :=
  .lam .index (.lam .index (.lam .index (.lam .index (.lam .index (.lam .index
    (.lam lin (.lam lin (.pack .index lin .missing (.pack lin lin (.var 1) (.var 0))))))))))

theorem joined : Accepted .nil (close false (composeBody .index 3))
    (close true (result .index)) composePlan := sound (fuel := 8) (by rfl)
example : test .index 4 = .error (.rejected .mismatch) := by rfl
example : test lin 3 = .error (.rejected .binder) := by rfl

-- Composition of explicit linear evidence conversions A ⊸ B and B ⊸ C.
def arrow {n : Nat} (a b : Term n) : Term n := .pi .once lin a (wk b)
def transformer (asType : Bool) (body : Term 6) : Term 0 :=
  let bind : {n : Nat} → Mode → Term n → Term (n+1) → Term n :=
    fun m t u => if asType then .pi .once m t u else .lam .once m t u
  bind .index (.univ 0) (
  bind .index (.univ 0) (
  bind .index (.univ 0) (
  bind lin (arrow (.var 2) (.var 1)) (
  bind lin (arrow (.var 2) (.var 1)) (
  bind lin (.var 4) body)))))
def transfer := transformer false (.app (.var 1) (.app (.var 2) (.var 0)))
def transferPlan : Plan 0 :=
  .lam .index (.lam .index (.lam .index (.lam lin (.lam lin (.lam lin
    (.app lin (.var 1) (.app lin (.var 2) (.var 0))))))))
theorem transferred : Accepted .nil transfer (transformer true (.var 3)) transferPlan :=
  sound (fuel := 8) (by rfl)
end CompletionInternalOps
