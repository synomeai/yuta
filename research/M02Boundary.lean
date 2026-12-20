import Yuta

/-! Replay with lake env lean research/M02Boundary.lean.
    Observations on M0.2, not the intended reduction rules. -/
namespace Research.M02
open Yuta Yuta.Expr Yuta.Check

def free : Binder := ⟨.exist, .unrestricted, {}⟩
def lin : Binder := ⟨.exist, .linear, {}⟩
def natTy := Expr.const "Nat"

def arrows : Nat → Expr
  | 0 => natTy
  | n+1 => pi .unrestricted free natTy (arrows n)

#eval formation (arrows 511)
#eval formation (arrows 512)
#eval formation (arrows 512) 513

-- λ z. (λ linear x. λ y. x) z    →    λ z. λ y. z
-- A reusable parameter z is being passed to a linear parameter x.
def body := lam free natTy (.var 1)
def before := lam free natTy (app (lam lin natTy body) (.var 0))
def after := lam free natTy (instantiate body (.var 0))
def contract (calls : Usage) := pi .unrestricted free natTy (pi calls free natTy natTy)

#guard after == lam free natTy (.lam free natTy (.var 1))
#eval check .run before (contract .linear)
#eval check .run after (contract .linear)
#eval check .run after (contract .unrestricted)
end Research.M02
