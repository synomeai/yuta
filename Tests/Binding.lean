import Yuta

namespace Tests.Binding
open Yuta Yuta.Expr

private def ghost : Binder := ⟨.erase, .unrestricted, {}⟩
private def lin : Binder := ⟨.exist, .linear, {}⟩
private def natTy := Expr.const "Nat"
private def familyTy := pi .unrestricted ghost natTy (.sort (.type 0))

-- Under F and n, x : F(n). Inside the codomain of the final Pi,
-- the same F and n are one slot further away.
private def signatureBody :=
  pi .unrestricted ghost natTy
    (pi .unrestricted lin (.app (.var 1) (.var 0)) (.app (.var 2) (.var 1)))

#guard inScope 0 (pi .unrestricted ghost familyTy signatureBody)
#guard !inScope 0 signatureBody
#guard instantiate signatureBody (.const "Buffer") ==
  pi .unrestricted ghost natTy
    (pi .unrestricted lin (.app (.const "Buffer") (.var 0))
      (.app (.const "Buffer") (.var 1)))

-- Substituting outer y in (λ y. x) must not yield (λ y. y).
private def openLam := lam lin natTy (.var 1)
#guard instantiate openLam (.var 0) == lam lin natTy (.var 1)
#guard instantiate openLam (.var 0) != lam lin natTy (.var 0)

-- The domain and let RHS do not bind their own variables.
#guard !inScope 0 (pi .linear ghost (.var 0) (.var 0))
#guard !inScope 0 (lam lin (.var 0) (.var 0))
#guard !inScope 0 (letE ghost (.var 0) (.var 0))
#guard instantiate (letE ghost (.var 0) (.app (.var 1) (.var 0))) (.const "f") ==
  letE ghost (.const "f") (.app (.const "f") (.var 0))

-- A replacement carrying a free variable crosses two binders of different phases.
#guard instantiate (lam lin natTy (letE ghost (.var 0) (.var 2)))
    (.app (.const "g") (.var 0)) ==
  lam lin natTy (letE ghost (.var 0) (.app (.const "g") (.var 2)))
#guard instantiate (.var 2) natTy == .var 1
#guard inScope 0 (lam lin natTy (.app (.var 0) (.var 0))) -- syntax alone, not usage

end Tests.Binding
