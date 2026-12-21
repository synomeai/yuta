import Tests.K10
namespace Yuta.K10.Tests
open K7

def sameSwap := include_str "../Examples/SameSwap.yuta"
def transitive := include_str "../Examples/Composition.yuta"
def reflexive := include_str "../Examples/Reflexive.yuta"

def checked (s : String) := (verify s).toOption.isSome

def noLaw := "Spec Swap {
    fn swap(A: Type, linear x: A, linear y: A): (A, A);
}
Impl Direct : Spec.Swap {
    fn swap(a, b) { (b, a) }
}"
def keep (src : String) := src.replace "(b, a)" "(a, b)"
#guard outputs noLaw ["7","42"] "(42, 7)"
#guard outputs (keep noLaw) ["7","42"] "(7, 42)"
#guard outputs sameSwap ["7","42"] "(42, 7)"
#guard rejects (keep sameSwap) "refl did not establish"
#guard rejects (sameSwap.replace "(b, a)" "(a, a)") "linear"
#guard rejects (sameSwap.replace "(y, x)" "(x, x)") "invalid reference"
#guard rejects (sameSwap.replace "Impl.Direct" "Impl.Other") "unknown Impl"
#guard rejects (sameSwap.replace "fn exchanges {" "fn other {") "expected proof"
#guard rejects (sameSwap.replace "Eq(swap," "Eq(other,") "expected law"
#guard rejects (sameSwap.replace "refl" "trustMe")
#guard rejects ((sameSwap.splitOn "Proof").headD "")
#guard rejects (sameSwap.replace "Proof Correct" "Proof Direct") "duplicate Proof"
#guard rejects (sameSwap ++ "Proof Again : Impl.Direct { fn exchanges { refl } }")
#guard checked (sameSwap.replace "fn (x, y) { (y, x) }" "fn (p, q) { (q, p) }")

-- Changing the program and law together does not hard-code swap.
#guard outputs ((keep sameSwap).replace "(y, x)" "(x, y)") ["7","42"] "(7, 42)"
#guard checked transitive && checked reflexive
#guard rejects transitive "no runtime entry"
#guard rejects reflexive "no runtime entry"
#guard !checked (transitive.replace "g(f(x))" "f(g(x))")
#guard !checked (transitive.replace "g(f(x))" "x")
#guard !checked (reflexive.replace "h }" "P }")

def codeOf (s : String) := (build s).toOption.map (·.code)
def swapShape (s : String) := match codeOf s with
  | some (.lam (.lam (.pack (some (.var 0)) (some (.var 1))))) => true
  | _ => false
#guard swapShape noLaw && swapShape sameSwap

-- Use the same composition body as an implementation. K7's host supplies
-- closures (swap, then wrap) because the CLI accepts only first-order values.
def composeImpl := transitive.replace "Proof Transitive" "Impl Direct"
def composeRun := do
  let c ← codeOf composeImpl
  let flip := Value.closure (.split (.var 0) (.pack (some (.var 0)) (some (.var 1)))) []
  let wrap := Value.closure (.pack (some (.var 0)) (some (.var 1))) [.atom 9]
  let arg := Value.pair (some (.atom 1)) (some (.atom 2))
  K7.run 16 [flip,wrap,arg] (.app (.app (.app c (.var 0)) (.var 1)) (.var 2))
#guard match composeRun with
  | some (.pair (some (.pair (some (.atom 2)) (some (.atom 1)))) (some (.atom 9))) => true
  | _ => false
end Yuta.K10.Tests
