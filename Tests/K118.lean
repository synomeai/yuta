import K11.Composition
namespace Yuta.K11.Composition.Tests
open Interaction

def repeatSrc := include_str "../Examples/Environment/Repeat.yuta"
def directSrc := base.replace "send(A,b,send(A,a,x))" "b(a(x))"
def omitted := base.replace "send(A,b,send(A,a,x))" "x"
def reversed := base.replace "send(A,b,send(A,a,x))" "a(b(x))"
def changed := base.replace "index" "ghost"

def status (s : String) (n : Nat) :=
  match build s with
  | .error _ => "source rejected"
  | .ok o => match verify o n with
    | .error e => e
    | .ok _ => "verified"

#guard status (base ++ repeatSrc) 1 == "verified"
#guard status (directSrc ++ repeatSrc) 1 == "verified"
#guard status (base ++ repeatSrc) 0 == "different requested depth"
#guard status (omitted ++ repeatSrc) 1 == "no local certificate"
#guard status (reversed ++ repeatSrc) 1 == "no local certificate"
#guard status (base ++ repeatSrc.replace "roundtrip(A,a,b,x)" "roundtrip(A,b,a,x)") 1 ==
  "no local certificate"
#guard status changed 0 == "different public signature"
#guard (build changed).toOption.map Object.codes == (build base).toOption.map Object.codes
#guard status (source 10) 10 == "verified"
#guard status (source 32) 32 == "verified"
#guard status (source 50) 50 == "insufficient certified depth"

-- A third implementation with an extra beta redex has the right sampled
-- output but no registered proof. Do not diagnose it as a false contract.
def extra := base.replace "send(A,b,send(A,a,x))"
  "send(A,b,send(A,lam many linear z:A. z,send(A,a,x)))"
#guard status extra 0 == "no local certificate"
#guard ((build extra).toOption.bind (trace 2)) == some [1,2]

-- The proof for one client layer is independent of the provider's name,
-- syntax and code length, and can be reused under a new implementation.
example {xs ys : List K7.Code} {n : Nat} (p : Valid xs n) (q : Valid ys n)
    (a b : Action) (v : K7.Value) (f : Nat) (ok : 5 + 5*(n+1) + max a.bound b.bound ≤ f) :
    exec f (entry layerBody :: xs) a b v = exec f (entry layerBody :: ys) a b v :=
  exchange (compose p) (compose q) a b v f ok

end Yuta.K11.Composition.Tests
