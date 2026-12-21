import K11.Environment
namespace Yuta.K11.Interaction
open K10

def base := include_str "../Examples/Environment/Calls.yuta"
def entry := include_str "../Examples/Environment/Run.yuta"
def layer (n : Nat) : String :=
  let prev := if n == 0 then "roundtrip" else s!"level{n}"
  let invoke := prev ++ "(A,a,b,"
  "Impl { fn level" ++ toString (n+1) ++ " : pi many index A:U0.
    pi many reuse a:pi many linear x:A. A. pi many reuse b:pi many linear x:A. A.
    pi many linear x:A. A = lam many index A:U0.
    lam many reuse a:pi many linear x:A. A. lam many reuse b:pi many linear x:A. A.
    lam many linear x:A. " ++ invoke ++ invoke ++ "x)); }\n"

def source (n : Nat) := base ++ String.join ((List.range n).map layer)

-- Each supplied operation prepends its tag to the actual returned value.
-- No changes to the VM or its evaluator.
def tag (i : Nat) : K7.Value :=
  .closure (.pack (some (.var 1)) (some (.var 0))) [.atom i]

def decode : Nat → K7.Value → Option (List Nat)
  | _, .atom 0 => some []
  | n+1, .pair (some (.atom i)) (some rest) => (i :: ·) <$> decode n rest
  | _,_ => none

def trace (fuel : Nat) (o : Object) : Option (List Nat) := do
  let f :: _ ← instantiate o | none
  let v ← K7.run 256 [f,tag 1,tag 2,.atom 0] (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 3))
  return (← decode fuel v).reverse

def expected (n : Nat) := (List.replicate (2^n) [1,2]).flatten

def test (n : Nat) : Bool := Id.run do
  let .ok o := Yuta.K11.build (source n) | return false
  return trace (2^(n+1)) o == some (expected n)

end Yuta.K11.Interaction
