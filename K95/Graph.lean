import K95.Environment

namespace Yuta.K95.Graph
open K92 K92.Examples K93.Examples

-- A pure chain of layers. Each mentions its provider twice but invokes it
-- on only one path. The base toggles a bit. Public types are closed.
def service := arrow B
def layer := T.lam .many .linear B
  (.elim 0 false (.v 0) B [.app (.v 1) (bit false),.app (.v 1) (bit true)])
def adapter := T.lam .once .reuse service layer
def expand : Nat → T
  | 0 => neg
  | n+1 => plug [flag] [expand n] layer
def nest : Nat → T
  | 0 => neg
  | n+1 => .app adapter (nest n)

def compile (n : Nat) (g : Context) (t : T) : Result IR := do
  let info ← judge [flag] n g t
  let _ ← discharge g info.uses g.length
  equal [flag] n info.ty service
  return info.ir

structure Plan where
  root : IR
  layers : List IR

def flat (build : Nat → T) (d n : Nat) : Result Plan := do
  return ⟨← compile n [] (build d),[]⟩

-- Recheck each layer, even though this synthetic input repeats the same one.
def frames (d n : Nat) : Result Plan := do
  let root ← compile n [] neg
  let mut layers := []
  for i in [:d] do
    let b ← compile (n + i % 2) [⟨.reuse,service,false⟩] layer
    layers := b :: layers
  return ⟨root,layers.reverse⟩

def instantiate (n : Nat) (p : Plan) : Result Val := do
  let v ← run n [] p.root
  p.layers.foldlM (fun a ir => run n [a] ir) v

def test (n : Nat) (p : Plan) : Result Bool := do
  let v ← instantiate n p
  for x in [0,1] do
    let .tag y [] ← run n [v] (.app (.v 0) (.tag x [])) | throw .invalid
    if y != 1-x then return false
  return true

def nodes : Nat → IR → Nat
  | 0,_ => 0
  | n+1,b => match b with
    | .lam a | .capture _ a | .ghost a => 1 + nodes n a
    | .app f x => 1 + nodes n f + nodes n x
    | .cases _ a bs => 1 + nodes n a + (bs.map (fun x => nodes n x.2)).sum
    | .tag _ xs => 1 + (xs.map (nodes n)).sum
    | _ => 1

def size (p : Plan) := nodes 512 p.root + (p.layers.map (nodes 512)).sum
end Yuta.K95.Graph
