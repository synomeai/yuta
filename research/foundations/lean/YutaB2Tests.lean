import YutaB2

namespace Yuta.B2.Tests
open K10 K10.Z K11 K11.Guarantee K11.Interaction

def alternative (body : String) :=
  base.replace "send(A,b,send(A,a,x))" body

def probe (body : String) : Bool := Id.run do
  let .ok [d,e] := Z.parse.run base | return false
  let .ok [_,r] := Z.parse.run (alternative body) | return false
  let .ok root := K11.add ⟨empty,[]⟩ d | return false
  let .ok (old,fresh) := alternatives root e r [] | return false
  let .ok built := K11.build (alternative body) | return false
  return (admit old).isSome && fresh.codes == built.codes &&
    (admit fresh).isSome == (body != "x") &&
    trace 256 old == some [1,2] && trace 256 fresh == some (if body == "x" then [] else [1,2])

def deep (body : String) (n : Nat) : Bool := Id.run do
  let .ok [d,e] := Z.parse.run base | return false
  let .ok [_,r] := Z.parse.run (alternative body) | return false
  let extra := String.join ((List.range n).map layer)
  let .ok ds := Z.parse.run extra | return false
  let .ok root := K11.add ⟨empty,[]⟩ d | return false
  let .ok (old,fresh) := alternatives root e r ds | return false
  let .ok built := K11.build (alternative body ++ extra) | return false
  return fresh.codes == built.codes && trace 256 old == some (expected n) &&
    trace 256 fresh == some (if body == "x" then [] else expected n)

def bodies := ["b(a(x))","x"]
#eval bodies.map probe
#eval bodies.map fun b => (List.range 6).map fun n => deep b (n+1)
#guard bodies.all probe
#guard bodies.all fun b => (List.range 6).all fun n => deep b (n+1)

open Boundaries
def one (o b c : Mode) (r : Bool) : Bool :=
  let f := duplicate o b c r
  let x : Term 0 := idFn
  let localOK := match (norm <$> inferWith norm .nil f) with
    | some (.pi _ m a _) => contracts f && contracts x &&
        (norm <$> inferWith norm .nil x) == some (norm a) &&
        (scan .nil f).isSome && (Local.supply m x).isSome
    | _ => false
  localOK == (check (.app f x)).isSome && localOK == Boundaries.expected o b c
#guard grid.all fun (o,b,c) => [false,true].all (one o b c)
#guard (check onlyType).isNone && (check (link idx byOtherType onlyType)).isSome
#guard (check (link shared reveal onlyType)).isNone
end Yuta.B2.Tests
