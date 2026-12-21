import YutaB4
namespace Yuta.B4.Tests
open K11 K11.Composition K11.Interaction K11.H Triangle Deploy
def programs := [base,base.replace "send(A,b,send(A,a,x))" "b(a(x))"]
def tags : List Tag := [0,1,2]
def test (src : String) (n : Nat) : Bool := Id.run do
  let .ok obj := build (src ++ String.join ((List.range n).map layer)) | return false
  let .ok _ := verify obj n | return false
  return tags.all fun i => tags.all fun j =>
    let recorded := replay obj n (host (i,j)) none
    if i == j then recorded == some ([i],none)
    else recorded == some ((List.replicate (2^n) [i,j]).flatten,some none)
def results := programs.flatMap fun p => (List.range 7).map (test p)
#eval (results.length,results.count true)
#guard results.length == 14 && results.all id
end Yuta.B4.Tests
