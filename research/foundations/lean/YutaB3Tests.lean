import YutaB3

namespace Yuta.B3.Tests
open K11 K11.Composition K11.Interaction
def impls := [base,base.replace "send(A,b,send(A,a,x))" "b(a(x))"]
def tags := [1,2,3]
def trials (src : String) (n : Nat) : Bool := Id.run do
  let .ok obj := build (src ++ String.join ((List.range n).map layer)) | return false
  let .ok _ := verify obj n | return false
  return tags.all fun a => tags.all fun b =>
    let size := 2^(n+1)
    let out := exec (7+5*n) obj.codes (stamping a) (stamping b) (.atom 0)
    let tr := (out.bind (decode size)).map List.reverse
    tr == some (List.replicate (2^n) [a,b]).flatten &&
      (tr == some (expected n)) == (a == 1 && b == 2) &&
      (if n == 0 then (tr == some [1,2] || tr == some [2,1]) ==
        ((a == 1 && b == 2) || (a == 2 && b == 1)) else true)
def results := impls.flatMap fun src => (List.range 7).map (trials src)
#eval (results.length,results.count true)
#guard results.length == 14 && results.all id
end Yuta.B3.Tests
