import K10.Pilot
namespace Yuta.K10.Pilot.Tests
open Routing

def ref := include_str "../Examples/Completion/Reference.yuta"
def raw := include_str "../Examples/Completion/Unproved.yuta"
def reader := include_str "../Examples/Completion/Reader.yuta"
def relation := include_str "../Examples/Completion/Move.yuta"

def runs (out : Except String String) (args : List String) (expected : String) :=
  (out >>= fun src => evaluate src args).toOption == some expected
def two := ["1","2"]
def three := ["1","2","3"]

#guard runs (implement ref) two "(2, 1)"
#guard (implement (ref.replace "(y, x)" "(x, x)")).toOption.isNone
#guard (implement raw).toOption.isNone
#guard runs (prove raw) two "(2, 1)"
#guard (prove (raw.replace "(b, a)" "(a, b)")).toOption.isNone
#guard (prove (raw.replace "Impl Direct : Spec.Swap" "Impl Direct : Spec.Other")).toOption.isNone
#guard (prove (raw ++ "Proof Fake : Impl.Direct { fn exchanges { refl } }")).toOption.isNone

#guard runs (inferSpec reader) two "(2, 1)"
#guard runs (inferSpec (reader.replace "(second, first)" "(first, second)")) two "(1, 2)"
#guard (inferSpec (reader.replace "(second, first)" "(first, first)")).toOption.isNone
#guard (inferSpec (reader.replace "second: A" "second: B")).toOption.isNone

#guard runs (move relation) three "(2, (3, 1))"
#guard runs (move relation) ["7","7","7"] "(7, (7, 7))"
#guard free [1,2,0] && free [2,0,1] && !free [1,0,2]
#guard (move "Spec S {fn f(A:Type,linear x:A):A; fn m:NoFixedPoint(f);}").toOption.isNone
#guard (move (relation.replace "(A, (A, A))" "(A, A)")).toOption.isNone

#guard runs (requireSpec ref reader >>= implement) two "(1, 2)"
#guard runs (requireSpec ref (reader.replace "(second, first)" "(first, second)") >>= implement)
  two "(2, 1)"
def cycle := "Impl C {fn f(A:Type,linear x:A,linear y:A,linear z:A){(y,(z,x))}}"
def reverseGoal := "Spec G {fn f(A:Type,linear a:A,linear b:A,linear c:A):(A,(A,A));
  fn reverse: Eq(f,fn(x,y,z){(z,(y,x))});}"
#guard runs (requireSpec reverseGoal cycle >>= implement) three "(1, (3, 2))"
#guard (requireSpec reverseGoal reader).toOption.isNone
#guard (requireSpec reverseGoal (cycle.replace "(y,(z,x))" "((y,z),x)")).toOption.isNone
#guard (requireSpec ref (reader.replace "(second, first)" "(first, first)")).toOption.isNone

example (alt : List Nat) (h : alt.length = 3) :
    route alt [1,2,0] = some [2,1,0] ↔ alt = [0,2,1] :=
  uniqueProvider (inv := [2,0,1]) rfl rfl alt h

end Yuta.K10.Pilot.Tests
