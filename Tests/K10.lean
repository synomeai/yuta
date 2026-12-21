import K10
namespace Yuta.K10.Tests

def identitySrc := include_str "../Examples/Identity.yuta"
def swapSrc := include_str "../Examples/Swap.yuta"
def flipSrc := include_str "../Examples/Flip.yuta"

def outputs (s : String) (args : List String) (expected : String) : Bool :=
  match evaluate s args with
  | .ok result => result == expected
  | .error _ => false

def rejects (s : String) (msg : String := "") : Bool :=
  match build s with
  | .error reason => reason.contains msg
  | .ok _ => false

#guard outputs identitySrc ["0"] "0"
#guard outputs swapSrc ["12","37"] "(37, 12)"
#guard outputs flipSrc ["(23, 47)"] "(47, 23)"
#guard outputs (identitySrc.replace "id(x) { x }" "id(value) { value }") ["301"] "301"
#guard outputs "Spec S { fn f(A:Type,linear p:((A,A),A)): (A,(A,A)); }
 Impl Nested : Spec.S { fn f(z) { split z as (ab,c) { split ab as (a,b) { (c,(b,a)) } } } }"
 ["((10,20),30)"] "(30, (20, 10))"

-- These bodies have the declared result type. K7 must reject the use count.
def sameTy := "Spec S { fn f(A:Type,linear a:A,linear b:A): (A,A); }
 Impl D : Spec.S { fn f(x,y) { (x,x) } }"
#guard rejects sameTy "linear"
#guard rejects (sameTy.replace "(A,A)" "A" |>.replace "(x,x)" "x") "linear"
#guard rejects "Spec S { fn f(A:Type,linear p:(A,A)): ((A,A),(A,A)); }
 Impl D : Spec.S { fn f(p) { split p as (x,y) { (p,(x,y)) } } }" "linear"
#guard rejects (swapSrc.replace "(y, x)" "(x, y)") "ill-typed"
#guard rejects (flipSrc.replace "split p" "split z") "unknown name"
#guard rejects (identitySrc.replace "{ x }" "{ A }") "wrong kind"
#guard rejects (swapSrc.replace "Spec.Swap" "Spec.Other") "unknown Spec"
#guard rejects (swapSrc.replace "swap(x, y)" "other(x, y)") "expected implementation"
#guard rejects (swapSrc.replace "swap(x, y)" "swap(x, x)") "duplicate"
#guard rejects (swapSrc.replace "linear y" "linear x") "duplicate"
#guard rejects (swapSrc.replace "swap(x, y)" "swap(x)") "too few"
#guard rejects (identitySrc ++ "Proof Bogus {}")
#guard rejects (identitySrc.replace "fn id(" "fnid(")
#guard rejects (identitySrc.replace "linear x: A" "linear x: Unknown")
#guard rejects (identitySrc.replace "linear x: A" "linear x: x")
#guard rejects (identitySrc.replace "linear x: A" "linear x: (A,A)") "result type"
#guard rejects (identitySrc.replace "{ x }" "{ split x as (a,b) { a } }") "ill-typed"
#guard (evaluate identitySrc ["1oops"]).toOption.isNone
#guard (evaluate swapSrc ["1"]).toOption.isNone
#guard (evaluate flipSrc ["4"]).toOption.isNone
#guard (evaluate identitySrc ["(3,4)"]).toOption.isNone
end Yuta.K10.Tests
