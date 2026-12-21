import K92

namespace Yuta.K92.Tests
open Examples

def accepts (t : T) (env := ds) : Bool :=
  match check env t with | .ok _ => true | _ => false
def fails (t : T) (err : Error) (env := ds) : Bool :=
  match check env t with | .error x => x == err | _ => false
def typeIs (t a : T) : Bool :=
  match check ds t with | .ok r => r.ty == a | _ => false
def bitOut (t : T) : Option Bool :=
  match execute ds t with
  | .ok (.tag 1 []) => some true
  | .ok (.tag 0 []) => some false
  | _ => none
def natOut : Nat → Val → Option Nat
  | _+1,.tag 0 [] => some 0
  | n+1,.tag 1 [x] => Nat.succ <$> natOut n x
  | _,_ => none
def result (t : T) := (execute ds t).toOption.bind (natOut 160)

#guard typeIs items listTy
#guard result (len items) == some 2
#guard result (len nil) == some 0
#guard typeIs (tailOption items) (.fam 2 [listTy] [])
#guard result (.elim 2 false (tailOption items) N [zero,len (.v 0)]) == some 1
#guard fails (cons zero nil) .mismatch
#guard fails (.mk 3 1 [B] [bit true,zero]) .mismatch
#guard fails (.elim 0 false (bit true) B [bit true]) .branch
#guard fails (.elim 0 false zero B [bit true,bit false]) .mismatch
#guard fails (.v 0) .scope
#guard fails (.mk 0 2 [] []) .scope
#guard fails (bit true) .scope [flag,{ctors := [{fields := [(.linear,.fam 1 [] [])]}]}]
#guard fails (bit true) .invalid (ds ++ [{ctors := [{fields := [(.linear,.u 0)]}]}])
#guard fails (bit true) .invalid (ds ++ [{indices := [B],ctors := [{}]}])
#guard fails (bit true) .mismatch (ds ++ [{indices := [B],ctors := [{kids := [[zero]],result := [bit true]}]}])

def proof := T.app (.app symmTrue (bit true)) (reflB (bit true))
#guard typeIs proof (eqB (bit true) (bit true))
#guard fails (.app (.app symmTrue (bit false)) (reflB (bit true))) .mismatch
#guard fails (.elim 4 false (reflB (bit true)) (eqB (.v 1) (bit true))
  [reflB (bit false)]) .mismatch
#guard (nf ds 80 proof).toOption == some (reflB (bit true))
#guard (nf ds 80 (len items)).toOption == some (num 2)
#guard (nf ds 80 (count 4)).toOption == some (num 4)
#guard (match check ds (count 5) 1 with | .error .budget => true | _ => false)

-- Subtree and result have the same type. A branch consuming both must fail.
def alias : T := .elim 1 true (num 2) N [zero,
  .app (.elim 1 true (.v 1) (.pi .once .linear N N)
    [.lam .once .linear N (.v 0),
     .lam .once .linear N (succ (.app (.v 1) (.v 0)))]) (.v 0)]
#guard fails alias .usage
#guard fails (.elim 1 true (num 2) N [zero,zero]) .usage
#guard fails (.lam .once .linear N (.elim 1 true zero N [.v 0,succ (.v 0)])) .capture
#guard fails (.lam .once .erased B (.elim 0 false (.v 0) B [bit true,bit false])) .usage
#guard fails (.lam .once .linear B (.elim 0 false (bit true) B [.v 0,bit true])) .usage
#guard accepts (.lam .once .reuse B (.elim 0 false (bit true) B [.v 0,bit true]))
#guard accepts (.lam .once .linear B (.elim 0 false (bit true) B [.v 0,.v 0]))
#guard fails (.lam .once .reuse listTy (.v 0)) .capture

#guard accepts program
#guard accepts (retry false)
#guard fails (retry true) .usage
#guard (match execute ds (attempt false true) with | .ok (.tag 0 []) => true | _ => false)
#guard (match execute ds (attempt false false) with | .ok (.tag 1 [.tag 0 []]) => true | _ => false)
#guard (match execute ds (attempt true false) with | .ok (.tag 0 []) => true | _ => false)

def verify (n : Nat) (flip start : Bool) : Bool :=
  let expected := if n % 2 == 0 then start else !start
  bitOut (executeFlip n start) == some expected &&
  bitOut (wpFlip n flip start) == some (if flip then !expected else expected)
#guard (List.range 13).all fun n => result (count n) == some n &&
  [false,true].all fun flip => [false,true].all fun start => verify n flip start

end Yuta.K92.Tests

namespace Yuta.K92.Tests
open Examples
#guard accepts (certify (wpFlip 3 false false))
#guard fails (certify (wpFlip 4 false false)) .mismatch
#guard (List.range 10).all fun n => result (twoPerStep n) == some (2*n)
#guard (List.range 7).all fun n => [false,true].all fun flip => [false,true].all fun start =>
  let q := certify (wpFlip n flip start)
  if ((start != (n % 2 == 1)) != flip) then accepts q else fails q .mismatch

-- Transport consumes the equality by a live case. Erasure is not
-- authorized simply because the only constructor is refl.
def move (b : Mixed.Mode) : T :=
  .lam .once b (eqB (bit true) (bit true))
    (.lam .once .linear B (.elim 4 false (.v 1) B [.v 0]))
#guard bitOut (.app (.app (move .linear) (reflB (bit true))) (bit false)) == some false
#guard fails (move .erased) .usage
def proofBox := T.sigma .erased (Mixed.Mode.linear) (eqB (bit true) (bit true)) N
#guard (match execute ds (.pack proofBox (reflB (bit true)) zero) with
  | .ok (.tag 0 [.empty,.tag 0 []]) => true | _ => false)
#guard fails (.lam .once .erased (eqB (bit true) (bit true))
  (.elim 1 true zero proofBox [.pack proofBox (.v 0) zero,.v 0])) .capture
#guard fails (.app program (.u 0)) .mismatch
#guard fails (.lam .many .linear B
  (.lam .many .linear B (.pack (.sigma .linear .linear B B) (.v 1) (.v 0)))) .capture
-- A child is visible for type formation but unavailable even as erased data.
def eraseChild : T :=
  .elim 1 true (num 1) (.sigma .erased .linear N N)
    [.pack (.sigma .erased .linear N N) zero zero,
     .split (.v 0) (.sigma .erased .linear N N)
      (.pack (.sigma .erased .linear N N) (.v 3) (.v 0))]
#guard fails eraseChild .usage

-- Explicit mode on a declared field. Bind an erased witness once,
-- pass it on, and retain only the Boolean payload.
def packet : Decl := {ctors := [{fields := [(.erased,N),(.linear,B)]}]}
def packetD := ds ++ [packet]
def packetTerm := T.mk 5 0 [] [num 2,bit true]
def repack := T.elim 5 false packetTerm (.fam 5 [] []) [.mk 5 0 [] [.v 1,.v 0]]
#guard (match execute packetD repack with
  | .ok (.tag 0 [.empty,.tag 1 []]) => true | _ => false)
#guard fails (.elim 5 false packetTerm B [.v 0]) .usage packetD
end Yuta.K92.Tests

namespace Yuta.K92.Tests
open Examples
-- The recursive result has a type computed from the child's index.
def vector : Decl := {params := [.u 0],indices := [N],ctors :=
  [{result := [zero]},
   {fields := [(.erased,N),(.linear,.v 1)],kids := [[.v 1]],result := [succ (.v 1)]}]}
def vectors := ds ++ [vector]
def emptyVec := T.mk 5 0 [B] []
def push (n x xs : T) := T.mk 5 1 [B] [n,x,xs]
def sample := push (num 1) (bit true) (push zero (bit false) emptyVec)
def rebuild := T.elim 5 true sample (.fam 5 [B] [.v 1])
  [emptyVec,push (.v 3) (.v 2) (.v 0)]
#guard accepts rebuild vectors
#guard fails (push zero (bit true) sample) .mismatch vectors
#guard (nf vectors 80 rebuild).toOption == some sample
#guard (match execute vectors rebuild with
  | .ok (.tag 1 [.empty,.tag 1 [],.tag 1 [.empty,.tag 0 [],.tag 0 []]]) => true
  | _ => false)
def binary : Decl := {ctors := [{fields := [(.linear,B)]},{kids := [[],[]]}]}
def tree := T.mk 5 1 [] [.mk 5 0 [] [bit true],.mk 5 0 [] [bit false]]
def joinBits := T.elim 5 true tree B [.v 0,.elim 0 false (.v 1) B [.v 0,.app neg (.v 0)]]
#guard (match execute (ds ++ [binary]) joinBits with | .ok (.tag 1 []) => true | _ => false)
#guard fails (.elim 5 true tree B [.v 0,.v 1]) .usage (ds ++ [binary])
end Yuta.K92.Tests
