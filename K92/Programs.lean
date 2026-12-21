import K92.Check
namespace Yuta.K92.Examples
open K7 Mixed

def flag : Decl := {ctors := [{},{}]}
def number : Decl := {ctors := [{},{kids := [[]]}]}
def optionD : Decl := {params := [.u 0], ctors := [{},{fields := [(.linear,.v 0)]}]}
def listD : Decl := {params := [.u 0], ctors := [{},{fields := [(.linear,.v 0)],kids := [[]]}]}
-- Parameters A and x : A, index y : A. refl returns the index x.
def equality : Decl := {params := [.u 0,.v 0],indices := [.v 1],ctors := [{result := [.v 0]}]}
def ds := [flag,number,optionD,listD,equality]
def B := T.fam 0 [] []
def N := T.fam 1 [] []
def bit (b : Bool) := T.mk 0 b.toNat [] []
def zero := T.mk 1 0 [] []
def succ (n : T) := T.mk 1 1 [] [n]
def num : Nat → T | 0 => zero | n+1 => succ (num n)
def neg := T.lam .many .linear B (.elim 0 false (.v 0) B [bit true,bit false])
def nil := T.mk 3 0 [B] []
def cons (x xs : T) := T.mk 3 1 [B] [x,xs]
def items := cons (bit true) (cons (bit false) nil)
def listTy := T.fam 3 [B] []
def tailOption (xs : T) := T.elim 3 false xs (.fam 2 [listTy] [])
  [.mk 2 0 [listTy] [],.elim 0 false (.v 1) (.fam 2 [listTy] [])
    [.mk 2 1 [listTy] [.v 0],.mk 2 1 [listTy] [.v 0]]]
def len (xs : T) := T.elim 3 true xs N
  [zero,.elim 0 false (.v 2) N [succ (.v 0),succ (.v 0)]]
def reflB (b : T) := T.mk 4 0 [B,b] []
def eqB (a b : T) := T.fam 4 [B,a] [b]
-- A proof inside the logical term language. Target depends on the index.
def symmTrue := T.lam .once .ghostReuse B
  (.lam .once .linear (eqB (bit true) (.v 0))
    (.elim 4 false (.v 0) (eqB (.v 1) (bit true)) [reflB (bit true)]))

-- X : U0, read : (Nat -o X) -o X, tick : X -o X, done : X.
-- Fold builds a once-only X -o X. Only tick can be captured repeatedly.
def readTy : T := .pi .many .linear (.pi .once .linear N (.v 1)) (.v 1)
def tickTy : T := .pi .many .linear (.v 1) (.v 2)
def programWith (step : T) : T :=
  .lam .once .ghostReuse (.u 0)
    (.lam .once .reuse readTy
      (.lam .once .reuse tickTy
        (.lam .once .linear (.v 2)
          (.app (.v 2) (.lam .once .linear N
            (.app (.elim 1 true (.v 0) (.pi .once .linear (.v 5) (.v 6))
              [.lam .once .linear (.v 4) (.v 0),step]) (.v 1)))))))
def program := programWith
  (.lam .once .linear (.v 6) (.app (.v 5) (.app (.v 1) (.v 0))))

def input (x : T) (n : Nat) :=
  T.lam .many .linear (.pi .once .linear N x) (.app (.v 0) (num n))
def interpret (x : T) (n : Nat) (tick done : T) :=
  T.app (.app (.app (.app program x) (input x n)) tick) done
def count (n : Nat) := interpret N n (.lam .many .linear N (succ (.v 0))) zero
def toggle (n : Nat) := interpret B n neg (bit false)
-- Predicate transformer of a bit flip. Given a postcondition on the
-- final bit, compute the required truth value at the initial bit.
def predicateTy := T.pi .once .linear B B
def preTick := T.lam .many .linear predicateTy
  (.lam .once .linear B (.app (.v 1) (.app neg (.v 0))))
def wp (n : Nat) (post : T) (start : Bool) :=
  T.app (interpret predicateTy n preTick post) (bit start)
end Yuta.K92.Examples

namespace Yuta.K92.Examples
def post (flip : Bool) := T.lam .once .linear B (if flip then .app neg (.v 0) else .v 0)
def wpFlip (n : Nat) (flip start : Bool) := wp n (post flip) start
def executeFlip (n : Nat) (start : Bool) := interpret B n neg (bit start)

-- Finite analogue of the K8.1 retry protocol. A linear bit stands for a
-- ticket. none means spent, some holds the ticket to use next.
def reply := T.fam 2 [B] []
def spent := T.mk 2 0 [B] []
def held (x : T) := T.mk 2 1 [B] [x]
def sendTy : T :=
  .pi .many .linear B (.pi .once .linear (.pi .once .linear reply (.v 2)) (.v 2))
def provider (x : T) (grant : Bool) : T :=
  .lam .many .linear B (.lam .once .linear (.pi .once .linear reply x)
    (.app (.v 0) (if grant then .elim 0 false (.v 1) reply [spent,spent]
      else held (.app neg (.v 1)))))
def retry (stale : Bool) : T :=
  .lam .once .ghostReuse (.u 0)
    (.lam .once .reuse sendTy
      (.lam .once .reuse (liftT [] 1 sendTy)
        (.lam .once .linear (.pi .once .linear reply (.v 3))
          (.lam .once .linear B
            (.app (.app (.v 3) (.v 0)) (.lam .once .linear reply
              (.elim 2 false (.v 0) (.v 6)
                [.app (.v 2) spent,
                 .app (.app (.v 4) (if stale then .v 2 else .v 0)) (.v 3)])))))))
def attempt (a b : Bool) :=
  T.app (.app (.app (.app (.app (retry false) reply)
    (provider reply a)) (provider reply b)) (.lam .once .linear reply (.v 0))) (bit false)
end Yuta.K92.Examples

namespace Yuta.K92.Examples
-- Accepting this closed application requires the *type checker* to reduce q.
def certify (q : T) : T :=
  .app (.lam .once .linear (eqB q (bit true)) (.v 0)) (reflB (bit true))
def doubleTick := T.lam .many .linear N (succ (succ (.v 0)))
def twoPerStep (n : Nat) := interpret N n doubleTick zero
end Yuta.K92.Examples
