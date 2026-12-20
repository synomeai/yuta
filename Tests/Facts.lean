import Tests.Architecture

/-! The same proposition can be supplied by a free assumption or by
    consuming a linear input. Only the former can cross a free boundary. -/
namespace Tests.Facts
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Axes Tests.Architecture

-- P : Prop, A : Type with value but no share guarantee.
def params (t : Expr) := arr ghost propositions (arr dataParam smallU t)
def abstractOver (e : Expr) := lam ghost propositions (lam dataParam smallU e)

-- Given consume : A ⊸ P, the result consume a has type P but still
-- depends on a. Passing it once is fine. Promoting it to a free fact
-- through a free parameter would also allow a consumer to discard or copy it.
def consume := arr token (.var 0) (.var 2)
def deriveTy := params (arr ghost consume (arr token (.var 1) (.var 3)))
def derive (b : Binder) := abstractOver (lam ghost consume (lam token (.var 1)
  (app (lam b (.var 3) (.var 0)) (app (.var 1) (.var 0)))))
#guard ok (check .proof (derive token) deriveTy)
#guard result (check .proof (derive ghost) deriveTy) == some .capture
#guard result (check .run (derive token) deriveTy) == some .phase

-- Match the first-field test in Architecture.smuggle with a second-field
-- test. Vary only the usage of the erased destination.
def storeTy2 (b : Binder) := arr ghost propositions (arr live natTy (arr token (.var 1)
  (sigma live b natTy (.var 3))))
def store2 (b : Binder) := lam ghost propositions (lam live natTy (lam token (.var 1)
  (pair (sigma live b natTy (.var 3)) (.var 1) (.var 0))))
#guard ok (check .run (store2 token) (storeTy2 token))
#guard result (check .run (store2 ghost) (storeTy2 ghost)) == some .capture

-- Open one package, repeat its fact, and move its permission exactly once.
-- In the unpack body the two fields are h at 1 and a at 0.
def package (i : Nat) := sigma ghost token (.var (i+1)) (.var (i+1))
def output (i : Nat) := sigma ghost lin (.var (i+1)) (package (i+1))
def repeatTy := params (arr lin (package 0) (output 1))
def repeatFact := abstractOver (lam lin (package 0) (unpack (.var 0)
  (pair (output 3) (.var 1) (pair (package 3) (.var 1) (.var 0)))))
#guard ok (check .run repeatFact repeatTy)
example : Typing.Closed .run repeatFact repeatTy := check_sound (depth := 32) (by rfl)

-- Dropping a while keeping h, or using a twice, fails at unpack.
def facts (i : Nat) := sigma ghost ghost (.var (i+1)) (.var (i+2))
def forget := abstractOver (lam lin (package 0) (unpack (.var 0)
  (pair (facts 3) (.var 1) (.var 1))))
#guard result (check .run forget (params (arr lin (package 0) (facts 1)))) == some .usage
def tickets (i : Nat) := sigma token token (.var i) (.var (i+1))
def double := abstractOver (lam lin (package 0) (unpack (.var 0)
  (pair (tickets 3) (.var 0) (.var 0))))
#guard result (check .run double (params (arr lin (package 0) (tickets 1)))) == some .usage
#guard result (formation (params (arr ghost (package 0) natTy))) == some .reuse

-- Even at the same proposition, a linear binder cannot be weakened.
def dropLinear := lam ghost propositions (lam token (.var 0) (lam live natTy (.var 0)))
def dropLinearTy := arr ghost propositions (arr token (.var 0) (arr live natTy natTy))
#guard result (check .run dropLinear dropLinearTy) == some .usage

end Tests.Facts
