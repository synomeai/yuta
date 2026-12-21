import K92
/- Terms for the separate K9.2 candidate. Lean builds syntax only.
   All indices in nested motives are relative to the extra scrutinee. -/
namespace Yuta.K10.SelfData
open K92 K92.Examples

def involution (wrong := false) : T :=
  .lam .many .linear B (.elim 0 false (.v 0)
    (eqB (.app neg (.app neg (.v 0))) (.v 0))
    [reflB (bit wrong),reflB (bit true)])

def collapse (x : T) : T := .elim 1 true x B [bit true,.v 0]
def inductionProof : T :=
  .lam .many .linear N (.elim 1 true (.v 0) (eqB (collapse (.v 0)) (bit true))
    [reflB (bit true),.v 0])

-- Exclusive resource with an absorbing invalid element.
def env := ds ++ [{ctors := [{},{},{}]}]
def Q := T.fam 5 [] []
def tag (i : Nat) := T.mk 5 i [] []
def casesQ (x : T) (m : T) (branch : T → T) : T :=
  .elim 5 false x m ([0,1,2].map fun i => branch (tag i))
def plus (x y : T) : T :=
  .elim 5 false x Q [y,.elim 5 false y Q [tag 1,tag 2,tag 2],tag 2]
def join : T := .lam .many .reuse Q (.lam .many .reuse Q (plus (.v 1) (.v 0)))
def sumQ (x y : T) := T.app (.app join x) y
def eqQ (x y : T) := T.fam 4 [Q,x] [y]
def reflQ (x : T) := T.mk 4 0 [Q,x] []
def unitProof : T := .lam .many .reuse Q
  (casesQ (.v 0) (eqQ (sumQ (tag 0) (.v 0)) (.v 0)) reflQ)
def comm (x y : T) := eqQ (sumQ x y) (sumQ y x)
def commProof : T := .lam .many .reuse Q (.lam .many .reuse Q
  (casesQ (.v 1) (comm (.v 0) (.v 1)) fun x =>
    casesQ (.v 0) (comm x (.v 0)) fun y => reflQ (sumQ x y)))
def assoc (x y z : T) := eqQ (sumQ (sumQ x y) z) (sumQ x (sumQ y z))
def assocProof : T := .lam .many .reuse Q (.lam .many .reuse Q (.lam .many .reuse Q
  (casesQ (.v 2) (assoc (.v 0) (.v 2) (.v 1)) fun x =>
    casesQ (.v 1) (assoc x (.v 0) (.v 1)) fun y =>
      casesQ (.v 0) (assoc x y (.v 0)) fun z => reflQ (sumQ (sumQ x y) z))))
end Yuta.K10.SelfData
