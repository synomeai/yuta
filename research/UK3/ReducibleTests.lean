import research.UK3.Reducible

-- The theorem applies to real accepted programs, and the four usual sources
-- of non-termination are refused by the audited checker.
namespace UK3.ReducibleTests
open UK2 Expr YutaUsage

def rejects {α} (e : E α) (text : String) : Bool :=
  match e with | .error m => m.startsWith text | _ => false

-- Polymorphic identity at Type l, applied to itself one level down.
def idTy (l : Nat) := pi .many .index (.univ l) (pi .once lin (.var 0) (.var 1))
def idAt (l : Nat) := lam .many .index (.univ l) (lam .once lin (.var 0) (.var 0))
def request (l : Nat) : Request := {ctx := [], expected := idTy l}
def selfUse (l : Nat) := app (app (idAt (l+1)) (idTy l)) (idAt l)

#guard ((request 0).check {} (idAt 0)).isOk
#guard ((request 7).check {} (idAt 7)).isOk
#guard ((request 3).check {} (selfUse 3)).isOk
#guard functional (selfUse 3)

-- Type l is not a member of itself, and levels are not cumulative.
#guard rejects (Request.check {ctx := [], expected := .univ 0} {} (.univ 0)) "type mismatch"
#guard rejects (Request.check {ctx := [], expected := .univ 2} {} (.univ 0)) "type mismatch"
#guard rejects ((request 0).check {} (app (app (idAt 0) (idTy 0)) (idAt 0))) "type mismatch"

-- A small family cannot store a large type.
#guard rejects (declare {} "Box" ⟨[],[⟨[.stored ⟨.index,.univ 0⟩],[]⟩]⟩) "type mismatch"
-- A family cannot be indexed by a large type.
#guard rejects (declare {} "Ix" ⟨[.univ 0],[]⟩) "type mismatch"
-- A family cannot store functions out of itself, in either position.
#guard rejects (declare {} "D" ⟨[],[⟨[.stored ⟨lin,pi .once lin (.fam "D" []) (.fam "D" [])⟩],[]⟩]⟩) "unknown family"

-- No family can be eliminated into a universe: the motive must land in Type 0.
def boolEnv : E Env := declareData {} "B" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
def B := fam "B" []
def big := elim "B" [[],[]] (lam .many .index B (.univ 0)) [B,B] (intro "B" 0 [])
#guard rejects (do Request.check {ctx := [], expected := .univ 0} (← boolEnv) big) "type mismatch"
-- Pairs, however, can be eliminated into any universe.
def sig := sigma .index .index (.univ 0) (.univ 0)
def first := split (pack sig B B) (.univ 0) (.var 1)
def inType := pi .once lin first first
#guard (do Request.check {ctx := [], expected := .univ 0} (← boolEnv) inType : E Unit).isOk
#guard (norm 96 first).toOption == some B

-- The normalizer agrees on the accepted self application.
#guard (norm 20 (selfUse 3)).toOption == some (idAt 3)
end UK3.ReducibleTests
