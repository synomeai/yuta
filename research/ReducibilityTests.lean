import Yuta.Kernel.Reducible
import research.TypedReduction

-- Accepted programs with nested universes, and the four usual sources
-- of non-termination, which the audited checker refuses.
namespace Yuta.Metatheory.ReducibleTests
open Yuta.Term Expr YutaUsage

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

-- A family can be eliminated into any universe: the motive's codomain names it.
def boolEnv : E Env := declareData {} "B" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
def B := fam "B" []
def big := elim "B" [[],[]] (lam .many .index B (.univ 0)) [B,B] (intro "B" 0 [])
#guard (do Request.check {ctx := [], expected := .univ 0} (← boolEnv) big : E Unit).isOk
-- So can pairs.
def sig := sigma .index .index (.univ 0) (.univ 0)
def first := split (pack sig B B) (.univ 0) (.var 1)
def inType := pi .once lin first first
#guard (do Request.check {ctx := [], expected := .univ 0} (← boolEnv) inType : E Unit).isOk
#guard (compute first).toOption == some B

-- The normalizer agrees on the accepted self application.
#guard (computeAt 20 (selfUse 3)).toOption == some (idAt 3)

-- Attacks on elimination into universes.  U is a unit, E is empty, R is a
-- resource (not data), and Is b has one constructor, at the first Boolean.
def world : E Env := do
  let d ← boolEnv
  let d ← declareData d "U" ⟨[],[⟨[],[]⟩]⟩
  let d ← declareData d "E" ⟨[],[]⟩
  let d ← declare d "R" ⟨[],[⟨[],[]⟩]⟩
  declareData d "Is" ⟨[B],[⟨[],[intro "B" 0 []]⟩]⟩
def tt := intro "B" 0 []
def ff := intro "B" 1 []
def U := fam "U" []
def Em := fam "E" []
def R := fam "R" []
def u := intro "U" 0 []
def r := intro "R" 0 []
def pick (l : Nat) (a b x : Expr) := elim "B" [[],[]] (lam .many .index B (.univ l)) [a,b] x
def holds (ty t : Expr) (g : Ctx := []) : E Unit := do Request.check ⟨g,ty⟩ (← world) t

-- A type computed by a match has exactly the members of the chosen branch.
#guard (holds (pick 0 U Em tt) u).isOk
#guard rejects (holds (pick 0 U Em ff) u) "type mismatch"
#guard rejects (holds (pick 0 U Em (.var 0)) u [⟨.index,B⟩]) "type mismatch"

-- Distinct constructors are now separated: Is ff is refuted by its own match.
def apart (x : Expr) := lam .once lin (fam "Is" [x])
  (elim "Is" [[]] (lam .many .index B (lam .many .index (fam "Is" [.var 0]) (pick 0 U Em (.var 1)))) [u] (.var 0))
#guard (holds (pi .once lin (fam "Is" [ff]) Em) (apart ff)).isOk
#guard rejects (holds (pi .once lin (fam "Is" [tt]) Em) (apart tt)) "type mismatch"

-- The universe is read from the motive; branches must live there.
#guard (holds (.univ 1) (pick 1 (.univ 0) (pi .many .index (.univ 0) (.univ 0)) tt)).isOk
#guard rejects (holds (.univ 0) (pick 0 (.univ 0) U tt)) "type mismatch"
#guard rejects (holds (.univ 1) (pick 0 U U tt)) "type mismatch"
#guard rejects (holds (.univ 0) (pi .many .index (pick 1 (.univ 0) U tt) U)) "type mismatch"
#guard rejects (holds B (elim "B" [[],[]] (lam .many .index B tt) [tt,tt] tt)) "type mismatch"

-- A match cannot hide a large type or the family itself inside a field.
#guard rejects (do declare (← world) "Box" ⟨[],[⟨[.stored ⟨.index,pick 1 (.univ 0) (.univ 0) tt⟩],[]⟩]⟩) "type mismatch"
#guard rejects (do declare (← world) "D" ⟨[],[⟨[.stored ⟨lin,pick 0 (pi .once lin (fam "D" []) Em) U tt⟩],[]⟩]⟩) "unknown family"

-- A type still waiting for its match is a resource, whatever its branches are.
def twice := lam .once (.pass .reuse)
def copied (a : Expr) := sigma lin lin a (lift 1 a)
def dup (a : Expr) (g : Ctx := []) := holds (pi .once (.pass .reuse) a (lift 1 (copied a)))
  (twice a (pack (lift 1 (copied a)) (.var 0) (.var 0))) g
#guard (dup U).isOk
#guard (dup (pick 0 U R tt)).isOk
#guard rejects (dup (pick 0 U R ff)) "sharing requires evidence"
#guard rejects (dup (pick 0 U R (.var 0)) [⟨.index,B⟩]) "sharing requires evidence"
#guard !(holds (pi .once lin (pick 0 U R ff) (lift 1 (copied R)))
  (lam .once lin (pick 0 U R ff) (pack (lift 1 (copied R)) (.var 0) (.var 0)))).isOk
-- Nor can it be stored in data that is freely copied.
#guard rejects (do declareData (← world) "K" ⟨[],[⟨[.stored ⟨lin,pick 0 U R ff⟩],[]⟩]⟩) "opaque resource"

-- Why a family may not occur in the domain of its own field.  `forced` skips
-- registration, which refuses this family; everything after it is accepted,
-- in a live position, and gives a closed inhabitant of the empty type.
def Loop := fam "Loop" []
def self := pi .many (.pass .reuse) Loop Em
def loopRow : Family := ⟨[],[⟨[.stored ⟨.pass .reuse,self⟩],[]⟩]⟩
def forced : E Env := do
  let d ← world
  return {d with families := ("Loop",true,loopRow)::d.families, data := "Loop"::d.data}
def unfold := elim "Loop" [[false]] (lam .many .index Loop self)
  [lam .once (.pass .reuse) self (.var 0)]
def omega := lam .many (.pass .reuse) Loop (app (unfold (.var 0)) (.var 0))
#guard rejects (do declareData (← world) "Loop" loopRow) "unknown family"
def paradox := app omega (intro "Loop" 0 [omega])
#guard (do return (← infer (← forced) 512 true [] paradox).ty : E Expr).toOption == some Em
-- The request checker audits the environment, so it still refuses.
#guard rejects (do Request.check ⟨[],Em⟩ (← forced) paradox) "unknown family"
end Yuta.Metatheory.ReducibleTests
