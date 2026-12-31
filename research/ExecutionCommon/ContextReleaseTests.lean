import ContextRelease
import BindingReleaseTests
namespace ContextRelease.Tests
open UK2 Yuta.Memory Arena BindingRelease.Tests
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests

def trial (rhs : Expr) (binding : Binder) (l r : Expr) (fuel := 2048) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d rhs binding.ty
  let ty := Arena.Tests.pair
  let (p,q) ← build d [⟨reuse,bit⟩,binding] (.pack ty l r) ty
  let start ← BindingRelease.evaluate x [] [] [] ⟨0,[]⟩ 2048
  let [v] := start.stack | none
  let env := [some (Slot.mk reuse v.val)]
  let bs := (StockRoute.program x.code [] []).blocks
  let ready ← BindingRelease.evaluate y env bs [] start.store 2048
  let [w] := ready.stack | none
  let blocks := (StockRoute.program y.code env bs).blocks
  let scope := [y,x]
  let values := [w.val,v.val]
  let loc := BindingRelease.locations values
  let inputs : Rho := some ⟨binding.mode,w.val⟩::env
  let one := first p q scope inputs blocks []
  let mid ← one.run loc ready.store fuel
  let post ← ContextRelease.run p q scope values inputs blocks [] ready.store fuel
  let [⟨_,.ptr j⟩,⟨_,.ptr i⟩] := post.stack | none
  let _ ← Pop.get post.store.rows i
  let _ ← Pop.get post.store.rows j
  return (one.ids.map loc,(later p.rights q.rights scope).map loc,
    mid.store.rows.map Prod.fst,post.store.rows.map Prod.fst,i,j)

def test (l r : Expr) := trial off ⟨reuse,bit⟩ l r
def alias (l r : Expr) := trial (.var 0) ⟨reuse,bit⟩ l r
def x := Expr.var 1
def y := Expr.var 0
def ix := invert x
def iy := invert y
-- Same body, different aliasing. See alias ix iy below.
#guard test ix iy == some ([0], [1], [2, 1], [3, 2], 2, 3)
#guard test iy ix == some ([1], [0], [2, 0], [3, 2], 2, 3)
#guard test ix ix == some ([1], [0], [2, 0], [3, 2], 2, 3)
#guard test x y == some ([], [], [1, 0], [1, 0], 0, 1)
#guard test x iy == some ([], [1], [1, 0], [2, 0], 0, 2)
#guard test iy y == some ([0], [], [2, 1], [2, 1], 2, 1)
#guard test off off == some ([1, 0], [], [2], [3, 2], 2, 3)
#guard alias ix iy == some ([], [0], [1, 0], [2, 1], 1, 2)
#guard alias x iy == some ([], [], [0], [1, 0], 0, 1)
#guard alias iy y == some ([], [], [1, 0], [1, 0], 1, 0)
#guard trial StockRoute.Tests.capture ⟨linear,closureTy⟩ applyY ix == some ([1], [], [0], [2, 0], 0, 2)
#guard trial wrap ⟨linear,pairTy⟩ unpack ix == some ([1], [], [0], [2, 0], 0, 2)
#guard test ReadSub.Tests.choose iy == some ([], [1], [1, 0], [2, 0], 0, 2)
-- The two children are checked together: double use must fail.
#guard trial off ⟨linear,bit⟩ iy iy == none
#guard trial off ⟨linear,bit⟩ y x == some ([], [], [1, 0], [1, 0], 1, 0)
#guard trial off ⟨linear,bit⟩ iy x == some ([1], [], [2, 0], [2, 0], 2, 0)
#guard (trial off ⟨linear,bit⟩ off off).isNone
#guard (trial off ⟨reuse,bit⟩ ix iy 0).isNone
#guard (test (.var 2) x).isNone
#guard (test x U).isNone
#guard bitD.any fun k =>
  (build k two (.pack pairTy x y) pairTy).isNone
end ContextRelease.Tests
