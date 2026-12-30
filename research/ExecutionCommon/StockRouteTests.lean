import StockRoute
import ReadSubTests
namespace StockRoute.Tests
open UK2 Yuta.Memory Arena Arena.Pop Arena.OriginDrop Generate.Tests Arena.Flow.Tests
open ReadSub ReadSub.Tests

-- The first two evaluations really supply the argument stack of the third.
-- No alias lists are present in any test input.
def sequential (second : Expr) (bindY : Binder) (body ty : Expr)
    (owned : List Nat) (fallback := false) := do
  let k ← bitD
  let x ← build k [] off bit
  let y ← build k [⟨reuse,bit⟩] second bindY.ty
  let q ← build k [⟨reuse,bit⟩,bindY] body ty
  let px := staticPlan x [] [] [] [] []
  let first ← px.run id ⟨0,[]⟩ 1024
  let [⟨_,.ptr i⟩] := first.stack | none
  let rx := [some (loan i)]
  let py := staticPlan y rx px.program.blocks [] [x.rights] []
  let secondOut ← py.run id first.store 1024
  let [⟨_,.ptr j⟩] := secondOut.stack | none
  let r := some (Slot.mk bindY.mode (.ptr j))::rx
  let loc := fun l => if l == 0 then j else i
  let p := if fallback then automatic q r py.program.blocks [] (owned.map loc)
    else staticPlan q r py.program.blocks [] [y.rights,x.rights] owned
  let map := if fallback then id else loc
  let out ← p.run map secondOut.store 1024
  let [⟨_,.ptr result⟩] := out.stack | none
  let cell ← Pop.get out.store.rows result
  return (p.ids.map map,result,cell.2.map Slot.val,out.store.rows.map Prod.fst)

def same (b : Expr) := sequential (.var 0) ⟨reuse,bit⟩ b bit [1]
def distinct (b : Expr) := sequential off ⟨reuse,bit⟩ b bit [1,0]
def wrap := Expr.pack pairTy (.var 0) (.var 0)
def unpack := Expr.split (.var 0) bit (.var 1)
def closureTy := Expr.pi .once .index A bit
def capture := Expr.lam .once .index A (.var 1)
def applyY := Expr.app (.var 0) U

#guard same (.var 0) == some ([],0,[],[0])
#guard distinct (.var 0) == some ([0],1,[],[1])
#guard same (invert (.var 0)) == some ([0],1,[],[1])
#guard distinct (invert (.var 0)) == some ([0,1],2,[],[2])
#guard sequential wrap ⟨linear,pairTy⟩ unpack bit [1,0] == some ([1],0,[],[0])
#guard sequential wrap ⟨linear,pairTy⟩ (.var 0) pairTy [1,0] == some ([],1,[.ptr 0,.ptr 0],[1,0])
#guard sequential capture ⟨linear,closureTy⟩ applyY bit [1,0] == some ([1],0,[],[0])
#guard sequential off ⟨reuse,bit⟩ (.var 0) bit [1,0] true == some ([],1,[],[1,0])
#guard sequential (.var 0) ⟨reuse,bit⟩ (.var 0) bit [1] true == some ([],0,[],[0])
#guard sequential (.var 0) ⟨reuse,bit⟩ (invert (.var 0)) bit [1] true == some ([0],1,[],[1])
#guard sequential wrap ⟨linear,pairTy⟩ unpack bit [1,0] true == some ([1],0,[],[0])
#guard sequential capture ⟨linear,closureTy⟩ applyY bit [1,0] true == some ([1],0,[],[0])


-- Equal values and identical owner selection. Only the producer differs.
#guard sequential off ⟨reuse,bit⟩ (.var 0) bit [1] == some ([0],1,[],[1])
#guard sequential (.var 0) ⟨reuse,bit⟩ (.var 0) bit [1] == some ([],0,[],[0])

def withCaller (root : Nat) := do
  let k ← bitD
  let q ← build k two (invert (.var 1)) bit
  let p := automatic q env [] [loan root] [0,1]
  let y ← p.run id heap 1024
  return (p.ids,y.store.rows.map Prod.fst,y.stack.map Slot.val)

#guard withCaller 0 == some ([1],[2,0],[.ptr 2,.ptr 0])
#guard withCaller 1 == some ([],[2,1,0],[.ptr 2,.ptr 1])
#guard recover [none,some ⟨.index,tomb (.ptr 0)⟩,some (loan 0),some (loan 1)] 0 ==
  [(2,false),(3,true)]
#guard recover [some (loan 1),none,some (loan 0)] 1 == [(0,false)]
#guard routes [fixed zero zero,fixed zero zero] 1 == [(1,false)]
end StockRoute.Tests
