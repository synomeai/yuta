import RecursiveRelease
import BindingReleaseTests
namespace RecursiveRelease.Tests
open UK2 Yuta.Memory Arena BindingRelease.Tests
open BindingRelease (locations issued)
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests
def trial (rhs : Expr) (binder : Binder) (body ty : Expr) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d rhs binder.ty
  let q ← RecursiveRelease.build d [⟨reuse,bit⟩,binder] body ty
  let first ← BindingRelease.evaluate x [] [] [] ⟨0,[]⟩ 2048
  let [v] := first.stack | none
  let r := [some (Slot.mk reuse v.val)]
  let bs := (StockRoute.program x.code [] []).blocks
  let second ← BindingRelease.evaluate y r bs [] first.store 2048
  let [w] := second.stack | none
  let bs' := (StockRoute.program y.code r bs).blocks
  let scope := [y,x]
  let loc := locations [w.val,v.val]
  let p := execute q scope (some ⟨binder.mode,w.val⟩::r) bs' []
  let result ← p.run loc second.store 2048
  let [⟨_,.ptr j⟩] := result.stack | none
  let cell ← Pop.get result.store.rows j
  return (((schedule q.plan scope).reverse.map (fun (ids : List Nat) => ids.map loc)).filter (fun (ns : List Nat) => !ns.isEmpty),p.ids.map loc,j,cell.2.map Slot.val,result.store.rows.map Prod.fst)

def probeR (e : Expr) (a := bit) := trial off ⟨reuse,bit⟩ e a
def nested : Nat → Expr
  | 0 => .var 0
  | k+1 => invert (nested k)
#guard probeR twin Arena.Tests.pair == some ([[0], [1]], [1, 0], 4, [.ptr 3, .ptr 2], [4, 3, 2])
#guard probeR choose == some ([[1]], [1], 0, [], [0])
#guard probeR viaCall == some ([[0], [1]], [1, 0], 2, [], [2])
#guard probeR ignoreX == some ([[1, 0]], [1, 0], 2, [], [2])
#guard probeR (nested 16) == some ([[0], [1]], [1, 0], 17, [], [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2])
#guard trial (.var 0) ⟨reuse,bit⟩ twin Arena.Tests.pair == some ([[0]], [0], 3, [.ptr 2, .ptr 1], [3, 2, 1])
#guard trial (.var 0) ⟨reuse,bit⟩ (.var 0) bit == some ([], [], 0, [], [0])
#guard trial (.pack pairTy off off) ⟨linear,pairTy⟩ (.split (.var 0) bit (.var 1)) bit == some ([[0], [3]], [3, 0], 2, [], [2, 1])

-- Split a pair into actual subprograms for an intermediate-release probe.
-- Right argument first. The left argument still needs slot zero.
def between (shared : Bool) (depth : Nat) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d (if shared then .var 0 else off) bit
  let sc := [y,x]
  let rhs := invert (.var 1)
  let lhs := nested depth
  let q ← build d two (.pack Arena.Tests.pair lhs rhs) Arena.Tests.pair
  let l ← build d two lhs bit
  let left ← ReadSub.build d two lhs bit
  let right ← ReadSub.build d two rhs bit
  let env' := if shared then [some (OriginDrop.loan 0),some (OriginDrop.loan 0)] else env
  let vs := [Value.ptr 0,.ptr (if shared then 0 else 1)]
  let s := if shared then Pop.push ⟨0,[]⟩ (row 0) else heap
  let pendingLeft := Lifetime.inputs left.rights.use env'
  let first := ContextRelease.phase right env' [] pendingLeft []
  let mid ← first.run id s 2048
  let value::_ := mid.stack | none
  let k := l.plan.rows.length + 4
  let freed := runBatch q.plan sc vs k mid.store
  let second := ContextRelease.phase left env' first.program.blocks [value] []
  let done ← second.run id freed 2048
  let [a,b] := done.stack | none
  -- Coalesce remaining batches at the left return for this test.
  let final := (List.range k).reverse.foldl (fun st j => runBatch q.plan sc vs j st) done.store
  return (freed.rows.map Prod.fst,a.val,b.val,final.rows.map Prod.fst)

#guard between false 1 == some ([2,0], .ptr 3, .ptr 2, [3,2])
#guard between true 1 == some ([1,0], .ptr 2, .ptr 1, [2,1])
#guard between false 4 == some ([2,0], .ptr 6, .ptr 2, [6,5,4,3,2])
#guard between true 4 == some ([1,0], .ptr 5, .ptr 1, [5,4,3,2,1])
end RecursiveRelease.Tests
