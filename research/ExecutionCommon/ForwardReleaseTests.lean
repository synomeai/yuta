import ForwardRelease
import RecursiveReleaseTests

namespace ForwardRelease.Tests
open UK2 Yuta.Memory Arena BindingRelease.Tests
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests
open RecursiveRelease.Tests (nested)

-- The reference schedules and collected pairs exist only in differential tests.
def same (shared : Bool) (body : Expr) (ty := bit) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d (if shared then .var 0 else off) bit
  let sc := [y,x]
  let q ← build d two body ty
  let ref ← RecursiveRelease.build d two body ty
  let ops := send q.out sc (fun k j acc => (k,j)::acc) ([] : List (Nat × Nat))
  let expected := (RecursiveRelease.schedule ref.plan sc).zipIdx.flatMap
    (fun (p : List Nat × Nat) => p.1.map (fun j => (p.2,j)))
  return (ops.length == expected.length && expected.all fun p => ops.contains p)

#guard same false twin Arena.Tests.pair == some true
#guard same true twin Arena.Tests.pair == some true
#guard same false choose == some true
#guard same true choose == some true
#guard same false viaCall == some true
#guard same false ignoreX == some true
#guard same true (.var 0) == some true
#guard same false (nested 32) == some true
#guard same false (.split (.pack pairTy (.var 1) (.var 0)) bit (.var 1)) == some true

#guard same false (.lam .once .index Generate.Tests.A (.var 2))
  (.pi .once .index Generate.Tests.A bit) == some true
#guard same false (.pack Arena.Tests.pair (.var 0) (.var 0)) Arena.Tests.pair == some true
#guard same true (.elim "Bit" [[],[]] (.lam .many .index bit bit) [off,.var 0] (.var 0)) == some true

def keepLater (shared : Bool) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d (if shared then .var 0 else off) bit
  let q ← build d two twin Arena.Tests.pair
  let after ← build d two (.var 0) bit
  return sendWith q.out after.out.result [y,x] (fun _ j ids => j::ids) ([] : List Nat)

#guard keepLater false == some [1]
#guard keepLater true == some []

-- Send once to two executable continuations. Defer all later deletions
-- to the end of the left subprogram. No schedule or iteration over sites.
abbrev Action := Pop.Store → Pop.Store
def between (shared : Bool) (depth : Nat) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d (if shared then .var 0 else off) bit
  let sc := [y,x]
  let rhs := invert (.var 1)
  let lhs := nested depth
  let q ← build d two (.pack Arena.Tests.pair lhs rhs) Arena.Tests.pair
  let left ← ReadSub.build d two lhs bit
  let right ← ReadSub.build d two rhs bit
  let env' := if shared then [some (OriginDrop.loan 0),some (OriginDrop.loan 0)] else env
  let vs := [Value.ptr 0,.ptr (if shared then 0 else 1)]
  let s := if shared then Pop.push ⟨0,[]⟩ (row 0) else heap
  -- The nested left expression has depth intermediate returns. Four
  -- additional logical returns separate the right result and the exit.
  let actions := send q.out sc (fun k j (p : Action × Action) =>
    let free := fun st => Live.release st (BindingRelease.locations vs j)
    if k ≥ depth+4 then (free ∘ p.1,p.2) else (p.1,free ∘ p.2)) (id,id)
  let first := ContextRelease.phase right env' [] (Lifetime.inputs left.rights.use env') []
  let mid ← first.run id s 2048
  let value::_ := mid.stack | none
  let freed := actions.1 mid.store
  let second := ContextRelease.phase left env' first.program.blocks [value] []
  let done ← second.run id freed 2048
  let [a,b] := done.stack | none
  return (freed.rows.map Prod.fst,a.val,b.val,(actions.2 done.store).rows.map Prod.fst)

#guard between false 1 == some ([2,0], .ptr 3, .ptr 2, [3,2])
#guard between true 1 == some ([1,0], .ptr 2, .ptr 1, [2,1])
#guard between false 4 == some ([2,0], .ptr 6, .ptr 2, [6,5,4,3,2])
#guard between true 4 == some ([1,0], .ptr 5, .ptr 1, [5,4,3,2,1])
end ForwardRelease.Tests
