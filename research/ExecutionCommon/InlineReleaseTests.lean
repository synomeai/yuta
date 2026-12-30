import InlineRelease
import RecursiveReleaseTests
namespace InlineRelease.Tests
open UK2 Yuta.Memory Arena BindingRelease.Tests
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests
open RecursiveRelease.Tests (nested)

def compare (shared : Bool) (l r : Expr) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d (if shared then .var 0 else off) bit
  let sc := [y,x]
  let term := Expr.pack Arena.Tests.pair l r
  let buildPair ← InlineRelease.build d ReadSub.Tests.two term Arena.Tests.pair
  let all ← Link.build d ReadSub.Tests.two term Arena.Tests.pair
  let ordinary ← ReadSub.build d ReadSub.Tests.two term Arena.Tests.pair
  let env' := if shared then [some (OriginDrop.loan 0),some (OriginDrop.loan 0)] else env
  let loc := BindingRelease.locations [Value.ptr 0,.ptr (if shared then 0 else 1)]
  let s := if shared then Pop.push ⟨0,[]⟩ (row 0) else heap
  let early ← (buildPair sc env' []).exec loc [] s 4096
  let late ← (Link.deferred all sc env' []).exec loc [] s 4096
  let base ← (BindingRelease.generate ordinary sc env' [] []).run loc s 4096
  let snap := fun (f : Machine) => (f.stack.map Slot.val,f.store.rows.map
    (fun (pair : Nat × Arena.Row) => (pair.1,pair.2.2.map Slot.val)))
  return (snap early == snap base && snap late == snap base, early.store.rows.map Prod.fst)

def probe (shared : Bool) (l r : Expr) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d (if shared then .var 0 else off) bit
  let sc := [y,x]
  let (q,p) ← ContextRelease.build d ReadSub.Tests.two (.pack Arena.Tests.pair l r) Arena.Tests.pair
  let env' := if shared then [some (OriginDrop.loan 0),some (OriginDrop.loan 0)] else env
  let loc := BindingRelease.locations [Value.ptr 0,.ptr (if shared then 0 else 1)]
  let s := if shared then Pop.push ⟨0,[]⟩ (row 0) else heap
  let g := close (ReadSub.join p.rights q.rights)
  let first := leaf p sc env' [] (beforeNext g q.rights)
  let mid ← first.exec loc (Lifetime.inputs q.rights.use env') s 2048
  return mid.store.rows.map Prod.fst

def rhs := invert (.var 1)
#guard probe false (nested 1) rhs == some [2,0]
#guard probe true (nested 1) rhs == some [1,0]
#guard probe false (nested 8) rhs == some [2,0]
#guard probe true (nested 8) rhs == some [1,0]
#guard compare false (nested 1) rhs == some (true,[4,3,2])
#guard compare true (nested 1) rhs == some (true,[3,2,1])
#guard compare true (.var 0) (.var 1) == some (true,[1,0])
#guard compare false (.var 0) (.var 1) == some (true,[2,1,0])
#guard compare false off off == some (true,[4,3,2])
#guard (compare false choose rhs).map Prod.fst == some true
#guard (compare false viaCall rhs).map Prod.fst == some true
#guard (compare true ignoreX rhs).map Prod.fst == some true
#guard (compare false (nested 32) rhs).map Prod.fst == some true
#guard (compare true (.split (.pack pairTy (.var 1) (.var 0)) bit (.var 1)) rhs).map Prod.fst == some true
#guard (bitD.map fun d => (InlineRelease.build d ReadSub.Tests.two off bit).isNone) == some true
end InlineRelease.Tests
