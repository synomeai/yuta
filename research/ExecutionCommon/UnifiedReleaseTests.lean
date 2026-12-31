import LocalReleaseTests
import ShapeCutTests
import UnifiedRelease
import BindingReleaseTests

namespace UnifiedRelease.Tests
open BindingRelease.Tests
open BindingRelease (locations issued)
open UK2 UK3 OneContext Param Yuta.Memory Arena Arena.Pop Arena.OriginDrop
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests

def trial (rhs : Expr) (binder : Binder) (body ty : Expr) (rest : Stack := [⟨linear,.unit⟩]) (fuel := 2048) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d rhs binder.ty
  let q ← UnifiedRelease.build d [⟨reuse,bit⟩,binder] body ty
  let first ← BindingRelease.evaluate x [] [] [] ⟨0,[]⟩ 2048
  let [v] := first.stack | none
  let r := [some (Slot.mk reuse v.val)]
  let bs := (StockRoute.program x.code [] []).blocks
  let second ← BindingRelease.evaluate y r bs [] first.store 2048
  let [w] := second.stack | none
  let bs' := (StockRoute.program y.code r bs).blocks
  let scope := [y,x]
  let loc := locations [w.val,v.val]
  let p := generate q scope (some ⟨binder.mode,w.val⟩::r) (bs'.map LocalRelease.Issued.plain) rest
  let ⟨pre,_,[]⟩ ← PaidCode.run p.image.blocks ⟨second.store,p.stack,p.image.entry⟩ 2048 | none
  let (post,⟨_,.ptr j⟩::tail) ← p.run [w.val,v.val] second.store fuel | none
  let cell ← Pop.get post.rows j
  let ids := p.ids.map loc
  return (ids,pending pre ids,post.rows.map Prod.fst,j,cell.2.map Slot.val,tail.length)

def scenario (rhs body : Expr) := trial rhs ⟨reuse,bit⟩ body bit
#guard scenario (.var 0) (.var 0) == some ([],[],[0],0,[],1)
#guard scenario off (.var 0) == some ([0],[0],[1],1,[],1)
#guard trial StockRoute.Tests.capture ⟨linear,closureTy⟩ applyY bit ==
  some ([1],[],[0],0,[],1)
#guard trial wrap ⟨linear,pairTy⟩ unpack bit == some ([1],[1],[0],0,[],1)
#guard trial wrap ⟨linear,pairTy⟩ (.var 0) pairTy ==
  some ([],[],[1,0],1,[.ptr 0,.ptr 0],1)
-- The singleton-stack policy can already have returned the entire suffix.
#guard trial off ⟨reuse,bit⟩ (invert (.var 0)) bit [] == some ([1,0],[],[2],2,[],0)
#guard trial off ⟨reuse,bit⟩ (.app (.lam .once .index A off) U) bit ==
  some ([1,0],[1,0],[2],2,[],1)
-- freeTop retires 1, the exit must still retire 0.
def ignore := Expr.lam .once .index A off
#guard trial ignore ⟨linear,closureTy⟩ applyY bit == some ([1,0],[0],[2],2,[],1)
#guard (trial ignore ⟨linear,closureTy⟩ applyY bit [] 0).isNone
#guard (scenario (.var 1) off).isNone

end UnifiedRelease.Tests

namespace UnifiedRelease.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Flow.Tests
open Arena.ShapeCut.Tests (branch)

-- Compare with the local backend for an empty outer scope, including
-- the surviving row IDs. Exercise both branch jumps and recursive blocks.
def matchesLocal (k : Surface.Kernel) (e ty : Expr) : Bool := Id.run do
  let some q := build k [] e ty | return false
  let p := generate q [] [] [] []
  let some (post,[v]) := p.run [] ⟨0,[]⟩ 8192 | return false
  let some ref := LocalRelease.compileLocal k e ty | return false
  let some (prior,w) := PaidCode.evaluate ref 8192 | return false
  return v.val == w && (post.rows.map Prod.fst == prior.rows.map Prod.fst)

#guard modes.all fun m => matchesLocal d (pairV m) (pairTy m) &&
  matchesLocal d (.split (pairV m) (pairTy m) (.pack (pairTy m) (.var 1) (.var 0))) (pairTy m)

#guard Id.run do
  let some k := mixedK | return false
  return [0,1,2,5,16].all fun n =>
    matchesLocal k (mix n) mixTy &&
      [ReadSub.Tests.off,Expr.intro "Bit" 1 []].all fun v => matchesLocal k (branch n v) mixTy
end UnifiedRelease.Tests

namespace UnifiedRelease.Tests
open UK2 Yuta.Memory Generate.Tests LocalRelease.Tests
open Arena.Flow.Tests Arena.Tests
open Arena.ShapeCut.Tests (branch)

-- Compare entry instructions, nested blocks and actions, including empty lanes.
def sameCuts (k : Surface.Kernel) (e ty : Expr) : Bool := Id.run do
  let some q := build k [] e ty | return false
  let some p := LocalRelease.compilePlan k e ty | return false
  return [0,1,2,8].all fun depth =>
    let xs := q.schedule.lanes depth
    let ys := p.lanes depth
    xs.length == ys.length && (xs.zip ys).all fun (x,y) => sameImage x y

#guard modes.all fun m => sameCuts d (pairV m) (pairTy m)
#guard bitD.any fun k => sameCuts k both (.sigma linear linear pair pair)
#guard mixedK.any fun k => [0,2,16].all fun n => sameCuts k (branch n ReadSub.Tests.off) mixTy

-- A borrowed variable and the result of opening it have different dependencies.
#guard Id.run do
  let some k := bitD | return false
  let some x := build k [⟨reuse,bit⟩] (.var 0) bit | return false
  let some y := build k [⟨reuse,bit⟩] (invert (.var 0)) bit | return false
  return x.body.uses 0 && y.body.uses 0 && x.ask true 0 && !(x.ask false 0) && !(y.ask true 0)
end UnifiedRelease.Tests
