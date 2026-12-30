import OriginDrop
import FlowTests

namespace Arena.OriginDrop.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Pop
def off := Expr.intro "Bit" 0 []
def on := Expr.intro "Bit" 1 []
def constantPair := Expr.pack pair off on
def sharedPair := Expr.pack pair (.var 0) (.var 0)
def captured := Expr.lam .once .index A (.var 1)
def constantFn := Expr.lam .once .index A off
def arrow := Expr.pi .once .index A bit

-- Only the lambda body is specialized. Allocate its argument after the
-- continuation, then run ordinary fragment code and the creator's exit.
def probeOrigin (t ty : Expr) (fuel := 512) (borrowed := false) := do
  let k ← bitD
  let some (.node name tag _ _) := Generate.generate k off bit | none
  let some (.fn _ _ _ _ z) := Generate.generate k (.lam .once reuse bit t) (.pi .once reuse bit ty) | none
  let old := Pop.push ⟨0,[]⟩ (.node name tag,[])
  let mem := Pop.push old (.node name tag,[])
  let caller := if borrowed then [loan 1,loan 0] else [loan 0]
  let env := [some (loan 1)]
  let c := entry [] z env [] (loan 1 :: caller)
  let e := if borrowed then Exit.plain else lowerExit z.lower
  let out ← execute e (code z env []).2 (Pop.frame mem c) fuel
  let y::rest := out.stack | none
  if rest != caller then none else
    let children := match y.val with
      | .ptr i => ((Pop.get out.store.rows i).map (fun (x : Arena.Row) => x.2.map Slot.val)).getD []
      | _ => []
    return (e,y.val,children,out.store.rows.map Prod.fst)

#guard probeOrigin on bit == some (.direct,.ptr 2,[],[2,0])
#guard probeOrigin (.var 0) bit == some (.byResult,.ptr 1,[],[1,0])
#guard probeOrigin (invert (.var 0)) bit == some (.byResult,.ptr 2,[],[2,0])
#guard probeOrigin constantPair pair == some (.direct,.ptr 4,[.ptr 3,.ptr 2],[4,3,2,0])
#guard probeOrigin sharedPair pair == some (.byResult,.ptr 2,[.ptr 1,.ptr 1],[2,1,0])
#guard probeOrigin captured arrow == some (.byResult,.ptr 2,[.ptr 1],[2,1,0])
#guard probeOrigin constantFn arrow == some (.direct,.ptr 2,[],[2,0])
#guard probeOrigin on bit 512 true == some (.plain,.ptr 2,[],[2,1,0])
#guard (probeOrigin on bit 0).isNone
#guard (probeOrigin (.var 0) pair).isNone

def staticProbe (t ty : Expr) := do
  let k ← bitD
  let some (.node name tag _ _) := Generate.generate k off bit | none
  let some (.fn _ _ _ _ z) := Generate.generate k (.lam .once reuse bit t) (.pi .once reuse bit ty) | none
  let row : Arena.Row := (.node name tag,[])
  let block := compileFresh z.lower
  let y ← callFresh block (Pop.push ⟨0,[]⟩ row) row [loan 0] 512
  let [⟨_,.ptr j⟩,tail] := y.stack | none
  if tail != loan 0 then none else
    let root ← Pop.get y.store.rows j
    return (block.exit,j,root.2.map Slot.val,y.store.rows.map Prod.fst)

#guard staticProbe on bit == some (.direct,2,[],[2,0])
#guard staticProbe (.var 0) bit == some (.plain,1,[],[1,0])
#guard staticProbe (invert (.var 0)) bit == some (.plain,2,[],[2,1,0])
#guard staticProbe constantPair pair == some (.direct,4,[.ptr 3,.ptr 2],[4,3,2,0])
#guard staticProbe sharedPair pair == some (.plain,2,[.ptr 1,.ptr 1],[2,1,0])
#guard staticProbe captured arrow == some (.plain,2,[.ptr 1],[2,1,0])
#guard staticProbe constantFn arrow == some (.direct,2,[],[2,0])
end Arena.OriginDrop.Tests
