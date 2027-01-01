import Yuta.Kernel_ValueProjection
import Yuta.Kernel_ObservationOwnership
import Tests.ComputationSynthesis
import Yuta.Kernel_NormalizationReplay

namespace Yuta.Observation.Tests
open Yuta.Term Yuta.Term.Tests Yuta.Term.Mixed Expr
def reductions : E Unit := do
  let d ← table
  let x := var 0
  let q : Request := ⟨[⟨lin,N⟩],N⟩
  same (← q.cut d ⟨lin,N⟩ (s x) x) (s x)
  -- Capture avoidance beneath a second binder.
  let fq : Request := ⟨[⟨lin,N⟩],pi .once .index N N⟩
  same (← fq.cut d ⟨lin,N⟩ (lam .once .index N (.var 1)) x)
    (lam .once .index N (.var 1))
  let g ← d.extend ⟨"g",⟨lin,N⟩,.definition z⟩
  let pair := sigma lin lin N N
  let both : Request := ⟨[⟨lin,N⟩],pair⟩
  let p := pack pair x (global "g")
  same (← both.cut g ⟨lin,N⟩ (pack pair (.var 1) x) (global "g")) p
  let swap := Expr.split p pair (pack pair (.var 0) (.var 1))
  same (← both.reduce g swap 1 true) (pack pair (global "g") x)
  let fold ← derive d [] "N" .recurse (lam .many .index N N) (s (s z))
    [z,s (.var 0)]
  let closed := Request.mk [] N
  let next ← closed.reduce d fold 1 true
  same (← closed.reduce d next 32) (s (s z))
  reject (closed.reduce d fold 0) "conversion budget"
  -- A strict decrease is legal for reuse. A linear duplicate hidden
  -- by the same beta contraction must fail before normalization.
  let forget := lam .once shared fnTy z
  let t := app forget x
  let reusable : Request := ⟨[⟨shared,fnTy⟩],N⟩
  let u ← reusable.reduce d t 16
  let pre ← reusable.measure d t true
  let post ← reusable.measure d u true
  unless (pre 0).get 1 == .many && (post 0).get 1 == 0 do throw "lost strict decrease"
  let ty := sigma lin lin N fnTy
  let bad := pack ty t x
  let req : Request := ⟨[⟨lin,fnTy⟩],ty⟩
  req.check d (← computeAt 96 bad)
  reject (req.reduce d bad 96) "binder usage"
  reject (req.cut d ⟨shared,fnTy⟩ (pack ty z (.var 1)) x) "binder usage"

def projection : E Unit := do
  let d ← equality (← table) "Equal" N
  let d ← declare d "Frame" ⟨[],[⟨[.stored (.index N),.stored ⟨erased,N⟩,
    .stored ⟨lin,N⟩],[]⟩]⟩
  let frame := fam "Frame" []
  let mk := fun a b c => intro "Frame" 0 [a,b,c]
  let x ← observe d frame (mk z z z)
  let y ← observe d frame (mk (s z) (s z) z)
  let w ← observe d frame (mk z z (s z))
  unless x == y && x != w do throw "incorrect projection"
  reject (observe d frame (mk z nilV z)) "type mismatch"
  let move ← transportAlong d "Equal" N (lam .many .index N (atN (.var 0)))
  let value := consV z nilV
  let moved := apps move [s z,s z,reflAt "Equal" (s z),value]
  unless (← observe d (atN (s z)) moved) == (← observe d (atN (s z)) value) do
    throw "transport changed payload"
  reject (observe d (atN z) (apps move [s z,z,reflAt "Equal" (s z),value])) "type mismatch"
  let alt := app (lam .once .index N (atN (.var 0))) (s z)
  unless (← observe d alt moved) == (← observe d (atN (s z)) moved) do throw "conversion"
  let loop := lam .once lin N (app (.var 0) (.var 0))
  reject (observe d frame (mk z (app loop loop) z)) "expected pi"

def assembly : E Unit := do
  let d ← table
  let g ← d.extend ⟨"t",⟨lin,N⟩,.definition z⟩
  let q : Request := ⟨[],N⟩
  let a ← q.fill g (global "t")
  let b ← q.fill g (global "t")
  reject (checkBatch g [] [⟨N,a.val⟩,⟨N,b.val⟩]) "binder usage"
  reject (q.check g z) "binder usage"
  discard <| checkBatch g [] [⟨N,z⟩,⟨N,a.val⟩]
  let ctx : Ctx := [⟨lin,N⟩]
  discard <| checkBatch g ctx [⟨N,.var 0⟩,⟨N,a.val⟩]
  reject (checkBatch g ctx [⟨N,.var 0⟩,⟨N,.var 0⟩,⟨N,a.val⟩]) "binder usage"
  reject (checkBatch g [] [⟨N,a.val⟩,⟨N,nilV⟩]) "type mismatch"
  let m ← d.extend ⟨"a",⟨lin,N⟩,.moduleInput⟩
  let inputs ← m.extend ⟨"b",⟨lin,N⟩,.external⟩
  let parts : List Part := [⟨N,.global "a"⟩,⟨N,.global "b"⟩]
  reject (checkBatch inputs [] parts) "unresolved input"
  discard <| checkBatch inputs [] parts false
  let l : Ledger := fun k => if k < 3 then some ⟨7,0,N⟩ else none
  let claims := [("a",Ticket.mk 0 0),("b",Ticket.mk 1 0)]
  reject (transferBatch inputs parts l 7 8 [("a",⟨0,0⟩),("b",⟨0,0⟩)]) "aliased resource"
  reject (transferBatch inputs parts l 9 8 claims) "stale authority"
  reject (transferBatch inputs parts l 7 8 [("a",⟨0,0⟩)]) "input coverage"
  let wrong : Ledger := fun _ => some ⟨7,0,atN z⟩
  reject (transferBatch inputs parts wrong 7 8 claims) "resource type"
  let next ← transferBatch inputs parts l 7 8 claims
  reject (transferBatch inputs parts next 7 8 claims) "stale authority"
  reject (transferBatch inputs parts next 8 7 claims) "stale authority"
  let back ← transferBatch inputs parts next 8 7 [("a",⟨0,1⟩),("b",⟨1,1⟩)]
  reject (transferBatch inputs parts back 7 8 claims) "stale authority"
  unless (back 0).map Grant.generation == some 2 && (back 2).map Grant.generation == some 0 do
    throw "generation error"

#eval reductions
#eval projection
#eval assembly
#guard [reductions,projection,assembly].all Except.isOk
end Yuta.Observation.Tests

#print axioms Yuta.Observation.exclusive
#print axioms Yuta.Observation.fixedSlot
#print axioms Yuta.Observation.silentSlot
#print axioms Yuta.Observation.erasedFields
#print axioms Yuta.Observation.moveView
#print axioms Yuta.Observation.uniqueOwner
#print axioms Yuta.Observation.moves
#print axioms Yuta.Observation.untouched
#print axioms Yuta.Observation.fork
#print axioms Yuta.Observation.batchInventory
