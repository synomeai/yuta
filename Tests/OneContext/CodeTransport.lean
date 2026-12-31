import Tests.Witnesses
import Yuta.Kernel.Reorder
import Tests.NativeRun

/-! Test both a real change of slots and the slot-preserving module link.
The first arm returns an outer variable, the second allocates a new value. -/
namespace Tests.CodeTransport
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine ContextExchange

private def choose := cases_ "B" 2 B [.var 1,tag "B" 0]
private def input : Item := ⟨many,B,none⟩
private def fn : Item := ⟨many,.pi .many many B B,some choose⟩

private def shape (entry : EntryCode) (i : Nat) : Bool :=
  match entry.code with
  | .fn (.elim [[],[]] [.slot k,.node "B" 0 []] (.slot 0)) =>
    k == i+1 && entry.exits == [.slot (i+1),.fresh] &&
    Direct.result entry.head 0 == .fresh && Direct.result entry.head 1 == .unknown &&
    Direct.demand entry.cost == List.replicate i false ++ [true]
  | _ => false

private def links : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := log.tabled.table.2
  let base := Module.empty (D := D)
  let hole ← base.push T.ready input
  let source ← hole.push T.ready fn
  let out ← base.push T.ready ⟨many,B,some (tag "B" 1)⟩
  let wrong ← base.push T.ready ⟨many,.fam "Q" [],some (tag "Q" 0)⟩
  let fills := [none,some 0]
  guard (linkStored T wrong source fills).isNone
  let l ← linkStored T out source fills
  guard (shape (← l.out.entries.head?) 0)
  let test (j : Nat) : Option Nat := match Direct.evalProgram l.out [true] (.call (.slot 0) (.node "B" j [])) 30 with
    | .ok (.node "B" i []) => some i
    | _ => none
  let native (j : Nat) : Option Nat := do
    let call ← Direct.checked T.ready l.out.known (.app (.var 0) (tag "B" j)) B
    let program := call.output.emit (l.out.scope.names.map (·.live))
    match Native.execute l.out (Direct.demand call.cost) program 30 with
    | .ok (.node "B" i []) => some i
    | _ => none
  return test 0 == some 1 && test 1 == some 0 && native 0 == test 0 && native 1 == test 1

#guard links == some true

-- Cross an additional binder. The captured slot must move, the argument
-- of the eliminator must stay at zero. Compare against fresh checking.
private def shift : Option Bool := do
  let ⟨_,log⟩ ← table
  let T := log.tabled.table.2
  let c ← Witnesses.checked T.ready [fn,input]
  let p := c.toPrepared
  let fresh ← Witnesses.checked T.ready [fn.rename .fresh,input,input]
  let ext := Extends.fresh T p.tail.built fresh.toPrepared.tail.item
  let moved := Saved.rename T.ready ext p.item p.head
  -- Run before requesting either instruction tree. The new slot contains
  -- B 0, whereas the old capture at its new position contains B 1.
  let applyMoved (j : Nat) : Option Nat := do
    let .fn g body ← (Native.run 30 [.node "B" 0 [],.node "B" 1 []] (moved.val.fragment.build Native.values)).toOption
      | none
    let .node "B" i [] ← (Native.run 30 (.node "B" j [] :: g) body).toOption
      | none
    return i
  guard (applyMoved 0 == some 1 && applyMoved 1 == some 0)
  return shape moved.val 1 && shape fresh.toPrepared.head.val 1

#guard shift == some true
-- Exchanging two names permutes a returned capture. The lambda argument
-- stays in slot zero when its body is entered.
private def exchangeReturn : Option Bool := do
  let ⟨_,log⟩ ← table
  let T := log.tabled.table.2
  let captured := { fn with body := some (.lam .many many B (.var 1)) }
  let c ← Witnesses.checked T.ready (captured :: pairOver [] input input)
  let p := c.toPrepared
  have first := p.tail.tail.item
  let moved := Saved.rename T.ready (Extends.exchange T .nil first first) p.item p.head
  return Direct.result p.head.val.head 1 == .slot 0 &&
    Direct.result moved.val.head 1 == .slot 1 &&
    Direct.demand moved.val.cost == [false,true]

#guard exchangeReturn == some true

-- Runtime demand alone would drop the second charge.
private def mixed := Sparse.some 0 1 (.some 0 (YutaUsage.Grant.erased).weight .none)
#guard Direct.demand (mixed.reindex .exchange 0) == [false,true]
#guard ((mixed.reindex .exchange 0).den 0).get 0 == .once

end Tests.CodeTransport
