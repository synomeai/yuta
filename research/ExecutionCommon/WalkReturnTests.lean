import WalkReturn
import FlowTests
namespace WalkEmit.Return.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Pop Arena.OriginDrop
def off := Expr.intro "Bit" 0 []
def on := Expr.intro "Bit" 1 []
def retainCase := Expr.elim "Bit" [[],[]] (.lam .many .index bit bit) [.var 0,off] (.var 0)
def clone := Expr.pack Arena.Tests.pair (.var 0) (.var 0)
def capture := Expr.lam .once .index A (.var 1)
def probe (t ty : Expr) (tag := 0) := do
  let k ← bitD
  let some (.intro name _ _) := (WalkEmit.compile k off bit).map (fun o =>
    (WalkEmit.program o).entry.headD .unit) | none
  let q ← WalkEmit.Return.compile k bit t ty
  let row : Arena.Row := (.node name tag,[])
  let out ← fresh q (Arena.Pop.push ⟨0,[]⟩ row) row [loan 0] 1024
  let [⟨_,.ptr j⟩,tail] := out.stack | none
  if tail != loan 0 then none else
    let val ← Arena.Pop.get out.store.rows j
    return (q.leave,j,val.1,val.2.map Slot.val,out.store.rows.map Prod.fst)

-- Number 0 is the continuation's sentinel. The fresh argument is 1.
#guard match probe (.var 0) bit with
  | some (.plain,1,.node _ 0,[],[1,0]) => true
  | _ => false
#guard [0,1].all fun tag => match probe (invert (.var 0)) bit tag with
  | some (.direct,2,.node _ j,[],[2,0]) => j == 1 - tag
  | _ => false
#guard match probe retainCase bit with
  | some (.plain,1,.node _ 0,[],[1,0]) => true
  | _ => false
-- Even when this branch returns a new leaf, the other branch can return
-- the argument. A single static exit must keep it.
#guard match probe retainCase bit 1 with
  | some (.plain,2,.node _ 0,[],[2,1,0]) => true
  | _ => false
#guard match probe clone Arena.Tests.pair with
  | some (.plain,2,.pair,[.ptr 1,.ptr 1],[2,1,0]) => true
  | _ => false
#guard match probe capture (.pi .once .index A bit) with
  | some (.plain,2,.fn ..,[.ptr 1],[2,1,0]) => true
  | _ => false
#guard match probe on bit with
  | some (.direct,2,.node _ 1,[],[2,0]) => true
  | _ => false
#guard (probe (.var 0) Arena.Tests.pair).isNone
#guard (probe (.var 1) bit).isNone

def choosePair := Expr.elim "Bit" [[],[]] (.lam .many .index bit Arena.Tests.pair)
    [.pack Arena.Tests.pair off on,.pack Arena.Tests.pair on off] (.var 0)
#guard [0,1].all fun tag => match probe choosePair Arena.Tests.pair tag with
  | some (.direct,4,.pair,[.ptr 3,.ptr 2],[4,3,2,0]) => true
  | _ => false


def numbers := d.push (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child linear []],[]⟩]⟩ none)
def predN := Expr.elim "N" [[],[false]] (.lam .many .index nty nty)
  [z,.lam .once linear nty (.var 0)] (.var 0)

def fieldResult (body : Expr) := do
  let k ← numbers
  let some (.intro name _ _) := (WalkEmit.compile k z nty).map (fun o =>
    (WalkEmit.program o).entry.headD .unit) | none
  let q ← WalkEmit.Return.compile k nty body nty
  let old := Arena.Pop.push ⟨0,[]⟩ (.node name 0,[])
  let y ← fresh q old (.node name 1,[⟨linear,.ptr 0⟩]) [] 1024
  let [⟨_,.ptr j⟩] := y.stack | none
  let row ← Arena.Pop.get y.store.rows j
  return (q.leave,j,row.1,y.store.rows.map Prod.fst)

-- The field at 0 escapes. The parent at 1 does not. A temporary closure at
-- 2 is outside the remit of this single-owner exit.
#guard match fieldResult predN with
  | some (.direct,0,.node _ 0,[2,0]) => true
  | _ => false

def foldInput := Expr.elim "N" [[],[true]] (.lam .many .index nty nty)
  [z,.lam .once .index nty (.lam .once linear nty (.var 0))] (.var 0)
#guard match fieldResult foldInput with
  | some (.direct,j,.node _ 0,ids) => ids.contains j && !ids.contains 1
  | _ => false
#guard natD.any fun k => (WalkEmit.Return.compile k nty predN nty).isNone

-- A closed definition under the fresh binder must be shifted by one.
#guard Id.run do
  let some k := bitD | return false
  let some d' := k.push (.const "fixedBit" ⟨reuse,bit⟩ (some on)) | return false
  let some q := WalkEmit.Return.compile d' bit (.global "fixedBit") bit | return false
  return q.leave == .direct

end WalkEmit.Return.Tests
