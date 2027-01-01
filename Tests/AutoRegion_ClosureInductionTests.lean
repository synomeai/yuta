import Yuta.Ownership_AutoRegion_JointInitialSequence
import Tests.Witnesses

namespace AutoRegion.Joint.Closure.IssuedRun.InductionTests
open Yuta.Term Yuta.Term.Expr Yuta.Admission Surface.Machine
private abbrev many : YutaUsage.Grant := .reuse

private def forward (a b : Expr) : Expr :=
  .lam .once many a (.lam .once many b (.var 0))

-- A field can point into the caller, and a shared base can be returned
-- at arbitrary depth. Neither can be promoted by the inductive rule.
example (a b : Expr) : ¬ FreshArms [[],[true]] [.var 0, forward a b] := by
  intro h
  have bad := h 0 [] (.var 0) rfl rfl
  contradiction

example (a b : Expr) : ¬ FreshArms [[true]] [.lam .once many a (.lam .once many b (.var 1))] := by
  intro h
  have bad := h 0 [true] (.lam .once many a (.lam .once many b (.var 1))) rfl rfl
  contradiction

private def usesFold {D S u z} : Start.Sequence D S u z → Bool
  | .last _ => false
  | @Start.Sequence.more _ _ t _ _ _ _ tail _ => Route.isFold t || usesFold tail

private def test (depth : Nat) (mode : YutaUsage.Grant) (borrow := false) : E (Nat × Nat × Nat × Nat) := do
  let some d := (default : Surface.Kernel).push
    (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none) | throw "signature"
  let .fam key [] := d.entry (.fam "N" []) | throw "family"
  let n := fam key []
  let zero := intro key 0 []
  let succ := fun x => intro key 1 [x]
  let ty := sigma lin lin n n
  let subject := (List.range depth).foldl (fun t _ => succ t) zero
  let pair := Expr.pack ty zero (succ zero)
  let t := elim key [[],[true]] (.lam .many .index n ty)
    [if borrow then .var 0 else pair, forward n ty] subject
  let ok := d.log.tabled.table.2.ready
  let body := Expr.split (.var 0) ty (.pack ty (.var 0) (.var 1))
  let inputs := if borrow then [(many,pair)] else []
  let ⟨_,c⟩ ← Start.build d (inputs ++ [(mode,t)]) body
  unless usesFold c do throw "missed two-arm fold"
  let (some p,h) := Start.run ok c | throw "absent"
  let some (.pair true true (some x) (some y)) := h[p]? | throw "missing"
  if mode == many || borrow then
    let some (.pair true true (some u) (some w)) := h[p-1]? | throw "lost input"
    unless u == y && w == x do throw "input overwritten"
  return (p,h.size,x,y)

-- (result address, cell count, first child, second child). At depth
-- three the linear continuation overwrites cell 13. Reuse appends 14.
#guard (test 0 lin).toOption == some (4,5,3,1)
#guard (test 1 lin).toOption == some (7,8,6,4)
#guard (test 3 lin).toOption == some (13,14,12,10)
#guard (test 3 many).toOption == some (14,15,12,10)
#guard (test 3 lin true).toOption == some (4,5,2,0)
-- Identical eliminator and continuation for both base tags. The
-- pre-existing pair at 2 must survive even when its alias is linear.
private def mixed (depth : Nat) (fresh : Bool) (mode : YutaUsage.Grant)
    (fork := false) (arity := 2) (chosen := 0) : E (Nat × Nat × Nat × Nat) := do
  let some d := (default : Surface.Kernel).push
    (.data "M" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩,⟨[.child many []],[]⟩,
      ⟨List.replicate arity (.child many []),[]⟩]⟩ none) | throw "signature"
  let .fam key [] := d.entry (.fam "M" []) | throw "family"
  let n := fam key []
  let ty := sigma lin lin n n
  let pair := Expr.pack ty (.intro key 0 []) (.intro key 1 [])
  let initial := intro key (if fresh then 1 else 0) []
  let subject := (List.range depth).foldl (fun v _ => intro key 2 [v]) initial
  let others := intro key (if fresh then 0 else 1) []
  let subject := if fork then intro key 3
    ((List.range arity).map fun i => if i == chosen then subject else others) else subject
  let field := lam .once many n
  let ih := lam .once many ty
  let pick := (List.range arity).foldl (fun arm _ => field (ih arm))
    (.var (2 * (arity - chosen - 1)))
  let t := elim key [[],[],[true],List.replicate arity true] (.lam .many .index n ty)
    [.var 1,pair,forward n ty,pick] (.var 0)
  let body := Expr.split (.var 0) ty (.pack ty (.var 0) (.var 1))
  let ⟨_,c⟩ ← Start.build d [(many,pair),(many,subject),(mode,t)] body
  unless usesFold c do throw "missed general fold"
  let (some p,h) := Start.run d.log.tabled.table.2.ready c | throw "absent"
  let some (.pair true true (some 0) (some 1)) := h[2]? | throw "overwrote capture"
  let some (.pair true true (some x) (some y)) := h[p]? | throw "missing"
  return (p,h.size,x,y)

-- Both children run. Only the first child's result is returned.
#guard (mixed 2 false lin true).toOption == some (8,9,1,0)
#guard (mixed 2 false many true).toOption == some (8,9,1,0)
#guard (mixed 2 true lin true).toOption == some (16,17,15,14)
#guard (mixed 2 true many true).toOption == some (17,18,15,14)
#guard (mixed 0 false lin).toOption == some (4,5,1,0)
#guard (mixed 0 true lin).toOption == some (6,7,5,4)
#guard (mixed 0 true many).toOption == some (7,8,5,4)
#guard (mixed 3 false lin).toOption == some (7,8,1,0)
#guard (mixed 3 false many).toOption == some (7,8,1,0)
#guard (mixed 3 true lin).toOption == some (15,16,14,13)
#guard (mixed 3 true many).toOption == some (16,17,14,13)

-- Last, middle, and eighth child. Every sibling takes the opposite exit.
#guard (mixed 2 true lin true 2 1).toOption == some (18,19,17,16)
#guard (mixed 2 true many true 2 1).toOption == some (19,20,17,16)
#guard (mixed 2 false lin true 2 1).toOption == some (8,9,1,0)
#guard (mixed 2 true lin true 3 1).toOption == some (19,20,18,17)
#guard (mixed 2 true many true 3 1).toOption == some (20,21,18,17)
#guard (mixed 2 false lin true 3 1).toOption == some (9,10,1,0)
#guard (mixed 2 true lin true 12 7).toOption == some (40,41,39,38)
#guard (mixed 2 true many true 12 7).toOption == some (41,42,39,38)
#guard (mixed 2 false lin true 12 7).toOption == some (18,19,1,0)

-- Same typed fold for both base tags. Check that the local binding
-- actually chose the continuation rule before inspecting its heap.
private def routed (depth : Nat) (fresh : Bool) (capture mode : YutaUsage.Grant)
    (both := false) : E (Nat × Nat × Nat × Nat) := do
  let some d := (default : Surface.Kernel).push
    (.data "Fold" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩ none) | throw "signature"
  let .fam key [] := d.entry (.fam "Fold" []) | throw "family"
  let n := fam key []
  let ty := sigma lin lin n n
  let pair := Expr.pack ty (.intro key 0 []) (.intro key 1 [])
  let base := intro key (if fresh then 1 else 0) []
  let subject := (List.range depth).foldl (fun v _ => intro key 2 [v]) base
  let t := elim key [[],[],[true]] (.lam .many .index n ty)
    [.var 1,if both then .var 1 else pair,lam .once .index n (.lam .once lin ty (.var 0))] (.var 0)
  let body := Expr.split (.var 0) ty (.pack ty (.var 0) (.var 1))
  let ⟨_,c⟩ ← Start.build d [(capture,pair),(many,subject),(mode,t)] body
  unless usesFold c do throw "missed fold"
  let (some p,h) := Start.run d.log.tabled.table.2.ready c | throw "absent"
  if capture == many then
    let some (.pair true true (some 0) (some 1)) := h[2]? | throw "overwrote capture"
  let some (.pair true true (some x) (some y)) := h[p]? | throw "missing"
  return (p,h.size,x,y)

#guard (routed 0 false many lin).toOption == some (4,5,1,0)
#guard (routed 0 true many lin).toOption == some (6,7,5,4)
#guard (routed 64 false many lin).toOption == some (68,69,1,0)
#guard (routed 64 true many lin).toOption == some (198,199,197,196)
#guard (routed 3 false many lin).toOption == some (7,8,1,0)
#guard (routed 3 true many lin).toOption == some (15,16,14,13)
#guard (routed 3 true many many).toOption == some (16,17,14,13)
#guard (routed 3 false lin lin true).toOption == some (2,7,1,0)

-- The ordinary field between the children adds one binder. The first
-- IH is at slot three. The second child evaluates the opposite exit.
private def interleaved (fresh : Bool) (mode : YutaUsage.Grant) : E (Nat × Nat) := do
  let some d := (default : Surface.Kernel).push
    (.data "Unit" true false ⟨[],[⟨[],[]⟩]⟩ none) | throw "unit"
  let some d := d.push (.data "Fork" true false
    ⟨[],[⟨[],[]⟩,⟨[],[]⟩,⟨[.child many [],.stored ⟨many,.fam "Unit" []⟩,.child many []],[]⟩]⟩ none)
    | throw "fork"
  let .fam key [] := d.entry (.fam "Fork" []) | throw "family"
  let u := d.entry (.fam "Unit" [])
  let n := fam key []
  let ty := sigma lin lin n n
  let pair := Expr.pack ty (.intro key 0 []) (.intro key 1 [])
  let base := fun (b : Bool) => intro key (if b then 1 else 0) []
  let subject := intro key 2 [base fresh,d.entry (.intro "Unit" 0 []),base (!fresh)]
  let bind := lam .once many
  let arm := bind n (bind ty (bind u (bind n (bind ty (.var 3)))))
  let t := elim key [[],[],[true,false,true]] (.lam .many .index n ty) [.var 1,pair,arm] (.var 0)
  let body := Expr.split (.var 0) ty (.pack ty (.var 0) (.var 1))
  let ⟨_,c⟩ ← Start.build d [(many,pair),(many,subject),(mode,t)] body
  unless usesFold c do throw "missed interleaved fold"
  let (some p,h) := Start.run d.log.tabled.table.2.ready c | throw "absent"
  let some (.pair true true (some 0) (some 1)) := h[2]? | throw "overwrote capture"
  return (p,h.size)

#guard (interleaved true lin).toOption == some (11,12)
#guard (interleaved true many).toOption == some (12,13)
#guard (interleaved false lin).toOption == some (7,8)

-- The same linear binder may be backed by a borrow or by a real ticket.
-- The second exit spends the same input by storing both children in a new node.
private def three (owner : YutaUsage.Grant) (fresh : Bool) : E (Nat × Nat × Nat × Nat) := do
  let some d := (default : Surface.Kernel).push
    (.data "Chain" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩ none) | throw "signature"
  let .fam key [] := d.entry (.fam "Chain" []) | throw "family"
  let some d := d.push
    (.data "Tree" true false ⟨[],[⟨[],[]⟩,⟨[.child lin [],.child lin []],[]⟩]⟩ none) | throw "tree"
  let .fam tree [] := d.entry (.fam "Tree" []) | throw "family"
  let n := fam key []
  let node := fam tree []
  let ty := sigma lin lin node node
  let leaf := intro tree 0 []
  let pair := Expr.pack ty leaf leaf
  let base := intro key (if fresh then 1 else 0) []
  let subject := (List.range 3).foldl (fun v _ => intro key 2 [v]) base
  let merge := Expr.split (.var 1) node (.intro tree 1 [.var 1,.var 0])
  let t := elim key [[],[],[true]] (.lam .many .index n ty)
    [.var 1,.pack ty merge leaf,lam .once .index n (.lam .once lin ty (.var 0))] (.var 0)
  let body := Expr.split (.var 0) ty (.pack ty (.var 0) (.var 1))
  let ⟨_,c⟩ ← Start.build d [(owner,pair),(lin,.var 0),(many,subject),(lin,t)] body
  let (some p,h) := Start.run d.log.tabled.table.2.ready c | throw "absent"
  if owner == many then
    let some (.pair true true (some 0) (some 1)) := h[2]? | throw "overwrote capture"
  let some (.pair true true (some x) (some y)) := h[p]? | throw "missing"
  return (p,h.size,x,y)

#guard (three lin false).toOption == some (2,7,1,0)
#guard (three many false).toOption == some (7,8,1,0)
#guard (three lin true).toOption == some (15,16,14,13)
#guard (three many true).toOption == some (15,16,14,13)

-- A stored definition carries the same decision through the module loader.
private def stored (mode : YutaUsage.Grant) : Option (Nat × Nat × Nat) := do
  let d ← (default : Surface.Kernel).push
    (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none)
  let n := fam "N" []
  let zero := intro "N" 0 []
  let one := intro "N" 1 [zero]
  let ty := sigma lin lin n n
  let t := elim "N" [[],[true]] (.lam .many .index n ty)
    [.pack ty zero one,forward n ty] one
  let k ← d.push (.const "saved" ⟨mode,ty⟩ (some t))
  let call ← k.compileCall (.split (.global "saved") ty (.pack ty (.var 0) (.var 1))) ty
  if ok : k.isClosed then
    let r := runClosed call (k.isClosed_iff.mp ok)
    let (some p,h) := r.value | none
    return (p,h.size,r.peak)
  else none

#guard stored lin == some (7,8,8)
#guard stored many == some (8,9,9)

-- A stored recursive declaration can return a shared global or a fresh pair.
private def storedMixed (mode : YutaUsage.Grant) (fresh : Bool) (extra : Bool := false) : Option (Nat × Nat) := do
  let d ← (default : Surface.Kernel).push
    (.data "M" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none)
  let n := fam "M" []
  let ty := sigma lin lin n n
  let pair := Expr.pack ty (intro "M" 0 []) (intro "M" 1 [])
  let d ← d.push (.const "shared" ⟨many,ty⟩ (some pair))
  let base := intro "M" (if fresh then 1 else 0) []
  let t := elim "M" [[],[],[true]] (.lam .many .index n ty)
    [.global "shared",pair,forward n ty] (intro "M" 2 [base])
  let k ← d.push (.const "saved" ⟨mode,ty⟩ (some t))
  -- Demand skips this global but retains its slot. A local binding at
  -- the same mode is eager even when the body ignores it.
  let k ← k.push (.const "unused" ⟨many,ty⟩ (some pair))
  let table := k.log.tabled.table.2
  let body := Expr.split (.var (if extra then 1 else 0)) (k.entry ty) (.pack (k.entry ty) (.var 0) (.var 1))
  let bindings := [(lin,k.entry (.global "saved"))] ++
    (if extra then [(many,k.entry (intro "M" 0 []))] else [])
  let ⟨u,c⟩ ← (Start.check table.ready body k.module.known bindings).toOption
  let .isTrue paid := budgetR k.module.scope.frame u | none
  if ok : k.isClosed then
    let (some p,h) := executeSequence table k.module (k.isClosed_iff.mp ok) c paid | none
    let some (.pair true true (some 0) (some 1)) := h[2]? | none
    let some (.pair true true (some x) (some y)) := h[p]? | none
    let some (.node _ 1 []) := h[x]? | none
    let some (.node _ 0 []) := h[y]? | none
    return (p,h.size)
  else none

#guard storedMixed lin false == some (3,4)
#guard storedMixed many false == some (3,4)
#guard storedMixed lin true == some (9,10)
#guard storedMixed many true == some (10,11)

#guard storedMixed lin true true == some (9,11)
#guard storedMixed lin false true == some (4,5)

-- Field, IH, field, IH. The choice must work for either IH, including
-- immediate substitution, and must never promote either field.
private def two (index : Nat) : E Bool := do
  let some d := (default : Surface.Kernel).push
    (.data "Tree" true false ⟨[],[⟨[],[]⟩,⟨[.child many [],.child many []],[]⟩]⟩ none)
    | throw "signature"
  let .fam key [] := d.entry (.fam "Tree" []) | throw "family"
  let ty := fam key []
  let leaf := intro key 0 []
  let bind := lam .once many ty
  let arm := bind (bind (bind (bind (.app (bind (.var 0)) (.var index)))))
  let t := elim key [[],[true,true]] (.lam .many .index ty ty)
    [leaf,arm] (.intro key 1 [leaf,leaf])
  let q ← Direct.issue d.log.tabled.table.2.ready .empty t
  let relay := if index % 2 == 0 then Relay.child (1-index/2) else Relay.exit .unknown
  unless q.output.relays == [.exit .fresh,relay] do throw "wrong binder"
  return q.output.freshElim

#guard (two 0).toOption == some true
#guard (two 1).toOption == some false
#guard (two 2).toOption == some true
#guard (two 3).toOption == some false
end AutoRegion.Joint.Closure.IssuedRun.InductionTests
