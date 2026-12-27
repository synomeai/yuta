import Yuta.Surface.Approval
open UK2 UK3 OneContext
open YutaUsage (Mode)

def ensure (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def checked {α} (x : Option α) (msg : String) : IO α :=
  match x with
  | some a => pure a
  | none => throw (IO.userError msg)

def U := Expr.univ 0
def higher := Expr.univ 1
def other := Expr.pi .many .index U U

def emptyD : Fams := {sig := {}}
theorem table : Table emptyD := (Log.nil).tabled.table.2
def buildItems (xs : List Item) : Option (Module emptyD) :=
  xs.foldlM (fun m i => m.push table.ready i) .empty
def accepts (m : Module emptyD) (t a : Expr) : Bool :=
  match termR table.ready m.known t a with
  | .isTrue _ => true
  | .isFalse _ => false

def counterexamples : IO Unit := do
  let a ← checked (buildItems [⟨.index,higher,some U⟩]) "out"
  let p ← checked (buildItems [⟨.index,higher,some other⟩,⟨.index,higher,none⟩]) "is"
  let link := linkAll table a p.items p.built
  let l ← checked (link [some 1,none]) "out of range"
  let m ← checked (link [some 0,none]) "in range"
  let v := fun j => a.scope.sub (a.items.length-1-j)
  let get := fun (r : Linked emptyD p.items) => r.out.scope.sub (r.ren.to 0)
  ensure (v 1 == v 0 && get l == other && get m == U && get l != get m) "coherent"
  IO.println s!"coherent: inputs equal, outputs {reprStr (get l)} vs {reprStr (get m)}"
  for mode in [Mode.pass .linear,.pass .erased,.index] do
    let b ← checked (buildItems [⟨mode,higher,some U⟩]) "mode"
    let z ← checked (linkAll table b [] .nil []) "client"
    ensure (accepts .empty U higher && accepts z.out U higher == (mode == .index)) "budget"
    IO.println s!"client: {reprStr mode} before=true after={accepts z.out U higher}"
  for f in [[],[some 0],[some 0,some 98,some 99]] do
    let z ← checked (link f) "length"
    ensure (z.out.items.all (·.body.isSome) == !f.isEmpty) "whole"
  let q ← checked (buildItems [⟨.index,higher,none⟩,⟨.index,higher,some other⟩,
    ⟨.index,higher,some (.var 1)⟩]) "mixed"
  let x ← checked (linkAll table a q.items q.built [some 100,some 1,some 0]) "mixed A"
  let h' := q.built.grow (Larger.refl _) Log.nil.tabled.table.1.known table.ready.tidy
  let y ← checked (linkAll ⟨table.ready,table.plain,table.closed⟩ a q.items h' [none,none,some 0]) "mixed B"
  for i in [:3] do
    ensure (x.out.scope.sub (x.ren.to i) == y.out.scope.sub (y.ren.to i)) "ignored"
  let r ← checked (buildItems [⟨.copied,U,none⟩,⟨.index,.var 0,none⟩,⟨.index,higher,none⟩,
    ⟨.index,higher,some U⟩,⟨.copied,.pi .many .index U U,none⟩]) "apart"
  ensure ([0,2,3,4].map r.scope.sub == [0,1,2,3].map Expr.var) "apart"
  -- 同じ引数を渡しても、頭が別の型族なら変換で等しくならない。
  let family : Item := ⟨.copied,.pi .many .index U U,none⟩
  let s ← checked (buildItems [family,family,⟨.copied,U,none⟩,
    ⟨.pass .reuse,.app (.var 2) (.var 0),none⟩]) "applications"
  ensure (accepts s (.var 0) (.app (.var 3) (.var 1)) &&
    !accepts s (.var 0) (.app (.var 2) (.var 1))) "copied family"
  IO.println "lengths, mixed entries, distinct holes, applied families OK"

def main : IO Unit := counterexamples
