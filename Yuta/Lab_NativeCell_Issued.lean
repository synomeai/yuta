import Yuta.Lab_NativeCell_Graph

namespace AutoRegion.Joint.Closure.Native
open Yuta.Term Yuta.Admission

/-- The observer consumes the result. It returns raw addresses and the
ordered child indices decoded independently from native constructors. -/
@[extern "native_observe"] opaque observe : Result → IO (List Nat × Array (List Nat))

def edges (h : Heap) := h.map (fun b => b.children.filterMap id)

abbrev Matches (n : Nat) (expected : Array (List Nat)) (x : List Nat × Array (List Nat)) :=
  x.1.Nodup ∧ x.1.length = n ∧ x.2 = expected

example : ¬ Matches 2 #[[],[0]] ([4,4],#[[],[0]]) := by decide
example : ¬ Matches 2 #[[],[0,0]] ([4,5],#[[],[0]]) := by decide
example : ¬ Matches 2 #[[],[0]] ([4],#[[],[0]]) := by decide

def inspect {D : Fams} {t : Expr} (T : Table D) (p : IssuedRun.Runnable D t) :
    IO {x : List Nat × Array (List Nat) //
      let h := (IssuedRun.execute T.ready p).2
      x.1.length = (raw T p).2.size ∧ (History x.1 h.size ∧ Corresponds h (x.1.take h.size)) ∧
      x.2 = edges h} := do
  let v := raw T p
  let n := v.2.size
  let r : Result := (v.1,v.2.shrink (max (#[] : Heap).size (limit v.1)))
  have same : r = IssuedRun.execute T.ready p := rfl
  let expected := edges r.2
  let x ← observe r
  if ok : Matches n expected x then
    return ⟨x,ok.2.1,observed T p ok.1 ok.2.1,by rw [← same]; exact ok.2.2⟩
  else throw (IO.userError "native address or edge mismatch")

def trial (d : Surface.Kernel) (t : Expr) (expected : Array (List Nat)) (dropped : Nat := 0) : IO Unit := do
  match IssuedRun.check d (d.entry t) with
  | .error e => throw (IO.userError e)
  | .ok p =>
    let x ← inspect d.log.tabled.table.2 p
    let y ← observe (IssuedRun.execute d.log.tabled.table.2.ready p)
    unless x.val.2 == expected && x.val.1.length == expected.size + dropped &&
        y.1.length == x.val.1.length && y.2 == x.val.2 && y.1.Nodup do
      throw (IO.userError s!"peak={x.val.1.length} edges={x.val.2}")
    IO.println s!"peak={x.val.1.length} kept={expected.size} dropped={dropped}"

private def tree (bit one : Expr) : Nat → Expr × Expr × Array (List Nat)
  | 0 => (bit,one,#[[]])
  | n+1 =>
    let (ty,value,rows) := tree bit one n
    let pair := Expr.sigma .reuse .reuse ty ty
    let k := rows.size
    (pair,.pack pair value value,
      (rows ++ rows.map (fun row => row.map (· + k))).push [k-1,2*k-1])

def trials : IO Unit := do
  let some d := (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
    | throw (IO.userError "signature")
  let bit := Expr.fam "B" []
  let one := Expr.intro "B" 1 []
  let zero := Expr.intro "B" 0 []
  let many := YutaUsage.Grant.reuse
  let ty := Expr.sigma many many bit bit
  let pair := Expr.pack ty one zero
  let (_,big,rows) := tree bit one 4
  trial d big rows
  let (half,_,left) := tree bit one 3
  trial d (.split big half (.var 1)) left 16
  trial d pair #[[],[],[0,1]]
  trial d (.split pair bit (.var 1)) #[[]] 2
  trial d (.split pair bit (.var 0)) #[[],[]] 1
  trial d (.pack (.sigma many many ty bit) pair one) #[[],[],[0,1],[],[2,3]]
  trial d (.app (.lam .once many bit (.pack ty (.var 0) (.var 0))) one) #[[],[],[1,1]]
  trial d (.app (.lam .once many bit (.lam .many many bit (.var 1))) one) #[[],[],[1]]
  let some nat := (default : Surface.Kernel).push
    (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none)
    | throw (IO.userError "recursive signature")
  trial nat (.intro "N" 1 [.intro "N" 1 [.intro "N" 0 []]]) #[[],[0],[1]]

end AutoRegion.Joint.Closure.Native

def main := AutoRegion.Joint.Closure.Native.trials
