import Yuta.Surface.Reader

/-! 記録と核の型の照合に成功した行だけを次に渡す。 -/
namespace Surface.Reread
open UK2
attribute [local csimp] UK2.Shared.comparison_eq

namespace RecordTable
local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)
deriving instance DecidableEq for RecordInput

structure Row where
  key : RecordInput
  valid : key.check = .ok true

abbrev Rows := Std.HashMap String Row

def find (rows : Rows) (k : String) (i : RecordInput) : Option {r : Row // r.key = i} := do
  let r ← rows[k]?
  if h : r.key = i then some ⟨r,h⟩ else none

def test (rows : Rows) : RecordCheck := fun k i =>
  match find rows k i with
  | some _ => .ok true
  | none => i.check

theorem test_eq (rows) : test rows = directRecord := by
  funext k i
  unfold test directRecord
  split
  · rename_i r _; rw [← r.property,r.val.valid]
  · rfl

structure Batch where
  rows : Rows := {}
  hits : Nat := 0
  misses : Nat := 0

def prepare (old : Rows) (w : World) : Batch := Id.run do
  let globals := Index.groups UK2.Entry.name w.env.globals
  let mut batch : Batch := {}
  for (k,e) in w.fns do
    let .done f := e.state | continue
    let some entry := (globals.get f.key).head? | continue
    let i := recordInput w.defs [] f entry e.decl
    if let some r := find old k i then
      batch := {batch with rows := batch.rows.insert k r.val, hits := batch.hits+1}
    else
      batch := {batch with misses := batch.misses+1}
      match h : i.check with
      | .ok true =>
        batch := {batch with rows := batch.rows.insert k ⟨i,h⟩}
      | _ => pure ()
  return batch

#print axioms test_eq
end RecordTable

structure Memo where
  bodies : BodyTable.Rows := {}
  records : RecordTable.Rows := {}

def Memo.size (m : Memo) := m.bodies.size + m.records.size

structure Refresh where
  rows : Memo
  hits : Nat := 0
  misses : Nat := 0
  typeHits : Nat := 0
  typeMisses : Nat := 0

def Memo.refresh (m : Memo) (w : World) : Refresh :=
  let w := {w with defs := running w}
  let b := BodyTable.prepare m.bodies w
  let r := RecordTable.prepare m.records w
  ⟨⟨b.rows,r.rows⟩,b.hits,b.misses,r.hits,r.misses⟩

end Surface.Reread
