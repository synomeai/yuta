import Yuta.Surface_IRCheck
import Yuta.Surface_WasmMemory_Forest

namespace Surface.Wasm.Memory.Path

variable {c t : IR.Check.Context} {v j off : Nat} {key : String} {p : Operand}
  {xs : List Operand} {k : IR.Kind}

theorem checked_tag (ok : IR.Check.assignment c v (.tag p) = .ok t) :
    ∃ name, c.info.matchesData.lookup v = some name ∧
      (IR.Check.has c (.data name true) p || IR.Check.has c (.data name false) p) = true := by
  unfold IR.Check.assignment at ok
  split at ok <;> try contradiction
  simp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp_all

theorem checked_make (ok : IR.Check.assignment c v (.make (.const j::xs) (some key)) = .ok t) :
    ∃ row, (c.shapes.lookup key).bind (·[j]?) = some row ∧ row ≠ [] ∧
      c.info.cells.lookup v = some (key,j,xs.length+1) ∧ row.length = xs.length := by
  unfold IR.Check.assignment at ok
  split at ok <;> try contradiction
  simp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp_all
  unfold IR.Check.transfer at ok
  split at ok <;> try contradiction
  next h => simp [IR.Check.accepts] at h; exact h.1.1

theorem checked_field {tag arm i : Nat}
    (table : c.info.tables.lookup v = none)
    (field : c.info.fields.lookup v = some (tag,arm,i))
    (ok : IR.Check.load c v k p off 8 = true) :
    ∃ name, c.info.matchesData.lookup tag = some name ∧ c.arms.lookup (.var tag) = some arm ∧
      (c.tags.lookup tag == some p) = true ∧ off = 8*(i+1) ∧
      (((c.shapes.lookup name).bind (·[arm]?)).bind (·[i]?) == some k) = true := by
  cases h : c.info.matchesData.lookup tag <;> simp [IR.Check.load,table,field,h] at ok ⊢
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem immediate_lt {defs : Pool.Shapes} {start : Nat}
    (limitRows : ∀ rows, defs.lookup key = some rows → rows.length ≤ start)
    (ok : Pool.immediate defs key j = true) : j < start := by
  cases h : defs.lookup key with
  | none => simp [Pool.immediate,h] at ok
  | some rows =>
    have b := limitRows rows h
    apply Nat.lt_of_not_ge
    intro bad
    simp [Pool.immediate,h,List.getElem?_eq_none (show rows.length ≤ j by omega)] at ok

end Surface.Wasm.Memory.Path
