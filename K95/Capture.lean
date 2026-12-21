import K95.Preflight
namespace Yuta.K95.Capture
open K92

variable {m : List Bool} {g : List Val} {i : Nat}
theorem kept (h : m[i]? = some true) :
    (retain m g)[i]? = g[i]? := by
  have a : m.any id = true := List.any_eq_true.mpr ⟨true,List.mem_of_getElem? h,rfl⟩
  rw [retain,ite_eq_left a,List.getElem?_zipWith,h]
  cases g[i]? <;> rfl

theorem dropped (h : m[i]? ≠ some true) :
    ((retain m g)[i]?).getD .empty = .empty := by
  unfold retain
  split
  · rw [List.getElem?_zipWith]
    cases z : m[i]? with
    | none => rfl
    | some x => cases x with
      | false => cases g[i]? <;> rfl
      | true => contradiction
  · simp

theorem required {u : Uses} {x} (h : u[i]? = some x) (a : x.2.get 1 ≠ 0) :
    (retain (runtimeMask u) g)[i]? = g[i]? := by
  apply kept
  simp [runtimeMask,h,a]

theorem erasedOnly {u : Uses} {x} (h : u[i]? = some x) (a : x.2.get 1 = 0) :
    ((retain (runtimeMask u) g)[i]?).getD .empty = .empty := by
  apply dropped
  simp [runtimeMask,h,a]

-- Reads of retained positions are unchanged under any additional binders.
theorem underBinders (localValues : List Val) (h : m[i]? = some true) :
    (localValues ++ retain m g)[localValues.length+i]? =
    (localValues ++ g)[localValues.length+i]? := by
  simp [List.getElem?_append_right,kept h]

end Yuta.K95.Capture
