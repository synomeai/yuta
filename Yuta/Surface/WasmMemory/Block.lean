import Yuta.Surface.PoolSyntax
namespace Surface.Wasm.Memory.Path

theorem arm_ok {p : Ins → Bool} {cs : List (List Ins × List Operand)} {code : List Ins} {ys : List Operand} {j : Nat}
    (ok : armsOK p cs = true) (hit : cs[j]? = some (code,ys)) : blockOK p code = true := by
  induction cs generalizing j with
  | nil => simp at hit
  | cons b cs ih =>
    obtain ⟨c,xs⟩ := b
    rw [armsOK,Bool.and_eq_true] at ok
    cases j with
    | zero => cases hit; exact ok.1
    | succ => exact ih ok.2 hit

end Surface.Wasm.Memory.Path
