import ActionParallel
import Yuta.Surface.Kernel

namespace Yuta.Admission.Actions
open Yuta.Term Yuta.Metatheory Surface.Machine

/-- The input module has already been checked. Neither this function nor
its generated code calls the reference term checker. -/
def compile (d : Surface.Kernel) (t a : Expr) :
    Option (Issuance d.fams d.module.scope (d.entry t) (d.entry a)) :=
  if fixedAt 0 t && fixedAt 0 a then
    check d.log.tabled.table.2.ready d.module.known (d.entry t) (d.entry a)
  else none

theorem accepted (d : Surface.Kernel) (t a : Expr) :
    (compile d t a).isSome = d.accepts t a := by
  apply Bool.eq_iff_iff.mpr
  rw [Surface.Kernel.accepts_iff]
  unfold compile
  split
  · rename_i e
    rw [and_iff_right e]
    exact spec d.log.tabled.table.2.ready d.module.known _ _
  · simp_all

/-- Return the code and the direct consumption instruction together.
The optional index describes a logical name, not a physical free. -/
def emit (d : Surface.Kernel) (t a : Expr) : Option (Code × Option Nat) :=
  (compile d t a).map fun r => (r.code,d.module.scope.consume (d.entry t))

theorem emitOK {d : Surface.Kernel} {t a : Expr} {c : Code} {p : Option Nat}
    (hit : emit d t a = some (c,p)) :
    d.accepts t a = true ∧ Emits d.fams.sig d.module.scope
      (d.module.scope.names.map (·.live)) (d.entry t) c ∧
    ∃ u, TermOK d.fams d.module.scope (d.entry t) (d.entry a) u ∧
      ∀ i, p = some i → c.takes i ∧ Last u i ∧
        ∃ v, u = plus (delta i) v ∧ (v i).get 1 = .none := by
  unfold emit at hit
  cases h : compile d t a with
  | none => rw [h] at hit; cases hit
  | some r =>
    rw [h] at hit
    cases hit
    exact ⟨by rw [← accepted,h]; rfl,r.output.emits _,_,r.valid,fun _ => r.direct⟩

#print axioms accepted
#print axioms emitOK
end Yuta.Admission.Actions
