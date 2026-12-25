import Tests.Ready
import YutaRun.Guarantees

namespace Tests.Guarantees
open YutaCore YutaUsage YutaRun Meaning Readiness Binding YutaRun.Guarantees Tests.Ready

-- Keep the checked caller, input and expected answer fixed.
def returnsInput (v : Value) := v = x

theorem loopFits : Fits scope externalInput := by
  intro i
  match i with
  | 0 =>
    refine ⟨_,_,rfl,?_⟩
    intro v _ k
    left
    match k with
    | 0 | 1 => rfl
    | n+2 => exact cycle (n+1)
  | 1 | 2 | _+3 => rfl

theorem loop : Safe externalInput op ∧ Ensures externalInput op returnsInput ∧
    ¬ Halts externalInput op := by
  have s := (separate.mp (checked checks loopFits)).1
  have p : Ensures externalInput op returnsInput := fun v h => (stuck ⟨v,h⟩).elim
  exact ⟨s,p,fun h => stuck (let ⟨v,r,_⟩ := success.mpr ⟨s,p,h⟩; ⟨v,r⟩)⟩

-- A value can be supplied immediately even when calling it never returns.
example : Produces externalInput (.var (0 : Fin 3)) :=
  ⟨_,bad,rfl,.slot rfl rfl,rfl⟩

theorem loopNotReady : ¬ ∃ d, Ready d externalInput client (fun _ => call) := by
  intro h
  have t := (checked_ready_iff client (fun _ => call) (fun _ => op)
    (fun _ => scope) (fun _ => .data) (fun _ _ => rfl)
    (fun _ _ => ⟨checks,loopFits,rfl⟩)).mp h
  exact loop.2.2 (t 0 rfl)

-- Correct calling convention, but the body reads a nonexistent slot.
def broken := [Value.closure true (.slot 1) [],x,.absent]
theorem fault : ¬ Safe broken op ∧ Ensures broken op returnsInput ∧ Halts broken op := by
  have ne : eval 2 broken op ≠ timeout := by
    change (Except.error "invalid slot" : E Value) ≠ .error "execution budget exhausted"
    intro e
    injection e with e
    exact (by decide : "invalid slot" ≠ "execution budget exhausted") e
  have u : ¬ Safe broken op := by
    intro h
    rcases h 2 with e|⟨_,e⟩
    · exact ne e
    · contradiction
  refine ⟨u,?_,2,ne⟩
  intro v r
  exact (u ((success (P := fun _ => True)).mp ⟨v,r,trivial⟩).1).elim

-- A constant function meets the representation contract but violates the spec.
def wrong := [Value.closure true (.slot 1) [y],x,.absent]
theorem wrongFits : FitsEnv scope wrong := by
  intro i
  match i with
  | 0 => exact ⟨_,_,rfl,fun _ _ => ⟨y,.slot rfl rfl,rfl⟩⟩
  | 1 | 2 | _+3 => rfl

theorem wrongAnswer : Safe wrong op ∧ ¬ Ensures wrong op returnsInput ∧ Halts wrong op := by
  obtain ⟨s,_,t⟩ := success.mp (fundamental checks wrongFits)
  refine ⟨s,?_,t⟩
  intro h
  have e := h y (of_eval (k := 2) rfl)
  change y = x at e
  unfold y x at e
  injection e with _ e
  exact (by decide : (2 : UInt8) ≠ 1) e

example : Safe [good,x,.absent] op ∧ Ensures [good,x,.absent] op returnsInput ∧
    Halts [good,x,.absent] op :=
  success.mp ⟨x,of_eval (k := 2) rfl,rfl⟩

end Tests.Guarantees
