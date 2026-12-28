import Yuta.Kernel.UK3.Inversion
import Yuta.Kernel.UK3.Meaning
import research.CheckerRuleIotaUsage
namespace UK3
open UK2
variable {d : Env} {g : Ctx} {a b t u : Expr}

theorem changeDomain (sig : Signature d) {m} (p : Join a b)
    (j : Judges d (⟨m,a⟩::g) t u) : Judges d (⟨m,b⟩::g) t u := by
  have w : Maps d Expr.var (⟨m,a⟩::g) (⟨m,b⟩::g) := by
    intro i z e
    rw [idRun,id_eq]
    cases i with
    | zero =>
      simp at e; subst z
      exact .conv (.var (b := ⟨m,b⟩) rfl) (.joined (p.symm.map (lift 1) (fun h => h.shifted 1)))
    | succ i => exact .var e
  simpa only [idRun,id_eq] using substitution sig j w

theorem applyOne (sig : Signature d) {m x} (j : Judges d (⟨m,a⟩::g) t u)
    (h : Judges d g x a) : Judges d g (UK2.subst [x] t) (UK2.subst [x] u) := by
  rw [← runPlug]
  apply substitution sig j
  intro i z e
  cases i with
  | zero =>
    simp at e; subst z
    erw [skipLift [x] 0,lift_zero]
    exact h
  | succ i => erw [skipLift [x] (i+1)]; exact .var (i := i) e

theorem applyTwo (sig : Signature d) {m n x y} (j : Judges d (⟨n,b⟩::⟨m,a⟩::g) t u)
    (h : Judges d g x a) (k : Judges d g y (UK2.subst [x] b)) :
    Judges d g (UK2.subst [y,x] t) (UK2.subst [y,x] u) := by
  rw [← runPlug]
  apply substitution sig j
  intro i z e
  cases i with
  | zero =>
    simp at e; subst z
    have eq : run (plug [y,x]) (lift 1 b) = UK2.subst [x] b := by
      rw [← runShift,runRun,← runPlug]
      congr 1; funext i; cases i <;> simp [plug]
    rw [eq]; exact k
  | succ i =>
    cases i with
    | zero =>
      simp at e; subst z
      erw [skipLift [y,x] 0,lift_zero]; exact h
    | succ i => erw [skipLift [y,x] (i+1)]; exact .var (i := i) e

end UK3
