import YutaRun.Inline

namespace Tests.Inline
open YutaCore YutaUsage YutaRun YutaRun.Meaning YutaRun.Binding

def lin := Mode.pass .linear
def gone := Mode.pass .erased
def col : Plan 2 := .app lin (.var 0) (.var 1)
def image : Plan.Images 1 2 := fun _ => col
def keep : Plan 1 := .lam lin (.pack lin lin (.var 1) (.var 0))
def before : Code := .lam true (.pair (.slot 1) (.slot 0))
def after : Code := .lam true (.pair (.app (.slot 1) (.slot 2)) (.slot 0))
def value := Value.atom .left 37
def good := [Value.closure true (.slot 0) [],value]

-- The result closures differ both in body and in captured environment.
theorem closure : Same (.closure true (.pair (.slot 1) (.slot 0)) [value])
    (.closure true (.pair (.app (.slot 1) (.slot 2)) (.slot 0)) good) := by
  have ok : Ready [value] good keep image := by
    intro i _
    cases i using Fin.cases with
    | zero => exact ⟨rfl,.app (.slot 0) (.slot 1),rfl,of_eval (k := 2) rfl⟩
    | succ i => exact Fin.elim0 i
  obtain ⟨c,hc,r,_⟩ := substitute (a := before) rfl ok
  have e : emit (keep.replace image) = some after := rfl
  rw [e] at hc
  cases hc
  obtain ⟨_,hx,h⟩ := r _ .lam
  cases hx
  exact h

-- A split inserts two slots. A following lambda inserts one more.
def nested : Plan 2 := .split lin lin (.var 0)
  (.lam lin (.pack lin lin (.var 4) (.pack lin lin (.var 2) (.pack lin lin (.var 1) (.var 0)))))
def cols : Plan.Images 2 3 := Fin.cases (.var 2) (fun _ => .app lin (.var 0) (.var 1))
example : emit (nested.replace cols) = some (.split (.slot 2)
    (.lam true (.pair (.app (.slot 3) (.slot 4)) (.pair (.slot 2) (.pair (.slot 1) (.slot 0)))))) := rfl

-- No projection or evaluation is required for a completely erased field.
def evidence : Plan 1 := .pack gone lin (.var 0) (.lam lin (.var 0))
example : emit (evidence.replace (fun _ => (.missing : Plan 0))) =
    some (.pair .absent (.lam true (.slot 0))) := rfl
example : Ready [] [] evidence
    (fun _ => (.missing : Plan 0)) := by
  intro i h
  contradiction

-- The same bad argument fails in a strict binding, even when unused
-- or when the only use is suspended under a lambda.
def ignored : Plan 1 := .lam lin (.var 0)
example : emit (ignored.replace image) = some (.lam true (.slot 0)) := rfl

def bad := [Value.atom .request 5,value]
example : eval 4 bad (.app (.slot 0) (.slot 1)) = .error "not callable" := rfl
example : eval 4 bad (.app (.lam true before) (.app (.slot 0) (.slot 1))) =
    .error "not callable" := rfl
example : eval 4 bad after = .ok
    (.closure true (.pair (.app (.slot 1) (.slot 2)) (.slot 0)) bad) := rfl
example : ¬ ∃ v, Runs bad (.app (.slot 0) (.slot 1)) v := by
  rintro ⟨_,r⟩
  cases r with
  | app f _ _ _ =>
    cases f with
    | slot e _ => simp [bad] at e

-- Even in a valid environment, successful runs may need different depth.
example : eval 1 [value] (.slot 0) = .ok value := rfl
example : eval 1 good (.app (.slot 0) (.slot 1)) = .error "execution budget exhausted" := rfl
example : eval 2 good (.app (.slot 0) (.slot 1)) = .ok value := rfl

end Tests.Inline
