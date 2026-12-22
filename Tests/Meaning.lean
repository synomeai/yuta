import YutaRun.Pipeline

namespace Tests.Meaning
open YutaRun YutaRun.Meaning

-- Physical equality would reject a closure with an unused captured tail.
def short := Value.closure true (.slot 0) []
def long := Value.closure true (.slot 0) [.atom .request 17]

example : short ≠ long := by simp [short,long]

theorem same : Related short long := by
  apply Related.lam
  intro i hi
  simp [Code.reads] at hi

example (client : Code) (env : List Value) (o : Origin) (b : UInt8) :
    (∃ k, eval k (short::env) client = .ok (.atom o b)) ↔
    (∃ k, eval k (long::env) client = .ok (.atom o b)) :=
  same.observe client env o b

-- A closure reading its captured slot can be distinguished by application.
def capture (x : UInt8) := Value.closure true (.slot 1) [.atom .request x]

example : ¬ Related (capture 1) (capture 2) := by
  intro h
  have a : Runs [capture 1] (.app (.slot 0) (.slot 0)) (.atom .request 1) :=
    of_eval (k := 3) rfl
  have b : Runs [capture 2] (.app (.slot 0) (.slot 0)) (.atom .request 2) :=
    of_eval (k := 3) rfl
  obtain ⟨_,r,e⟩ := a.transfer (d := [capture 2]) (extend h (fun _ _ => .refl))
  rw [unique r b] at e
  cases e

-- A suspended branch may require more depth than its body.
example : eval 1 [] (.app (.lam false .absent) .absent) =
    .error "execution budget exhausted" := rfl
example : eval 2 [] (.app (.lam false .absent) .absent) = .ok .absent := rfl

end Tests.Meaning
