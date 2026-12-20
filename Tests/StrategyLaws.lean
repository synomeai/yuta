import Tests.Strategy
import research.Observation
import research.KripkePilot
import research.HeadMachine

namespace Yuta.K2.Tests.StrategyLaws
open Conv Strategy Head Resources Observation

def sample : Ground := fun t c => t = idOnce ∧ c = rid

theorem hiddenRelated (s : Policy) :
    ∃ c, generate s 8 .nil hidden = some c ∧ Related sample s (.ghost .ground) hidden c := by
  have base : Related sample s .ground idOnce rid := by
    rw [Related]
    exact ⟨_,_,_,.refl,.done,rfl,rfl⟩
  have body : Related sample s .ground pass (.app rid rid) := by
    apply groundExpand Head.beta (.inr ?_) base
    cases s <;> simp [step,rid,strictStep,Code.step,Code.replace]
  exact ⟨suspend s (.app rid rid),by cases s <;> rfl,ghost body _⟩

open KripkePilot

example : Weak mixed := by
  apply normal (G := fun _ => .base) (A := .fn .base .base)
  exact .app (.app (.lam (.lam .var)) .univ) (.lam .var)

open HeadMachine
def source : Term 1 := .app (.lam .once .linear (wk onceTy) (.var 0)) (.var 0)
def g : Ctx 1 := .bind .nil .linear onceTy
example : Strategy.runtime (Yuta.K2.combine .linear (fun _ => 0)
    (Yuta.K1.basis (0 : Fin 1)) 0) ≠ 0 ∧ live (modes g 0) = true := by
  have a : Accepted g source (wk onceTy) (.app (.bind true (.var 0)) (.var 0)) :=
    checkSound (fuel := 8) rfl
  obtain ⟨d,h⟩ := summary_iff.mp a
  have run : Run ⟨source,[]⟩ ⟨.var 0,[]⟩ := .more .push (.more .pop .halt)
  have r := lookupLive run h
  have d0 := Within.exact (q := d 0) (b := .linear) (fun c => ⟨h.ok.1 0 c,h.ok.2 0 c⟩) (.inl rfl)
  rw [d0] at r
  exact r

-- p : ∀ A : Type 1, A → A. The two instantiations have different
-- result shapes; a single simple shape for p would force S = S → B.
def polyType : Term 0 := .pi .many .ghostReuse (.univ 1)
  (.pi .many .linear (.var 0) (.var 1))
def endo : Term 0 := .pi .many .linear onceTy (wk onceTy)
def idEndo : Term 0 := .lam .many .linear onceTy (.var 0)
def useP (a x : Term 0) : Term 1 := .app (.app (.var 0) (wk a)) (wk x)
def diverse : Term 0 := .lam .once .reuse polyType
  (.app (useP endo idEndo) (useP onceTy idOnce))
#guard (Conv.compile 12 .nil diverse).isSome

private theorem shapeOf {G : Shapes 1} {a x : Term 0} {B : KripkePilot.Shape}
    (h : Simple G (useP a x) B) : ∃ S T, G 0 = .fn S (.fn T B) := by
  cases h with
  | app f _ =>
    cases f with
    | app v _ =>
      have lookup {T} (h : Simple G (.var 0) T) : G 0 = T := by cases h; rfl
      exact ⟨_,_,lookup v⟩

theorem outside {G : Shapes 0} {A : KripkePilot.Shape} : ¬ Simple G diverse A := by
  intro h
  cases h with
  | lam b =>
    cases b with
    | app l r =>
      obtain ⟨_,_,a⟩ := shapeOf l
      obtain ⟨_,_,b⟩ := shapeOf r
      have e := (KripkePilot.Shape.fn.inj (KripkePilot.Shape.fn.inj (a.symm.trans b)).2).2
      have big := congrArg sizeOf e
      simp at big
      omega

end Yuta.K2.Tests.StrategyLaws
