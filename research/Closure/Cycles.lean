import research.Closure.Agreement
import research.Closure.Finite
import Yuta.Kernel.TypeUniqueness
namespace Yuta.Closure

section
variable {X : Type} (F : (X → Prop) → X → Prop)

def Supported (x : X) := ∃ p, (∀ y, p y → F p y) ∧ p x

/-- The least interpretation itself witnesses support by unfolding one rule. -/
theorem containsLeast (m : Mono F) {x} (h : Least F x) : Supported F x :=
  ⟨Least F,fun _ => expand F m,h⟩

theorem greatestFixed (m : Mono F) : F (Supported F) = Supported F := by
  have h : ∀ z, Supported F z → F (Supported F) z := by
    rintro z ⟨p,k,e⟩
    exact m (fun _ q => ⟨p,k,q⟩) z (k z e)
  funext z
  exact propext ⟨fun e => ⟨F (Supported F),m h,e⟩,h z⟩
end

open Yuta.Term Yuta.Metatheory Yuta.Admission

def wrong := Fact.ty {} [] (.univ 0) (.univ 0)
def bogus := Fact.ok {sig := {}} {} (.univ 0) (.univ 0) Yuta.Metatheory.zero

/-- A self-supported conversion can invent *any* judgment. -/
theorem arbitrary (d g t a) : Supported Layer (.ty d g t a) := by
  let p : Family := fun f => Holds f ∨ ∃ b, f = .ty d g t b
  refine ⟨p,?_,Or.inr ⟨a,rfl⟩⟩
  rintro y (h|⟨b,rfl⟩)
  · exact positive (p := Holds) (q := p) (fun _ e => Or.inl e) y
      (expand Layer positive h)
  · have step : Holds (.step (Yuta.Primitive.wrap b) b) :=
      stepIn (Foundation.step_eq.symm ▸ Yuta.Primitive.unwrapped b)
    exact .ty_forward (Or.inr ⟨_,rfl⟩) (Or.inl step)

theorem badType : ¬ Holds wrong := by
  intro h
  have j : Yuta.Typing.Types {} [] (.univ 0) (.univ 0) := sound h
  have e := Join.levels (Yuta.Typing.typeUnique j .univ)
  contradiction

theorem badTerm : Supported Layer bogus ∧ ¬ Holds bogus := by
  constructor
  · rw [← greatestFixed _ positive]
    apply Layer.ok_term
    · exact arbitrary ..
    · exact containsLeast Layer positive (build .use_univ)
    · intro i b e; simp [Scope.frame] at e
  · intro h
    exact badType (derivationIn (acceptance.mp h).typed)

theorem twoModels :
    Layer Holds = Holds ∧ Layer (Supported Layer) = Supported Layer ∧
    Holds ≠ Supported Layer ∧ ¬ ∃ n, stage n bogus :=
  ⟨unfoldLaw,greatestFixed _ positive,
    fun e => badTerm.2 (e.symm ▸ badTerm.1),fun p => badTerm.2 (founded.mpr p)⟩
end Yuta.Closure
