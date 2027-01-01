import Yuta.Surface_Certificate

/-! 入力の型検査に成功しても、結論の型まで閉じているとは限らない。 -/
namespace Recovered.Scope
open Yuta.Term Yuta.Metatheory Surface.Reread
open Yuta.Typing (Sig Declared Formed TypeOf Types)

/-- A type is scoped when it is itself the subject of a typing derivation.
The conversion example below shows why the second derivation matters. -/
theorem typedStill {D : Sig} {g : Ctx} {t a : Expr} (closed : D.holes = [])
    (known : ∀ {k f}, D.find k = some f → unknown k = false)
    (h : Types D g t a) (ty : ∃ u, Types D g a u) :
    (still t = true ∧ Yuta.Admission.within g.length t = true) ∧
    (still a = true ∧ Yuta.Admission.within g.length a = true) := by
  obtain ⟨_, hu⟩ := ty
  exact ⟨entryScopeOfKnown closed known h, entryScopeOfKnown closed known hu⟩

def withHole : Sig := {holes := [{name := "h", binding := .index (.univ 0)}]}

def Premises (D : Sig) (g : Ctx) (t a : Expr) :=
  Declared D ∧ Formed D g ∧ (∀ k f, D.find k = some f → stillDecl f = true) ∧
  (∀ b ∈ g, still b.ty = true) ∧ Types D g t a

theorem constant :
    Premises withHole [] (.global "h") (.univ 0) ∧ TypeOf withHole [] (.univ 0) ∧
    still (.global "h") = false := by
  have d : Declared withHole := .const (c := {name := "h", binding := .index (.univ 0)})
    .nil ⟨by decide,rfl,rfl⟩ (by simp [fixedAt,Binder.index,mapVars]) .univ
  exact ⟨⟨d,.nil,(by intros k f h; cases h),(by simp),.global (c := {name := "h", binding := .index (.univ 0)}) rfl⟩,
    ⟨_,.univ⟩,rfl⟩

def badType : Expr := .app (.lam .many .index (.univ 1) (.univ 1)) (.app (.global "h") (.var 0))

theorem conversion : Premises {} [] (.univ 0) badType ∧ still badType = false ∧ Yuta.Admission.within 0 badType = false := by
  have beta : Par badType (.univ 1) := by
    have h : Par badType (Yuta.Term.subst [.app (.global "h") (.var 0)] (.univ 1)) := .beta .univ (.app .global .var)
    simpa [← runPlug,runUniv] using h
  exact ⟨⟨.nil,.nil,(by intros k f h; cases h),(by simp),.conv .univ ⟨_,.refl,.cons beta .refl⟩⟩,rfl,rfl⟩

#print axioms entryScopeOfKnown
#print axioms entryScope
#print axioms typedStill
#print axioms constant
#print axioms conversion
end Recovered.Scope
