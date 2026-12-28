import research.ResourcesSubstitutionTransport
import research.ResourcesSubstitutionClassification

namespace Yuta.Structural
open UK2 UK3 Param

def family (share : Option (List Nat)) : Sig :=
  { fams := [⟨"Box",0,share,⟨[],[]⟩⟩] }

theorem declaration (m : Mask) :
    Diagonal (family (some [])) m (.fam "Box" []) ∧
    ¬ Diagonal (family none) m (.fam "Box" []) := by
  have e : Compute.settled (.fam "Box" []) = true := by simp [Compute.settled]
  rw [normal .refl e,normal .refl e]
  have x : edges (family (some [])) (.fam "Box" []) = [] := by rw [edges]; rfl
  have y : edges (family none) (.fam "Box" []) = [none] := by rw [edges]; rfl
  simp [x,y,Clear,released]

theorem annotation :
    (∀ w, Accept .index w ↔ Accept .copied w) ∧
    Diagonal {} (mask [⟨.copied,.univ 0⟩]) (.var 0) ∧
    ¬ Diagonal {} (mask [⟨.index,.univ 0⟩]) (.var 0) := by
  simp only [path,variableTest]
  exact ⟨fun _ => Iff.rfl,rfl,by decide⟩

end Yuta.Structural
