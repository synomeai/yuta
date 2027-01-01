import Yuta.Surface_Transparency_Substitution_Inline

namespace Surface.Reread.Judgement
section
-- Direct substitution at the head of an application, under a lambda.
example {D : Language} {Γ : Context} {t A u B : Yuta.Term.Expr}
    (f : Γ.lookup "f" = some (u,B))
    (read : Reads D [] (("z",u,B)::Γ)
      (.lam {} [.mk {} none "x" none] (.call {} (.name {} "z" []) [.name {} "x" []])) t A) :
    Reads D [] Γ
      (.lam {} [.mk {} none "x" none] (.call {} (.name {} "f" []) [.name {} "x" []])) t A := by
  have result : Syn.inlineLocal "z" (.name {} "f" [])
      (.lam {} [.mk {} none "x" none] (.call {} (.name {} "z" []) [.name {} "x" []])) =
      .lam {} [.mk {} none "x" none] (.call {} (.name {} "f" []) [.name {} "x" []]) := by
    simp [Syn.inlineLocal, Syn.refs, Syn.external, Syn.free, Syn.freeAt, Occurrence.outside,
      Surface.Param.name]
  rw [← result]
  refine read.eliminateLet (.var f) (by simp [TrueAt]) (.localName f) ?_ ?_
  · intro used
    have bad := covers [] _ "z" (by simp) used
    simp [Syn.refs,Syn.external,Syn.free,Syn.freeAt,Occurrence.outside] at bad
  · rw [result]
    intro used
    have bad := covers [] _ "z" (by simp) used
    simp [Syn.refs,Syn.external,Syn.free,Syn.freeAt,Syn.free.tel,Occurrence.outside] at bad
    rcases bad with ⟨_,⟨rfl,_⟩,h⟩ | ⟨_,⟨rfl,_⟩,h⟩ <;> simp at h

-- Matching on a shadowed name and capturing the replacement are both
-- unsafe. An independent arm still gets its replacement.
example :
    let ref := Syn.name {} "z" []
    let arg := Syn.name {} "f" []
    let arms := fun b => [((Pat.var {} "z"),ref),(.var {} "f",ref),(.wild {},b)]
    Syn.inlineLocal "z" arg (.cases {} ref "" (arms ref)) =
      .cases {} arg "" (arms arg) := by
  intro ref arg arms
  simp [arms,Syn.inlineLocal,ref,arg,boundNames,Pat.binds,Pat.bindingSites,
    Syn.refs,Syn.external,Syn.free,Syn.freeAt,Occurrence.outside]
end
end Surface.Reread.Judgement
