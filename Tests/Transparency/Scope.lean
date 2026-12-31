import Yuta.Surface.Transparency.Substitution.Reads
namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory Yuta.Admission.Moves
variable {D : Language} {Φ : Equations} {Γ : Context} {t A : Expr} {e : Syn}

private theorem lookupTy (h : Reads D Φ Γ e t A) :
    ∀ {p x u B}, e = .name p x [] → local_ Γ x [] = some (u,B) → TrueAt Φ → Ev B A := by
  induction h using Reads.rec
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True) with
  | var l => rintro _ _ _ _ eq q _; cases eq; cases l.symm.trans q; exact .refl _
  | declared l _ | refl l _ => rintro _ _ _ _ eq q _; cases eq; cases l.symm.trans q
  | ctor head _ _ _ _ _ _ _ =>
    intro p x u B eq q _
    cases head with
    | bare l _ _ => cases eq; cases l.symm.trans q
    | call => cases eq
  | conv _ cv ih => exact fun eq q ok => (ih eq q ok).trans (cv.sound ok)
  | compare _ _ ih => exact ih
  | split cov _ ih =>
    intro p x u B eq q ok
    obtain ⟨Ψ,i,k⟩ := cov ok
    exact ih Ψ i eq q k
  | impossible no => exact fun _ _ ok => (no ok).elim
  | _ => first | trivial | intro _ _ _ _ eq; cases eq

/-- The replacement premise of Reads.fill quantifies over all list
extensions. No well-formedness or agreement is required of those lists.
This rules out distinct names even if their current bindings coincide. -/
theorem noUniformAlias (D : Language) (Γ : Context) (Φ : Equations) (ok : TrueAt Φ)
    (x y : String) (ne : x ≠ y) (p q : Pos) :
    ¬ (∀ {Ψ Δ u B}, Φ <:+ Ψ → Γ <:+ Δ → Reads D Ψ Δ (.name p x []) u B →
      ∃ v, Reads D Ψ Δ (.name q y []) v B ∧ Same D Ψ B u v) := by
  intro h
  let F := Expr.fam "F" []
  let T := Expr.pi .once .index F F
  let Δ : Context := (x,.var 0,F)::(y,.var 0,T)::Γ
  have r : Reads D Φ Δ (.name p x []) (.var 0) F := .var (by simp [Δ,local_])
  obtain ⟨v,s,_⟩ := h ⟨[],rfl⟩ ⟨[(x,.var 0,F),(y,.var 0,T)],rfl⟩ r
  have l : local_ Δ y [] = some (.var 0,T) := by
    simp [Δ,local_,List.lookup_cons,show (y == x) = false from beq_eq_false_iff_ne.mpr ne.symm]
  exact (lookupTy s rfl l ok).piFam
#print axioms noUniformAlias
end Surface.Reread.Judgement
