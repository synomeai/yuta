import research.HolesInstancesClaims
import Yuta.Kernel.Parameters.Unique

namespace Yuta.Foundation.Admission
open UK2 UK3 OneContext
open OneContext.Instances.Witness (D₀ linear body)

inductive Check where
  | type | use | budget

def passes (k : Check → Prop) (d : Fams) (s : Scope) (t a : Expr) :=
  ∃ u, (k .type → Param.Types d.sig s.ctx (s.at_ t) (s.at_ a)) ∧
       (k .use → Admit d s true t u) ∧ (k .budget → Param.Budget s.frame u)

def consistent (k : Check → Prop) :=
  ∀ (d : Fams) (xs : List Item), Built d xs → Whole xs → ∀ t a,
    passes k d (scope xs) t a → ∃ u, TermOK d (scope xs) t a u

private theorem linearClosed : Whole linear.items := by
  change Whole [body (.pass .linear)]
  simp [Whole,body]

private theorem oneFits : Param.Budget (scope linear.items).frame (delta 0) := by
  change Param.Budget [⟨.pass .linear,.univ 0⟩] (delta 0)
  rintro (_|i) b e
  · cases e; exact (by decide : YutaUsage.Fits (.pass .linear) 1)
  · simp at e

private theorem unpaid : ¬ ∃ v, TermOK D₀ (scope linear.items) (.univ 0) (.univ 1) v := by
  rintro ⟨v,h⟩
  have a := h.admit
  cases a
  have bad := h.budget 0 ⟨.pass .linear,.univ 0⟩ rfl
  exact (by decide : ¬ YutaUsage.Fits (.pass .linear) 0) bad

theorem minimal (k : Check → Prop) : consistent k ↔ ∀ i, k i := by
  constructor
  · intro good i
    cases i with
    | type =>
      apply Classical.byContradiction
      intro no
      obtain ⟨_,h⟩ := good D₀ [] .nil (by simp [Whole]) (.univ 0) (.univ 0)
        ⟨UK3.zero,fun e => (no e).elim,fun _ => .univ,
          fun _ i b e => by simp [scope,Scope.frame] at e⟩
      have j : Param.Types D₀.sig [] (.univ 0) (.univ 0) := h.typed
      have bad := Join.levels (Param.typeUnique j .univ)
      contradiction
    | use =>
      apply Classical.byContradiction
      intro no
      exact unpaid (good D₀ _ linear.built linearClosed _ _
        ⟨delta 0,fun _ => .univ,fun e => (no e).elim,fun _ => oneFits⟩)
    | budget =>
      apply Classical.byContradiction
      intro no
      exact unpaid (good D₀ _ linear.built linearClosed _ _
        ⟨UK3.zero,fun _ => .univ,fun _ => .univ,fun e => (no e).elim⟩)
  · rintro all d xs _ _ t a ⟨u,j,s,b⟩
    exact ⟨u,j (all _),s (all _),b (all _)⟩

theorem sufficient (d : Fams) (s : Scope) (t a : Expr) :
    passes (fun _ => True) d s t a ↔ ∃ u, TermOK d s t a u := by
  constructor
  · rintro ⟨u,j,s,b⟩; exact ⟨u,j trivial,s trivial,b trivial⟩
  · rintro ⟨u,j⟩; exact ⟨u,fun _ => j.typed,fun _ => j.admit,fun _ => j.budget⟩
end Yuta.Foundation.Admission
