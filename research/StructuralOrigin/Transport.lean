import research.StructuralOrigin.Principal

namespace Yuta.Structural
open Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission
variable {d : Sig} {m n k : Mask} {s r : Yuta.Metatheory.Sub}

/-- A substitution acts on a client's type and leaves its number of
requests unchanged. The new context must cover all old clients. -/
def Pull (d : Sig) (m n : Mask) (s : Yuta.Metatheory.Sub) :=
  Preserves (fun p : Expr × Nat => Supports d n p.1 p.2)
    (fun p : Expr × Nat => Supports d m p.1 p.2)
    (fun p => (run s p.1,p.2))

theorem variableTest (i : Nat) : Diagonal d m (.var i) ↔ m i = true := by
  rw [normal (u := .var i) .refl (by rw [Compute.settled])]
  simp [Clear,edges,released]

theorem transfer : Pull d m n s ↔ Images d s m n := by
  constructor
  · intro h i p
    have e : Diagonal d n (run s (.var i)) := h (.var i,2) ((variableTest i).mpr p)
    rw [runVar,exactCopy] at e
    exact e
  · rintro ims ⟨t,j⟩ p
    exact (supports_iff ..).mpr (((supports_iff ..).mp p).imp_right fun c => c.sub ims)

theorem identity : Pull d m m Expr.var :=
  transfer.mpr fun i p => (exactCopy ..).mp ((variableTest i).mpr p)

theorem chain (h : Pull d m n s) (g : Pull d n k r) : Pull d m k (run r ∘ s) := by
  rintro ⟨t,j⟩ p
  change Supports d k (run (run r ∘ s) t) j
  rw [← runRun]
  exact comp g h (t,j) p

theorem weakest (d : Sig) (s : Yuta.Metatheory.Sub) (n : Mask) :
    ∃ p : Mask, Pull d p n s ∧ ∀ m, Pull d m n s ↔ ∀ i, m i = true → p i = true := by
  classical
  refine ⟨fun i => decide (Copyable d n (s i)),?_,?_⟩
  · exact transfer.mpr fun i h => of_decide_eq_true h
  · intro m; simp only [transfer,Images,decide_eq_true_eq]

/-- One client is insufficient. Substituting the identity function exposes
a beta redex whose argument is copyable; the function itself is not. -/
def idTy := Expr.lam .many .index (.univ 1) (.var 0)
def target := Expr.app (.var 0) (.univ 0)
def marked : Mask := fun _ => true
def blank : Mask := fun _ => false

theorem betaGap :
    Diagonal {} marked target ∧
    Diagonal {} blank (run (fun _ => idTy) target) ∧
    ¬ Pull {} marked blank (fun _ => idTy) := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨_,.refl,(accounts _ _ _).mpr (.inr (by simp [target,Clear,edges,released,marked]))⟩
  · rw [target,runApp,runVar,runUniv]
    have r : Star (.app idTy (.univ 0)) (.univ 0) := by
      have h : Star (.app idTy (.univ 0)) (Yuta.Term.subst [.univ 0] (.var 0)) :=
        .cons (.beta (.same _) (.same _)) .refl
      simpa [Yuta.Term.subst,lift,mapVars] using h
    exact ⟨_,r,(accounts _ _ _).mpr (.inr (by simp [Clear,edges]))⟩
  · intro h
    have bad := transfer.mp h 0 rfl
    rw [← exactCopy,normal (u := idTy) .refl (by simp [idTy,Compute.settled])] at bad
    simp [Clear,edges,idTy,leave,released] at bad; contradiction

end Yuta.Structural
