import research.StructuralOrigin.Principal

namespace Yuta.Structural
open Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission
variable {d : Sig} {m n k : Mask} {s r : Yuta.Metatheory.Sub}

def Lawful (d : Sig) (m n : Mask) (s : Yuta.Metatheory.Sub) :=
  ∀ i, m i = true → Diagonal d n (s i)

/-- A substitution acts on a client's type and leaves its number of
requests unchanged. The new context must cover all old clients. -/
def Pull (d : Sig) (m n : Mask) (s : Yuta.Metatheory.Sub) :=
  Preserves (fun p : Expr × Nat => Supports d n p.1 p.2)
    (fun p : Expr × Nat => Supports d m p.1 p.2)
    (fun p => (run s p.1,p.2))

theorem variableTest (i : Nat) : Diagonal d m (.var i) ↔ m i = true := by
  rw [normal (u := .var i) .refl (by rw [Compute.settled])]
  simp [Clear,edges,released]

theorem transfer : Pull d m n s ↔ Lawful d m n s := by
  constructor
  · intro h i p
    have e : Diagonal d n (run s (.var i)) := h (.var i,2) ((variableTest i).mpr p)
    rwa [runVar] at e
  · intro h
    have ims : Images d s m n := fun i p => (exactCopy _ _ _).mp (h i p)
    rintro ⟨t,j⟩ p
    change Supports d m t j at p
    change Supports d n (run s t) j
    by_cases e : j = 1
    · exact (supports _ _ _ _).mpr (.inl e)
    · have diag : Diagonal d m t := (supports _ _ _ _).mpr
        (.inr (((supports _ _ _ _).mp p).resolve_left e))
      exact (structural d n _).2.mp
        ((exactCopy _ _ _).mpr (((exactCopy _ _ _).mp diag).sub ims)) _

theorem identity : Pull d m m Expr.var :=
  transfer.mpr fun i => (variableTest i).mpr

theorem chain (h : Pull d m n s) (g : Pull d n k r) : Pull d m k (run r ∘ s) := by
  rintro ⟨t,j⟩ p
  change Supports d k (run (run r ∘ s) t) j
  rw [← runRun]
  exact comp g h (t,j) p

theorem weakest (d : Sig) (s : Yuta.Metatheory.Sub) (n : Mask) :
    ∃ p : Mask, Pull d p n s ∧ ∀ m, Pull d m n s ↔ ∀ i, m i = true → p i = true := by
  classical
  refine ⟨fun i => decide (Diagonal d n (s i)),?_,?_⟩
  · exact transfer.mpr fun i h => of_decide_eq_true h
  · intro m; simp only [transfer,Lawful,decide_eq_true_eq]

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
    rw [normal (u := idTy) .refl (by simp [idTy,Compute.settled])] at bad
    simp [Clear,edges,idTy,leave,released] at bad

end Yuta.Structural
