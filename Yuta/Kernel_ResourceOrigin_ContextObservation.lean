import Yuta.Kernel_Closure_Separation
/-! Substitution contexts in raw syntax. The single argument test assumes
conversion invariance. The final diagonal counterexample is a syntactic test. -/
namespace Yuta.ContextObservation
open Yuta.Term Yuta.Metatheory Yuta.Admission
def fill (C x : Expr) := Yuta.Term.subst [x] C
def chain (C D : Expr) := run (Sub.put (fun n => .var (n+1)) D) C
theorem compose (C D x : Expr) : fill (chain C D) x = fill C (fill D x) := by
  unfold fill chain
  simp only [← runPlug, runRun]
  apply congrArg (fun s => run s C)
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [Sub.put,plug]
theorem identity (x : Expr) : fill (.var 0) x = x := by
  rw [fill,← runPlug,runVar]; rfl
variable (P : Expr → Prop)
def common (A : Expr → Prop) (u : Expr) :=
  ∀ C, (∀ x, A x → P (fill C x)) → P (fill C u)
theorem transport (A : Expr → Prop) (u D : Expr) (h : common P A u) :
    common P (fun y => ∃ x, A x ∧ fill D x = y) (fill D u) := by
  intro C g; rw [← compose]; apply h
  intro x e; rw [compose]; exact g _ ⟨x,e,rfl⟩
def stable (R : Expr → Expr → Prop) :=
  (∀ x y, R x y → (P x ↔ P y)) ∧ ∀ D x y, R x y → R (fill D x) (fill D y)
def eqv (x y : Expr) := ∀ C, P (fill C x) ↔ P (fill C y)
theorem largest (R : Expr → Expr → Prop) (h : stable P R) :
    stable P (eqv P) ∧ ∀ x y, R x y → eqv P x y := by
  refine ⟨⟨fun x y g => ?_,fun D x y g C => ?_⟩,fun x y a C => h.1 _ _ (h.2 C x y a)⟩
  · simpa only [identity] using g (.var 0)
  · rw [← compose,← compose]; exact g _
def once (C x : Expr) := Expr.app (.lam .many .reuse (.univ 0) C) x
theorem beta (C x : Expr) : Join (once C x) (fill C x) :=
  Par.join (.beta (Par.same C) (Par.same x))
theorem oneTest (h : ∀ x y, Join x y → (P x ↔ P y)) (A : Expr → Prop) (u : Expr) :
    common P A u ↔ ∀ C, (∀ x, A x → P (once C x)) → P (once C u) := by
  have g (C x) := h _ _ (beta C x)
  simp only [common,g]
theorem underAll {x y : Expr} (j : Join x y) (C : Expr) :
    Join (fill C x) (fill C y) :=
  (beta C x).symm.trans ((Join.app (Join.refl _) j).trans (beta C y))
open Yuta.Closure.Separation
def admit (x : Expr) := ∃ u, TermOK d s x (.univ 1) u
theorem acceptsIff (m : YutaUsage.Grant) : accepts m ↔ admit (drop m) := by
  simp only [accepts,admit,Yuta.Closure.acceptance]
theorem sameValue (m : YutaUsage.Grant) : Join (drop m) (.univ 0) := by
  have j : Join (drop m) (fill (.univ 0) (.var 0)) :=
    Par.join (.beta (.univ) (.var))
  simpa [fill,Yuta.Term.subst,mapVars] using j
theorem boundary :
    (∀ C, Join (fill C (drop .index)) (fill C (drop .linear))) ∧
    ¬ eqv admit (drop .index) (drop .linear) ∧
    admit (drop .reuse) ∧ admit (drop .index) ∧ cost .index ≠ cost .reuse := by
  have i := (acceptsIff _).mp difference.1
  refine ⟨underAll ((sameValue _).trans (sameValue _).symm), ?_,
    (acceptsIff _).mp difference.2.1,i,difference.2.2.2⟩
  intro e
  have b := e (.var 0)
  rw [identity,identity] at b
  exact difference.2.2.1 ((acceptsIff _).mpr (b.mp i))
#print axioms boundary
#print axioms largest
#print axioms oneTest
#print axioms transport

-- A structural test on raw terms, with no admission assumptions.
def diagonal : Expr → Prop
 | .app (.univ n) (.univ m) => n = m ∧ n < 2
 | _ => False
def inputs (t : Expr) := t = .univ 0 ∨ t = .univ 1
def flat (t : Expr) := ∀ z, fill t z = fill t (.univ 0)
def oneSide : Expr → Prop
 | .app l r => flat l ∨ flat r
 | _ => True
theorem bothUniv (t : Expr) (n : Nat)
    (h : fill t (.univ 0) = .univ n) (k : fill t (.univ 1) = .univ n) :
    flat t := by
  intro z
  cases t with
  | var i => cases i <;> simp [fill,←runPlug,plug] at h k ⊢ <;> omega
  | _ => simp [fill,←runPlug] at h ⊢
theorem diagApp (l r : Expr) :
    diagonal (.app l r) ↔ ∃ n, l = .univ n ∧ r = .univ n ∧ n < 2 := by
  cases l <;> cases r <;> simp [diagonal] <;> omega
theorem weaker (C : Expr) (one : oneSide C)
    (ok : ∀ x, inputs x → diagonal (fill C x)) : diagonal (fill C (.univ 2)) := by
  have a := ok (.univ 0) (.inl rfl)
  have b := ok (.univ 1) (.inr rfl)
  cases C with
  | app l r =>
    have eq (x : Expr) : fill (.app l r) x = .app (fill l x) (fill r x) := by simp [fill,←runPlug]
    rw [eq,diagApp] at a b ⊢
    obtain ⟨n,h,k,p⟩ := a
    obtain ⟨m,i,j,_⟩ := b
    rcases one with f|f
    · rw [f,h] at i; cases i
      exact ⟨n,(f _).trans h,(bothUniv r n k j _).trans k,p⟩
    · rw [f,k] at j; cases j
      exact ⟨n,(bothUniv l n h i _).trans h,(f _).trans k,p⟩
  | var i => cases i <;> simp [fill,←runPlug,plug,diagonal] at a
  | _ => simp [fill,←runPlug,diagonal] at a
theorem twoHoles : ¬ common diagonal inputs (.univ 2) := by
  intro h
  have a := h (.app (.var 0) (.var 0)) (by
    rintro _ (rfl|rfl) <;> simp [fill,←runPlug,plug,diagonal])
  simp [fill,←runPlug,plug,diagonal] at a
#print axioms weaker
#print axioms twoHoles

end Yuta.ContextObservation
