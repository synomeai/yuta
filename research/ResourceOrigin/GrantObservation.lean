import research.ResourceOrigin.Six
import Yuta.Kernel.Evidence
import Yuta.Kernel.ResourceSteps
/-! What the current count discipline can express. A single typed
one-shot type tests the independent copy obligation. -/
namespace Yuta.GrantObservation
open YutaUsage Yuta.Origin Yuta.Admission Yuta.Term Yuta.Metatheory
open Usage (Admits)

/-- A trace is observed only through its two usage counts. -/
def accepts (p : D) (w : Paths) := Admits p (Yuta.Origin.measure w)

theorem self (p : D) : Admits p p := fun _ => ⟨Nat.le_refl _,fun _ => rfl⟩

/-- Every weight is represented by an unmarked grant. -/
theorem exact (p q : D) : (∀ w, accepts p w ↔ accepts q w) ↔ p = q := by
  simpa only [accepts,Admits,Usage.fits_iff,Reference.plain_weight] using
    countOnly (Reference.plain p) (Reference.plain q)

/-- Scale one side at a time, using the kernel's substitution bound. -/
theorem comp {p q x y : D} (a : Admits p x) (b : Admits q y) : Admits (p*q) (x*y) := by
  intro i
  change Usage.Small (x.get i * y.get i) (p.get i * q.get i)
  refine Usage.Small.trans (Usage.scaled _ (b i)) ?_
  rw [Rig.mc,Rig.mc (p.get i)]
  exact Usage.scaled _ (a i)

theorem substitution {p q : D} {w v : Paths} (h : accepts p w) (g : accepts q v) :
    accepts (p*q) (plug w v) := by unfold accepts; rw [plugD]; exact comp h g

def token : Expr := .pi .once .linear (.univ 1) (.univ 1)
theorem typed (d : Yuta.Typing.Sig) : Yuta.Typing.Types d [] token (.univ 2) := by
  exact .pi (l := 2) (r := 2) .univ .univ
theorem probe (d : Yuta.Typing.Sig) (b : Grant) : Gives d [] b token ↔ b ≠ .copied := by
  refine ⟨?_,fun h e => (h e).elim⟩
  intro h e
  obtain ⟨_,r,c⟩ := h e
  obtain ⟨_,_,rfl,_,_⟩ := r.pi
  simp [copies] at c

theorem seven (d : Yuta.Typing.Sig) (b c : Grant) :
    ((∀ w, Fits b (Yuta.Origin.measure w) ↔ Fits c (Yuta.Origin.measure w)) ∧
      (Gives d [] b token ↔ Gives d [] c token)) ↔ b = c := by
  rw [countOnly,probe,probe,Reference.weight_mark (m := b) (n := c)]
  exact and_congr_right' Decidable.not_iff_not

theorem repeated (b : Grant) :
    (∃ w, accepts b.weight w ∧ (Yuta.Origin.measure w).get 0 = .many) ↔ b.logical = .many := by
  constructor
  · rintro ⟨w,h,e⟩
    rw [← Grant.logical_eq b]
    exact ((Usage.small_iff ..).mp (h 0)).elim (fun eq => eq.symm.trans e) id
  · intro h
    refine ⟨sample b.weight,?_,?_⟩
    · unfold accepts; rw [sampled]; exact self _
    · rw [sampled,Grant.logical_eq,h]
theorem recoverAsks (d : Yuta.Typing.Sig) (g : Ctx) (b : Grant) (t : Expr) :
    Asks d g ⟨b,t⟩ ↔
    ((∃ w, accepts b.weight w ∧ (Yuta.Origin.measure w).get 0 = .many) → Copyable d (marks g) t) := by
  simp [Asks,repeated]
theorem extra : ¬ ∃ p : D, ∀ x, Admits p x ↔ (x.get 0 ≠ .many) := by
  rintro ⟨p,h⟩
  have z := (h 0).mpr (by decide) 0
  have o := (h 1).mpr (by decide) 0
  have n := (h p).mp (self p)
  have a := ((Usage.small_iff ..).mp z).resolve_right n
  have b := ((Usage.small_iff ..).mp o).resolve_right n
  exact (by decide : (0 : D).get 0 ≠ (1 : D).get 0) (a.trans b.symm)
#print axioms substitution
#print axioms countOnly
#print axioms typed
#print axioms seven
#print axioms recoverAsks
#print axioms extra
#print axioms Reference.plain_weight

end Yuta.GrantObservation
