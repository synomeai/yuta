import Yuta.Kernel.SlotCode
import research.Closure.Cut
import research.Closure.Cycles
namespace Yuta.Closure.Separation
open Yuta.Term Yuta.Metatheory Yuta.Admission Cut
open YutaUsage (Grant Fits)

def d : Fams := { sig := {} }
def input : Item := ⟨.reuse,.univ 1,none⟩
abbrev s := scope [input]

theorem formed : Built d [input] := by
  apply BuiltWith.cons .nil
  exact ⟨⟨2,.univ⟩,⟨_,.useUniv⟩,fun _ h => by cases h⟩

def drop (b : Grant) := call .many b (.univ 1) (.univ 0) (.var 0)
def cost (b : Grant) := chargeArg (delta 0) b.weight (tail Yuta.Metatheory.zero)
def accepts (b : Grant) := ∃ u, Holds (.ok d s (drop b) (.univ 1) u)

theorem sameStep (b : Grant) : Holds (.step (drop b) (.univ 0)) := by
  have p : Holds (.step (drop b) (Yuta.Term.subst [.var 0] (.univ 0))) := build (.step_fire .fn)
  simpa [Yuta.Term.subst,mapVars] using p

theorem inputType : Yuta.Typing.Types d.sig s.ctx (.var 0) (.univ 1) := by
  have h := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := d.sig) (g := s.ctx) (i := 0)
    (b := ⟨.reuse,.univ 1⟩) rfl
  simpa [lift,mapVars] using h

theorem singletonBudget {m : Grant} {u : Uses} (cap : Fits m (u 0)) :
    Yuta.Typing.Budget [⟨m,.univ 0⟩] u := by
  rintro (_|i) k h
  · cases h; exact cap
  · simp at h

theorem inputBudget (u : Uses) : Yuta.Typing.Budget s.frame u :=
  singletonBudget (m := .reuse) (u := u)
    (Usage.fits_iff.mpr fun c => (Usage.small_iff ..).mpr (.inr (by cases c using Fin.cases <;> rfl)))

theorem placedDrop (b : Grant) : s.at_ (drop b) = .univ 0 := by
  simp only [drop,call,Scope.at_,place]

/-- Discarding the input fixes the bill and tests two independent obligations.
The input is reusable but it has no copied-slot mark. -/
theorem drop_iff {b u} : Holds (.ok d s (drop b) (.univ 1) u) ↔
    Fits b 0 ∧ b ≠ .copied ∧ u = cost b := by
  constructor
  · intro p
    obtain ⟨_,_,_,_,give,_,⟨_,_,arg,bod,fit,rfl⟩,_⟩ := Cut.visible.mp p
    cases arg
    cases bod
    refine ⟨fit,fun e => ?_,rfl⟩
    obtain ⟨n,h,k⟩ := give e
    have step : Star (.var 0) n := h
    rw [← Compute.starSettled step (by rw [Compute.settled]),copies] at k
    cases k
  · rintro ⟨free,ordinary,rfl⟩
    apply Cut.visible.mpr
    refine ⟨.univ,?_,⟨2,.univ⟩,inputType,fun e => (ordinary e).elim,⟨_,.useUniv⟩,
      ⟨_,_,.useVar (by decide),.useUniv,free,rfl⟩,inputBudget _⟩
    exact fun _ => ⟨_,.refl,by simp [Scope.at_,place,copies]⟩

theorem paid (b : Grant) (free : Fits b 0) (ordinary : b ≠ .copied) :
    Holds (.ok d s (drop b) (.univ 1) (cost b)) := drop_iff.mpr ⟨free,ordinary,rfl⟩

theorem difference :
    accepts .index ∧ accepts (.reuse) ∧ ¬ accepts (.linear) ∧
    cost .index ≠ cost (.reuse) := by
  refine ⟨⟨_,paid _ (by decide) (by decide)⟩,⟨_,paid _ (by decide) (by decide)⟩,?_,?_⟩
  · rintro ⟨u,h⟩
    exact (by decide : ¬ Fits (.linear) 0) (drop_iff.mp h).1
  · intro e
    have p := congrArg (fun u : Uses => (u 0).get 0) e
    cases p

/-- No cost function of the placed term and its type suffices, even at
this one checked environment with a fixed output and unique budgets. -/
theorem noBill :
    ¬ ∃ f : Expr → Expr → Uses, ∀ b, accepts b →
      Holds (.ok d s (drop b) (.univ 1) (f (s.at_ (drop b)) (.univ 1))) := by
  rintro ⟨f,h⟩
  obtain ⟨p,q,_,ne⟩ := difference
  have l := (drop_iff.mp (h _ p)).2.2
  have r := (drop_iff.mp (h _ q)).2.2
  rw [placedDrop] at l r
  exact ne (l.symm.trans r)
end Yuta.Closure.Separation

namespace Yuta.Origin.History
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Yuta.Closure.Separation
open Surface.Machine (Generates)
theorem identical {A : Type} (op : Surface.Machine.Emission.Ops A)
    (live : List Bool) (m : Grant) :
    Generates op d.sig s live (drop m) (op.beta op.empty op.empty) := by
  have e := Generates.redex (o := op) (d := d.sig) (s := s) (l := live)
    (k := .many) (b := m) (a := .univ 1) (e := .univ 0) (x := .var 0)
    .univ .slot
  simpa [drop,Yuta.Closure.Cut.call,Surface.Machine.betaDemand,Surface.Machine.free] using e

end Yuta.Origin.History
