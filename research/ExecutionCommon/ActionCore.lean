import Yuta.Kernel.Module
import Yuta.Kernel.Action
namespace Yuta.Admission.Actions
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant Fits Calls Rig)
open Yuta.Decision.Total (Rule yields thenR require found reject viaPi viaPair Real Via both)

variable {D : Fams} {S : Scope} {g : Ctx}

abbrev Decision (p : Rule Uses) := Via Action.den p
def captures (r : Ctx) (u : Uses) : Decidable (Capture r u) :=
  by rw [Capture.iff_fin]; infer_instance

def piResult {p' : Rule Expr} (a : Real p') {f : Grant → Rule Uses} (b : ∀ x, Decision (f x)) : Decision (viaPi p' f) := by
  unfold viaPi
  refine Via.seqWith a ?_
  intro x _; simp only [id_eq]
  cases x <;> first | exact b _ | exact .impossible (by simp [reject])

def pairResult {p' : Rule Expr} (a : Real p') {f : Grant → Grant → Expr → Expr → Rule Uses}
    (b : ∀ x y s t, Decision (f x y s t)) : Decision (viaPair p' f) := by
  unfold viaPair
  refine Via.seqWith a ?_
  intro x _; simp only [id_eq]
  cases x <;> first | exact b _ _ _ _ | exact .impossible (by simp [reject])

def reusable (r : Ctx) (s : Action) : Decidable (Reusable r s.den) :=
  @decidable_of_iff _ (∀ i : Fin r.length, ∀ c, (s.den i.val).get c ≠ 0 →
      r[i.val].mode.weight.get c = .many)
    ⟨fun h => Reusable.iff_channels.mpr fun i b e => by
       obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
       exact h ⟨i,l⟩,
     fun h i => Reusable.iff_channels.mp h i.val _ (List.getElem?_eq_getElem i.isLt)⟩ inferInstance
end Yuta.Admission.Actions
