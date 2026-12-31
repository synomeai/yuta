import Yuta.Kernel.Module
import Yuta.Kernel.Action
namespace Yuta.Admission.Actions
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Mode Fits Calls Rig)
open Yuta.Decision.Total (Rule yields thenR require found reject viaPi viaPair Real Via both)

variable {D : Fams} {S : Scope} {g : Ctx}

abbrev Decision (p : Rule Uses) := Via Action.den p
def captures (r : Ctx) (u : Uses) : Decidable (Capture r u) :=
  @decidable_of_iff _ (∀ i : Fin r.length, r[i.val].mode.weight.get 0 = .many ∨ (u i.val).get 0 = 0)
    ⟨fun h i b e => by obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e; exact h ⟨i,l⟩,
     fun h i => h i.val _ (List.getElem?_eq_getElem i.isLt)⟩ inferInstance

def piResult {p' : Rule Expr} (a : Real p') {f : Mode → Rule Uses} (b : ∀ x, Decision (f x)) : Decision (viaPi p' f) := by
  unfold viaPi
  refine Via.seqWith a ?_
  intro x _; simp only [id_eq]
  cases x <;> first | exact b _ | exact .impossible (by simp [reject])

def pairResult {p' : Rule Expr} (a : Real p') {f : Mode → Mode → Expr → Expr → Rule Uses}
    (b : ∀ x y s t, Decision (f x y s t)) : Decision (viaPair p' f) := by
  unfold viaPair
  refine Via.seqWith a ?_
  intro x _; simp only [id_eq]
  cases x <;> first | exact b _ _ _ _ | exact .impossible (by simp [reject])

def reusable (r : Ctx) (s : Action) : Decidable (Reusable r s.den) :=
  @decidable_of_iff _ (∀ i : Fin r.length, (s.den i.val).get 0 ≠ 0 →
      r[i.val].mode.weight.get 0 = .many ∧ Fits r[i.val].mode (s.den i.val))
    ⟨fun h i b e => by obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e; exact h ⟨i,l⟩,
     fun h i => h i.val _ (List.getElem?_eq_getElem i.isLt)⟩ inferInstance
end Yuta.Admission.Actions
