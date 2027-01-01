import Yuta.Kernel_Interchange
import Yuta.Kernel_Module

/-! A module whose holes are filled in two ways: hidden types are holes of type
`Type`, and an accepted client cannot tell related fillings apart. -/
namespace Yuta.Admission.Many
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing Yuta.Admission

variable {ι : Type} [Conv] [Conv.Free]

/-- **Interchange of modules.** `θ i` fills the holes of one module on side `i`,
the hidden types among them. An accepted client whose type is data shows one
value over all the filled modules. -/
theorem modules [Inhabited ι] {V : Hidden ι} (good : V.Good) {D : Fams} (T : Yuta.Admission.Table D) (K : Declared D.sig) {is : List Item} (b : Built D is)
    {θ : Env ι} (fill : ∀ i, Moved D (θ i) (scope is).ctx []) (keep : Keeps D.sig.fams V θ (scope is).ctx)
    {t a u} (ok : TermOK D (scope is) t a u) (first : firstTy D.sig.fams (firstOrder D.sig.fams) (fun _ => false) ((scope is).at_ a) = true) :
    ∃ v, (∀ i, Shows D.sig.fams v (erase (((scope is).map (θ i) []).at_ t))) ∧
      ∀ i w, Shows D.sig.fams w (((scope is).map (θ i) []).at_ t) → w = v := by
  -- Outside the context a side may do as it likes.
  let n := (scope is).ctx.length
  let η : Env ι := fun i j => if j < n then θ i j else .univ 0
  have low : ∀ {i j}, j < n → η i j = θ i j := fun h => ite_eq_left h
  have closed : ∀ i j, Closed 0 (η i j) := by
    intro i j s
    by_cases h : j < n
    · rw [low h]
      exact Yuta.Typing.typedFixed ((fill i).typed j _ (List.getElem?_eq_getElem h)) _ (by simp)
    · simp only [η,ite_eq_right h,runUniv]
  have reads : ∀ {x A} (_ : Types D.sig (scope is).ctx x A) i, run (η i) x = run (θ i) x := by
    intro x A j i
    conv => rhs; rw [← Yuta.Typing.typedFixed j (fun m => if m < n then .var m else .univ 0) fun m h => ite_eq_left h]
    rw [runRun]
    congr 1
    funext m
    simp only [Function.comp_apply,η]
    split
    · rw [runVar]
    · rw [runUniv]
  have w := (b.stands T).formed
  have same : ∀ (j : Nat) c, (scope is).ctx[j]? = some c → image (behind V η) (lift (j+1) c.ty) = image (behind V θ) (lift (j+1) c.ty) := by
    intro j c e
    obtain ⟨_,z⟩ := Yuta.Typing.lookupType T.ready w e
    funext i
    conv => lhs; rw [← Yuta.Typing.typedFixed z (fun m => if m < n then .var m else .univ 0) fun m h => ite_eq_left h]
    conv => rhs; rw [← Yuta.Typing.typedFixed z (fun m => if m < n then .var m else .univ 0) fun m h => ite_eq_left h]
    simp only [image]
    rw [runRun,runRun]
    congr 1
    funext m
    simp only [Function.comp_apply]
    split
    · rename_i h; simp only [runVar,behind,low h]
    · simp only [runUniv]
  obtain ⟨v,p,q⟩ := interchange good K T.closed (θ := η) w (fun j c e => ⟨(keep j c e).1,fun x P m => by
    have := (keep j c e).2 x P (same j c e ▸ m)
    simpa only [low (List.getElem?_eq_some_iff.mp e).1] using this⟩) ok.typed first closed
  simp only [atMap]
  exact ⟨v,fun i => reads ok.typed i ▸ p i,fun i w s => q i w ((reads ok.typed i).symm ▸ s)⟩

#print axioms modules
end Yuta.Admission.Many
