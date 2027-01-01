import Yuta.Kernel_Closure_Agreement
import Yuta.Kernel_PlacementPreservation
import Yuta.Kernel_ResourceOrigin_Six
namespace Yuta.Closure.Cut
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Grant D Rig)

/-- Check the empty use and the effect of a single erased or live occurrence. -/
structure Extends (v : Uses) (F : D → Uses → Uses) : Prop where
  outer : ∀ u, F 0 u = u
  step : ∀ b a u, F (Origin.edge b + a) u = plus (times (Origin.edge b) v) (F a u)

/-- Substitution on usage vectors, with the local demand exposed. -/
def chargeArg (v : Uses) (a : D) (u : Uses) := plus (times a v) u

theorem extension (v : Uses) : Extends v (chargeArg v) where
  outer := Usage.replaceInsert v
  step b a u := by
    funext i
    simp only [chargeArg,plus,times]
    rw [Rig.mc _ (v i),Rig.dist,Rig.mc (v i),Rig.mc (v i),Rig.aa]

theorem forced {v F} (e : Extends v F) : F = chargeArg v := by
  funext a u
  obtain ⟨w,rfl⟩ := Origin.ontoD a
  induction w with
  | nil => exact (e.outer u).trans ((extension v).outer u).symm
  | cons b w ih => rw [Origin.measure,e.step,(extension v).step,ih]

/-- The full linearity laws follow by testing just the two kinds of edge. -/
theorem extends_iff (v : Uses) (F : D → Uses → Uses) :
    Extends v F ↔ (∀ u, F 0 u = u) ∧
    F 1 Yuta.Metatheory.zero = v ∧
    (∀ a b u w, F (a+b) (plus u w) = plus (F a u) (F b w)) ∧
    (∀ b a u, F (b*a) (times b u) = times b (F a u)) := by
  constructor
  · intro e
    rw [forced e]
    exact ⟨Usage.replaceInsert v,Usage.replaceFirst v,
      fun a b u w => (Usage.replaceLinear v).add (push a u) (push b w),
      fun b a u => (Usage.replaceLinear v).scale b (push a u)⟩
  · rintro ⟨outer,unit,add,scale⟩
    refine ⟨outer,fun b a u => ?_⟩
    have h := scale (Origin.edge b) 1 Yuta.Metatheory.zero
    have z : times (Origin.edge b) Yuta.Metatheory.zero = Yuta.Metatheory.zero :=
      funext fun _ => (Rig.mc _ _).trans (Rig.zm _)
    rw [Rig.mc _ 1,Rig.om,z,unit] at h
    simpa only [zeroPlus,h] using add (Origin.edge b) a Yuta.Metatheory.zero u

variable {d : Fams} {s : Scope} {a x t A : Expr} {b : Grant}
  {k : YutaUsage.Calls} {bill : Uses}

/-- The very same substitution supplies the typed result and the reduct. -/
theorem enters (s : Scope) (k : YutaUsage.Calls) (b : Grant) (a t x : Expr) :
    let body := (s.put b (s.at_ x)).at_ t
    s.at_ (.app (.lam k b a t) x) = body ∧
    Holds (.step (.app (.lam k b (s.at_ a) (place (up s.sub) t)) (s.at_ x)) body) := by
  refine ⟨atRedex,?_⟩
  have plugEq : Yuta.Term.subst [s.at_ x] (place (up s.sub) t) = (s.put b (s.at_ x)).at_ t := by
    rw [← runPlug,runPlace,plugUp]; rfl
  change Holds (.step _ ((s.put b (s.at_ x)).at_ t))
  rw [← plugEq]
  exact build (.step_fire .fn)

/-- By `forced`, every admissible extension charges exactly `chargeArg`. -/
theorem visible :
    Holds (.ok d s (.app (.lam k b a t) x) A bill) ↔
    Yuta.Typing.Types d.sig s.ctx ((s.put b (s.at_ x)).at_ t) (s.at_ A) ∧
    Asks d.sig s.ctx ⟨b,s.at_ a⟩ ∧ Yuta.Typing.TypeOf d.sig s.ctx (s.at_ a) ∧
    Yuta.Typing.Types d.sig s.ctx (s.at_ x) (s.at_ a) ∧ Gives d.sig s.ctx b (s.at_ x) ∧
    (∃ w, Admit d s false a w) ∧
    (∃ v u, Admit d s b.consumes x v ∧ Admit d (s.put b (s.at_ x)) true t u ∧
      YutaUsage.Fits b (u 0) ∧ chargeArg v b.weight (tail u) = bill) ∧
    Yuta.Typing.Budget s.frame bill := by
  rw [acceptance]
  constructor
  · intro j
    cases j.admit with
    | useApp h => cases h
    | useRedex asks kind typed give ann arg bod fit =>
      exact ⟨atRedex ▸ j.typed,asks,⟨_,kind⟩,typed,give,⟨_,ann⟩,⟨_,_,arg,bod,fit rfl,rfl⟩,j.budget⟩
  · rintro ⟨ty,asks,kind,typed,give,⟨_,ann⟩,⟨v,u,arg,bod,fit,rfl⟩,budget⟩
    exact ⟨(enters s k b a t x).1.symm ▸ ty,.redex asks kind typed give ann arg bod (fun _ => fit),budget⟩
end Yuta.Closure.Cut
