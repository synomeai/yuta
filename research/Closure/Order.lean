import research.Closure.Separation
import research.Four.Limits

namespace Yuta.Closure.Order
open Yuta.Term Yuta.Metatheory Yuta.Admission
open Yuta.Four (first second)
open Separation (d)

def choose (swap : Bool) (t x y : Expr) :=
  splice t (if swap then [y,x] else [x,y])

theorem commutes (swap : Bool) (s : Yuta.Metatheory.Sub) (t x y : Expr) :
    run s (choose swap t x y) = choose swap (run (raises s 2) t) (run s x) (run s y) := by
  cases swap <;> simp only [choose,Bool.false_eq_true,ite_false,ite_true,natural,List.length_cons,
    List.length_nil,List.map_cons,List.map_nil]

def annotation := Expr.sigma (.pass .reuse) (.pass .reuse) (.univ 1) (.univ 1)
def subject := Expr.pack annotation first second
def test := Expr.split subject (.univ 1) (.var 0)

private theorem pairTy : Yuta.Typing.Types {} [] subject annotation := by
  refine .pack (a := .univ 1) (e := .univ 1) (b := .pass .reuse) (c := .pass .reuse)
    (.sigma (l := 2) (r := 2) .univ .univ) (.refl _) (.cons ?_ (.cons ?_ .nil))
  · simp only [Yuta.Term.subst,mapVars]; exact .univ
  · simp only [Yuta.Term.subst,mapVars]; exact .pi (l := 1) (r := 1) .univ .univ

private theorem wholeTy : Yuta.Typing.Types {} [] test (.univ 1) := by
  have v := Yuta.Typing.Derivation.var (conversion := true) (d := {}) (g := [⟨.pass .reuse,.univ 1⟩,⟨.pass .reuse,.univ 1⟩])
    (i := 0) (b := ⟨.pass .reuse,.univ 1⟩) rfl
  have b : Yuta.Typing.Types {} [⟨.pass .reuse,.univ 1⟩,⟨.pass .reuse,.univ 1⟩]
      (.var 0) (exposePair annotation (.univ 1)) := by
    simpa [Binder.index,exposePair,lift,mapVars] using v
  simpa [test,Yuta.Term.subst,mapVars] using
    (Yuta.Typing.Derivation.split (b := .pass .reuse) (c := .pass .reuse) (a := .univ 1)
      (u := .univ 1) (m := .univ 1) (l := 2) pairTy (.refl _) .univ b)

private theorem pairUse : Admit d {} true subject Yuta.Metatheory.zero := by
  have p : Admit d {} true subject
      (plus (times ((YutaUsage.Mode.pass .reuse).weight) Yuta.Metatheory.zero)
        (times ((YutaUsage.Mode.pass .reuse).weight) Yuta.Metatheory.zero)) := by
    refine .usePack (b := .pass .reuse) (c := .pass .reuse) (l := .univ 1) (r := .univ 1)
      ?_ (.useSigma (fun _ => ⟨_,.refl,by simp [Scope.at_,Yuta.Admission.place,copies]⟩) (fun _ => ⟨_,.refl,by simp [Scope.at_,Yuta.Admission.place,copies]⟩) .useUniv .useUniv)
      .useUniv (.usePi (fun h => by cases h) .useUniv .useUniv) (fun h => by cases h) (fun h => by cases h)
    simp only [Scope.at_,Yuta.Admission.place,annotation]; exact .refl _
  have z (w : YutaUsage.D) : plus (times w Yuta.Metatheory.zero) (times w Yuta.Metatheory.zero) = Yuta.Metatheory.zero := by
    funext i
    change w * 0 + w * 0 = 0
    rw [YutaUsage.Rig.mc w,YutaUsage.Rig.zm,YutaUsage.Rig.za]
  rwa [z] at p

theorem legal : Holds (.ok d {} test (.univ 1) Yuta.Metatheory.zero) := by
  apply acceptance.mpr
  refine ⟨?_,?_,fun i e h => by simp [Scope.frame] at h⟩
  · simpa [test,subject,annotation,first,second,Scope.at_,Yuta.Admission.place,up,d] using wholeTy
  · have v : Admit d {} true test (plus Yuta.Metatheory.zero (tail (tail (delta 0)))) := by
      refine .split (b := .pass .reuse) (c := .pass .reuse) (a := .univ 1) (e := .univ 1)
        ?_ ⟨2,.sigma (l := 2) (r := 2) .univ .univ⟩ pairUse .useUniv (.useVar (by decide)) ?_
      · simpa [subject,annotation,first,second,Scope.at_,Yuta.Admission.place,d] using pairTy
      · intro _; constructor <;> decide
    have z : plus Yuta.Metatheory.zero (tail (tail (delta 0))) = Yuta.Metatheory.zero := by
      funext i; simp [plus,tail,delta,Yuta.Metatheory.zero,YutaUsage.Rig.za]
    exact z ▸ v

def output (swap : Bool) := choose swap (.var 0) first second

theorem orderMatters :
    Holds (.step test (output false)) ∧
    (∀ b, Holds (.ok d {} (output b) (.univ 1) Yuta.Metatheory.zero)) ∧
    ¬ Holds (.meet (output false) (output true)) := by
  have f : output false = second := by
    simp [output,choose,splice,Yuta.Term.subst,mapVars,lift_zero]
  have t : output true = first := by
    simp [output,choose,splice,Yuta.Term.subst,mapVars,lift_zero]
  refine ⟨build (.step_fire .pair),?_,?_⟩
  · intro b
    apply acceptance.mpr
    cases b
    · rw [f]
      refine ⟨?_,.usePi (fun h => by cases h) .useUniv .useUniv,fun i e h => by simp [Scope.frame] at h⟩
      simp only [Scope.at_,Yuta.Admission.place,second,first]; exact .pi (l := 1) (r := 1) .univ .univ
    · rw [t]
      exact ⟨.univ,.useUniv,fun i e h => by simp [Scope.frame] at h⟩
  · rw [f,t]
    intro p
    exact Four.nonunique.2.2 (Join.symm (sound p))
end Yuta.Closure.Order
