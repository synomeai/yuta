import research.PrinciplesClosureSeparation
import research.PrinciplesDeriveLimits

namespace Yuta.Closure.Order
open UK2 UK3 OneContext
open Yuta.Four (first second)
open Separation (d)

def choose (swap : Bool) (t x y : Expr) :=
  splice t (if swap then [y,x] else [x,y])

theorem commutes (swap : Bool) (s : UK3.Sub) (t x y : Expr) :
    run s (choose swap t x y) = choose swap (run (raises s 2) t) (run s x) (run s y) := by
  cases swap <;> simp only [choose,Bool.false_eq_true,ite_false,ite_true,natural,List.length_cons,
    List.length_nil,List.map_cons,List.map_nil]

def annotation := Expr.sigma (.pass .reuse) (.pass .reuse) (.univ 1) (.univ 1)
def subject := Expr.pack annotation first second
def test := Expr.split subject (.univ 1) (.var 0)

private theorem pairTy : Param.Types {} [] subject annotation := by
  refine .pack (a := .univ 1) (e := .univ 1) (b := .pass .reuse) (c := .pass .reuse)
    (.sigma (l := 2) (r := 2) .univ .univ) (.refl _) (.cons ?_ (.cons ?_ .nil))
  · simp only [UK2.subst,mapVars]; exact .univ
  · simp only [UK2.subst,mapVars]; exact .pi (l := 1) (r := 1) .univ .univ

private theorem wholeTy : Param.Types {} [] test (.univ 1) := by
  have v := Param.Types.var (d := {}) (g := [⟨.pass .reuse,.univ 1⟩,⟨.pass .reuse,.univ 1⟩])
    (i := 0) (b := ⟨.pass .reuse,.univ 1⟩) rfl
  have b : Param.Types {} [⟨.pass .reuse,.univ 1⟩,⟨.pass .reuse,.univ 1⟩]
      (.var 0) (exposePair annotation (.univ 1)) := by
    simpa [Binder.index,exposePair,lift,mapVars] using v
  simpa [test,UK2.subst,mapVars] using
    (Param.Types.split (b := .pass .reuse) (c := .pass .reuse) (a := .univ 1)
      (u := .univ 1) (m := .univ 1) (l := 2) pairTy (.refl _) .univ b)

private theorem pairUse : Admit d {} true subject UK3.zero := by
  have p : Admit d {} true subject
      (plus (times ((YutaUsage.Mode.pass .reuse).weight) UK3.zero)
        (times ((YutaUsage.Mode.pass .reuse).weight) UK3.zero)) := by
    refine .pack (b := .pass .reuse) (c := .pass .reuse) (l := .univ 1) (r := .univ 1)
      ?_ (.sigma (fun _ => ⟨_,.refl,by simp [Scope.at_,OneContext.place,copies]⟩) (fun _ => ⟨_,.refl,by simp [Scope.at_,OneContext.place,copies]⟩) .univ .univ)
      .univ (.pi (fun h => by cases h) .univ .univ) (fun h => by cases h) (fun h => by cases h)
    simp only [Scope.at_,OneContext.place,annotation]; exact .refl _
  have z (w : YutaUsage.D) : plus (times w UK3.zero) (times w UK3.zero) = UK3.zero := by
    funext i
    change w * 0 + w * 0 = 0
    rw [YutaUsage.Rig.mc w,YutaUsage.Rig.zm,YutaUsage.Rig.za]
  rwa [z] at p

theorem legal : Holds (.ok d {} test (.univ 1) UK3.zero) := by
  apply acceptance.mpr
  refine ⟨?_,?_,fun i e h => by simp [Scope.frame] at h⟩
  · simpa [test,subject,annotation,first,second,Scope.at_,OneContext.place,up,d] using wholeTy
  · have v : Admit d {} true test (plus UK3.zero (tail (tail (delta 0)))) := by
      refine .split (b := .pass .reuse) (c := .pass .reuse) (a := .univ 1) (e := .univ 1)
        ?_ ⟨2,.sigma (l := 2) (r := 2) .univ .univ⟩ pairUse .univ (.var (by decide)) ?_
      · simpa [subject,annotation,first,second,Scope.at_,OneContext.place,d] using pairTy
      · intro _; constructor <;> decide
    have z : plus UK3.zero (tail (tail (delta 0))) = UK3.zero := by
      funext i; simp [plus,tail,delta,UK3.zero,YutaUsage.Rig.za]
    exact z ▸ v

def output (swap : Bool) := choose swap (.var 0) first second

theorem orderMatters :
    Holds (.step test (output false)) ∧
    (∀ b, Holds (.ok d {} (output b) (.univ 1) UK3.zero)) ∧
    ¬ Holds (.meet (output false) (output true)) := by
  have f : output false = second := by
    simp [output,choose,splice,UK2.subst,mapVars,lift_zero]
  have t : output true = first := by
    simp [output,choose,splice,UK2.subst,mapVars,lift_zero]
  refine ⟨build (.step_fire .pair),?_,?_⟩
  · intro b
    apply acceptance.mpr
    cases b
    · rw [f]
      refine ⟨?_,.pi (fun h => by cases h) .univ .univ,fun i e h => by simp [Scope.frame] at h⟩
      simp only [Scope.at_,OneContext.place,second,first]; exact .pi (l := 1) (r := 1) .univ .univ
    · rw [t]
      exact ⟨.univ,.univ,fun i e h => by simp [Scope.frame] at h⟩
  · rw [f,t]
    intro p
    exact Four.nonunique.2.2 (Join.symm (sound p))
end Yuta.Closure.Order
