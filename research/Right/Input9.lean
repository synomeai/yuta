import research.Right.Beta9
import Yuta.Surface.ReadPatterns

/-! Which inputs can be supplied to the induction? Even the genuine
slot of Argument4 can be given a forged local after registration. -/
namespace Right.Input9
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open Kept3 (s θ live before void outerType impossibleType callZ view)
open Waiting3.Example (N ps z)
open Argument4 (afterFn names bodyE initial localView inspectY badResult)
open Retry6 (marks)

def S : Judgement.Scope := ⟨language s marks view θ,[],view⟩
def slot : Reread.Waiting := ⟨waitName 0,view,initial.toFrame,{},ps,bodyE,outerType⟩

theorem start : Begin S live θ view before := by
  have m := Empty7.here.marked
  exact beginBody (s := s) (M := marks)
    ⟨Kept3.made,Kept3.good,m.names,m.same,m.once,m.eq,m.data,m.known⟩ rfl
    (by rintro _ _ ⟨_,_,_,_,_,i,_⟩; cases i)

theorem origin : Origin [] slot := by
  have h : Trail [] [slot] := ((track 64).lambda {} ps bodyE outerType).ok Argument4.registered .start
  cases h with | push _ o => exact o

theorem forged : ∃ η, Begin S names η localView afterFn ∧
    η.act impossibleType = impossibleType ∧ η.act void = void ∧
    ¬ Is s (One η) names z void := by
  have h := (Begin.back (X := void) start).begin_ start
  have liveA : UK3.In live 0 outerType := ⟨trivial,trivial⟩
  have sh : Shut Argument4.f := fun σ => by simp [Argument4.f,void,z]
  have eq : θ.act outerType = outerType := by cbv
  have member : El s.fams Argument4.f outerType :=
    .lam Beta9.ty fun u sh j => (Argument4.noArg u sh j).elim
  have read : Judgement.Reads S.D S.Φ (inputs θ view.vars) (.lam {} ps bodyE) Argument4.f outerType :=
    .fn fun u sh j => (Argument4.noArg u sh j).elim
  obtain ⟨η,a,r⟩ := h.register (p := {}) (ps := ps) (b := bodyE) liveA origin sh
    (by rw [eq]; exact member) (by rw [eq]; exact read)
  have g := a.stage.here.good
  have j := Argument4.resultTyped a.ext r
  have ee : η.act void = void := by rw [a.ext.act liveA.1]; cbv
  refine ⟨η,⟨a.stage,rfl,?_⟩,?_,ee,?_⟩
  · intro x i
    cases i with
    | head => exact ⟨j.live,j.type,fun _ e => by cases e; exact j.mean η ⟨rfl,g⟩⟩
    | tail _ i => exact (a.begin_ h).vars _ i
  · rw [a.ext.act (show UK3.In live 0 impossibleType from ⟨trivial,trivial⟩)]; cbv
  · intro arg
    have val := arg.mean η rfl
    rw [ee] at val
    exact Argument4.noArg _ (g.shut arg.live) val

theorem notCheck : ¬ CheckRule S 80 := by
  intro ih
  obtain ⟨η,h,_,ev,_⟩ := forged
  have ty : IsTy s (One η) names void := ⟨trivial,fun _ eq => by
    cases eq; rw [ev]; exact Beta9.ty.ofPi.1⟩
  have run := ih h inspectY void ty
  unfold Run at run
  rw [Argument4.checkedNever] at run
  exact DeadEnd.absurd Kept3.declared rfl run

theorem notLambda : ¬ LambdaRule S 80 := by
  intro ih
  obtain ⟨η,h,eq,_,_⟩ := forged
  have ty : IsTy s (One η) names impossibleType := by
    refine ⟨⟨trivial,trivial⟩,?_⟩
    rintro _ rfl
    rw [eq]
    exact .pi Kept3.zv.ty fun _ _ _ => by simpa [void,UK2.subst,mapVars] using Beta9.ty.ofPi.1
  have run := ih h {} ps inspectY impossibleType ty
  unfold Run at run
  rw [Argument4.readImpossible] at run
  obtain ⟨J,ξ,a,_,mem,_⟩ := run
  have val := mem.mean ξ rfl
  change El s.fams _ (ξ.act impossibleType) at val
  rw [a.ext.act ty.live,eq] at val
  exact Kept3.noClosed ⟨_,a.stage.here.good.shut mem.live,val⟩

#print axioms forged
#print axioms notCheck
#print axioms notLambda
end Right.Input9
