import Yuta.Surface.ReadFunction
import research.Right.Empty7
import research.Right.Argument4

/-! A pointwise correct closure need not reduce to the same kernel
expression as the saved source. Both outer arguments below are typed. -/
namespace Right.Beta9
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open Kept3 (s θ live before void outerType callZ)
open Waiting3.Example (N z nm branch mods)
open Flip5 (env yes)
open Retry6 (marks)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def ps : List Surface.Param := [.mk {} none "x" none,.mk {} none "y" none]
def rhs := branch "Z"
def A := Expr.pi .many reuse N outerType
def actual := Expr.lam .many reuse void z
def other := Expr.lam .many reuse N (.lam .many reuse void yes)
def slot : Reread.Waiting := ⟨waitName 0,env,(before.more N).toFrame,{},ps,rhs,A⟩
def after := (before.more N).register env {} ps rhs A
def context : Judgement.Scope := ⟨language s marks env θ,[],env⟩

theorem saved : lambda 64 {} ps rhs A env before = .ok ((.global slot.name,A),after) := by cbv
theorem forced : goesOn 64 callZ env after = .ok (some actual,after.more void) := by cbv
theorem own : called 63 slot z env after = .ok (actual,after.more void) := by cbv

theorem initial : Begin context live θ env before := by
  have m := Empty7.here.marked
  exact ⟨⟨⟨Flip5.start,Flip5.valid,m.names,m.same,m.once,m.eq,m.data,m.known⟩,
    fun _ i => (by cases i),.nil,fun _ _ h => by obtain ⟨_,_,_,_,_,i,_⟩ := h; cases i⟩,
    rfl,fun _ i => by cases i⟩

theorem origin : Origin [] slot := by
  have h : Trail [] [slot] := ((track 64).lambda {} ps rhs A).ok saved .start
  cases h with | push _ o => exact o

theorem sameSource : Judgement.Reads context.D [] [] (.lam {} ps rhs) other A := by
  apply Judgement.Reads.fn
  intro x sh j
  rw [show UK2.subst [x] outerType = outerType by simp [outerType,N,void,UK2.subst,mapVars]]
  apply Judgement.Reads.fn
  intro y hy ey
  exact (Argument4.noArg y hy ey).elim

theorem ty : Ty s.fams outerType :=
  .pi (Ty.fam Kept3.declared rfl (f := Kept3.empty) rfl trivial)
    fun _ _ _ => by simpa [N,UK2.subst,mapVars] using Kept3.zv.ty

theorem member : El s.fams other A := by
  have tyA : Ty s.fams A :=
    .pi Kept3.zv.ty fun _ _ _ => by simpa [outerType,N,void,UK2.subst,mapVars] using ty
  refine El.lam tyA fun x _ _ => ?_
  simp only [outerType,void,N,yes,UK2.subst,mapVars,List.map_nil]
  exact El.lam ty fun y sh j => (Argument4.noArg y sh j).elim

theorem apart : ¬ Ev (.app other z) actual := by
  intro h
  have p : Ev (.app (.app other z) z) yes := by
    apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 30); cbv
  have q : Ev (.app actual z) z := by
    apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 30); cbv
  have bad : Ev yes z := p.symm.trans ((h.app (.refl z)).trans q)
  cases bad.ofIntro.2.1

theorem asFunction (K : Nat) :
    At s marks mods K (.fn "M" [] ["x","y"] rhs) other A := by
  have g : Globals context.D mods "M" (K + cost 1) := by
    rintro x t a ⟨f,⟨_,_,_,_,_,i,_⟩,_⟩
    cases i
  exact sameSource.sound (N := 1) (K := K) (fun _ i => by cases i) g .nil rfl

abbrev live' := WithName live (before.more N)
theorem expansion :
    ∃ η, Begin context live' η env after ∧
      Is s (One η) live' z N ∧ Is s (One η) live' callZ outerType ∧
      ¬ Ev (η.act callZ) (η.act actual) := by
  have adv := Begin.back (X := N) initial
  have h := adv.begin_ initial
  have liveA : UK3.In live 0 A := ⟨trivial,trivial,trivial⟩
  have sh : Shut other := fun σ => by simp [other,N,void,yes]
  have eq : θ.act A = A := by cbv
  obtain ⟨η,step,r⟩ := h.register (p := {}) (ps := ps) (b := rhs) liveA origin sh
    (by rw [eq]; exact member) (by rw [eq]; exact sameSource)
  have f : η.glob (waitName 0) = other := r
  have ex := step.ext
  have dom : η.act N = N := by rw [ex.act (show UK3.In live 0 N from trivial)]; cbv
  have arg : η.act z = z := by rw [ex.act (show UK3.In live 0 z from trivial)]; cbv
  have cod : η.act outerType = outerType := by rw [ex.act liveA.2]; cbv
  have act : η.act actual = actual := by rw [ex.act (show UK3.In live 0 actual from ⟨trivial,trivial⟩)]; cbv
  have app : η.act callZ = .app other z := by
    change η.act (.app (.global (waitName 0)) z) = _
    rw [Reread.SigMap.act,Reread.SigMap.act,f,arg]
  refine ⟨η,step.begin_ h,⟨trivial,trivial,?_⟩,⟨⟨.inr rfl,trivial⟩,⟨trivial,trivial⟩,?_⟩,?_⟩
  · intro _ e; cases e; rw [dom,arg]; exact Kept3.zv
  · intro _ e; cases e; rw [app,cod]
    simpa [N,outerType,void,UK2.subst,mapVars] using member.app Kept3.zv
  · rw [app,act]; exact apart

def Uniform := Begins context fun L η v c => ∀ x a, Is s (One η) L x a →
  Run context L η v c (goesOn 64 x) fun J ξ r => ∀ y, r = some y →
    Is s (One ξ) J y a ∧ Ev (η.act x) (ξ.act y)

theorem notUniform : ¬ Uniform := by
  intro ih
  obtain ⟨η,h,_,j,ne⟩ := expansion
  have r := ih h callZ outerType j
  unfold Run at r
  rw [forced] at r
  obtain ⟨J,ξ,step,res⟩ := r
  have eq := (res actual rfl).2
  rw [step.ext.act (show UK3.In live' 0 actual from ⟨trivial,trivial⟩)] at eq
  exact ne eq

#print axioms asFunction
#print axioms expansion
#print axioms notUniform
#print axioms saved
#print axioms forced
#print axioms sameSource
#print axioms apart
end Right.Beta9
