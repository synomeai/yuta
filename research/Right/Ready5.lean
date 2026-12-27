import research.Right.Conversion5
import Yuta.Surface.Typing

namespace Right
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Kept3
open Waiting3.Example (N A z nm constZ)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace Argument4

theorem excludes {v η} (g : Good names η s v afterFn) (eq : η.act void = void) :
    ¬ ReadyValue s (· = η) names v afterFn callZ N := by
  intro j
  have k := j.domains (f := afterFn.waiting.head (by decide)) .head (by cbv)
    (k := .many) (b := reuse) (A := void) (B := N) (by cbv)
  have bad := k.toIs.mean η ⟨rfl,g⟩
  rw [eq] at bad
  exact noArg _ (g.shut k.toIs.live) bad

theorem excludesCall : ∃ η, Good names η s view afterFn ∧
    Is s (Now s (· = η) names view afterFn) names callZ N ∧
    ¬ ReadyValue s (· = η) names view afterFn callZ N := by
  obtain ⟨η,e,g,h⟩ := hasValue
  exact ⟨η,g,resultTyped e h,excludes g (by simp [void,Reread.SigMap.act,e.fam,θ])⟩

theorem excludesLocal : ∃ η, Good names η s localView afterFn ∧
    ¬ Ready s (· = η) names localView afterFn := by
  obtain ⟨η,_,g,eq,_⟩ := invalidView
  have he : η.act void = void := by
    rw [impossibleType,Reread.SigMap.act] at eq
    exact (Expr.pi.inj eq).2.2.2
  exact ⟨η,g,fun m => excludes g he (m.locals ("y",callZ,N) (.head _))⟩

#print axioms excludesCall
#print axioms excludesLocal
end Argument4

namespace Flip5
theorem initialReady : Ready s (· = θ) live env before := by
  refine ⟨start,?_,fun η g e i l => g.2.typed e i ?_ l,
    fun _ i => (by cases i),fun _ i => (by cases i),fun _ i => (by cases i),fun _ i => by cases i⟩
  · intro a ha b hb _
    exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
  · cases List.mem_singleton.mp i; rfl

def innerRun := Reread.within [("b",Expr.global (freshName before.next),N)]
  (Reread.lambda 63 {} [] flipBody (UK2.subst [.global (freshName before.next)] N))

theorem opensBit : innerRun env frame =
    .error (.open_ (.global (freshName before.next)) N []) := by cbv

theorem step : LambdaStep s 63 (· = θ) live env before {} params flipBody A := by
  intro k b a t eq
  have settled : settleIn env.w.defs before.facts A = .ok A := by cbv
  cases settled.symm.trans eq
  constructor
  · refine ⟨fun r d ok => ?_,fun u T ws q => ?_,fun ws q => ?_⟩
    · cases opensBit.symm.trans ok
    · cases opensBit.symm.trans q
      have m := start.more (a := N) trivial
      refine ⟨_,_,.refl _ _,rfl,m,.inr rfl,trivial,fun η g p => ⟨η,.refl _ _,g,?_⟩⟩
      exact (freshIs (P := (· = θ)) start (a := N)
        ⟨trivial,by rintro _ ⟨rfl,_⟩; simpa [N,Reread.SigMap.act,θ] using zv.ty⟩).2.mean η ⟨p,g⟩
    · cases opensBit.symm.trans q
  · rintro _ η ⟨rfl,_⟩
    simp only [Realizer,show θ.act N = N by simp [N,Reread.SigMap.act,θ]]
    refine ⟨.elim "N" [[],[]] (.lam .many reuse N N) [yes,z] (.var 0),
      fun _ => by simp [N,yes,z,UK3.up],?_⟩
    intro x _ j
    exact (flipValue.app j).even Ev.beta

theorem typedLambda : AsIs s (· = θ) live env before A
    (Reread.lambda 64 {} params flipBody A) :=
  readLambda initialReady.toMade ⟨⟨trivial,trivial⟩,by
    rintro _ ⟨rfl,_⟩
    simpa [A,N,Reread.SigMap.act,θ] using arrow⟩ step

theorem typedPattern : ∃ η, Good allowed η s env table ∧
    ReadyValue s (· = η) allowed env table callZ N ∧
    PatPath s env 65 (· = η) allowed table (.ctor {} "S" []) callZ ∧
    VarsIs s (· = η) allowed env table (bindPat 65 (.ctor {} "S" []) callZ N) := by
  obtain ⟨η,g,j,path⟩ := positive
  have d : Domains s (· = η) allowed env table callZ := (path callZ (by cbv) (by cbv)).1
  have pat : PatPath s env 65 (· = η) allowed table (.ctor {} "S" []) callZ :=
    ⟨path,fun _ _ _ _ _ _ _ => trivial⟩
  exact ⟨η,g,⟨.kernel j,d⟩,pat,(readPatterns declared rfl 65).one state.toMade j.toIs pat⟩

theorem matchesYes : bindPat 65 (.ctor {} "S" []) callZ N env table =
    .ok (some [],table) := by cbv

theorem constantExcluded {η} {P : Reread.SigMap → Prop} (p : P η)
    (sub : ∀ ξ, P ξ → Ext live θ ξ) (g : Good allowed η s env table)
    (h : η.glob (waitName 0) = constZ) :
    ¬ RealizesTable s P allowed env table := by
  have e := sub η p
  intro tableOK
  have arg : ReadyValue s P allowed env table z N := by
    refine ⟨.kernel ⟨⟨trivial,trivial,?_⟩,noType⟩,fun h => by cases h⟩
    rintro ξ ⟨q,_⟩
    simpa [N,z,Reread.SigMap.act,(sub ξ q).fam,θ] using zv
  have path : CheckedPath s env 62 P allowed table z := by
    intro u q w
    have settled : settleIn env.w.defs table.facts z = .ok z := by cbv
    cases settled.symm.trans q
    exact (Bool.false_ne_true ((show UK3.mentions (table.waiting.map (·.name)).contains z = false by cbv).symm.trans w)).elim
  obtain ⟨_,_,_,_,post⟩ :=
    (tableOK slot (List.mem_of_find?_eq_some hit) 62 z _ _ _ _ ty arg path).ok _ _ calledYes
  obtain ⟨ξ,ext,_,agree⟩ := post η g p
  have same : Agree η callZ yes :=
    (ext.agree (n := 0) (m := 0) (a := callZ) (b := yes) ⟨.inr rfl,trivial⟩ trivial).mp agree
  have actual : Agree η callZ z := by
    apply Agree.of
    apply UK3.Star.join
    apply UK3.Compute.star (n := 100)
    simp [callZ,h,z,Reread.SigMap.act,e.fam,θ]
    cbv
  have bad := same.symm.trans actual
  simp [Agree,z,yes,Reread.SigMap.act,OneContext.Many.erase] at bad
  cases bad.ofIntro.2.1

def afterLambda := After s (· = θ) live env before
  (fun η => El s.fams (η.act (.global (waitName 0))) (η.act A))

/-- The standard continuation for AsIs forgets which function was chosen. -/
theorem afterFails : ¬ Ready s afterLambda allowed env table := by
  have j : El s.fams constZ A :=
    .lam arrow fun _ _ _ => by simpa [N,z,UK2.subst,mapVars] using zv
  obtain ⟨η,e,g,h,c⟩ := interpret (u := constZ) (fun _ => by simp [constZ,N,z]) j
  have p : afterLambda η := by
    refine ⟨?_,θ,rfl,valid,e⟩
    simpa [A,N,Reread.SigMap.act,h,e.fam,θ] using j
  intro ready
  exact constantExcluded p (fun ξ q => by obtain ⟨_,_,rfl,_,e⟩ := q; exact e) g h ready.table

#print axioms afterFails
#print axioms constantExcluded
#print axioms initialReady
#print axioms step
#print axioms typedLambda
#print axioms typedPattern
#print axioms matchesYes
end Flip5
end Right
