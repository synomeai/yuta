import research.Right.Dependent5

/-! Raw UK3 conversion does not use a fact learned by shapeOf. -/
namespace Right.Conversion5
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Right.Kept3 Right.Flip5
open Right.Waiting3.Example (N A z nm)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def u := Expr.global (freshName 0)
def branch := {before with facts := [(u,z)]}
def domain := firstTy u
def arrowTy := Expr.pi .many reuse domain N
def active := (branch.more N).register env {} Flip5.params flipBody arrowTy

theorem learned : shapeOf u "N" [] ⟨[],[]⟩ 0 env before = .ok ((),branch) := by cbv
theorem branchStart : Started s (· = θ) live env branch := by
  have m : Made live env branch :=
    {start with reserved := ⟨start.reserved.live,start.reserved.entries,start.reserved.table⟩, facts := fun p hp => by cases List.mem_singleton.mp hp; exact ⟨.inr rfl,trivial⟩}
  refine ⟨⟨m,?_,fun _ i => (by cases i),fun _ i => (by cases i),?_⟩,
    fun η g e he l => g.2.typed e he ?_ l,fun _ i => (by cases i),
    fun _ i => (by cases i),?_⟩
  · intro a ha b hb _
    exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
  · intro p hp
    cases List.mem_singleton.mp hp
    exact ⟨N,.global (e := ⟨freshName 0,⟨reuse,N⟩,.external⟩) (i := 0) (.head _) rfl,
      .intro (f := n.shape) (row := ⟨[],[]⟩) rfl rfl .nil⟩
  · cases List.mem_singleton.mp he; rfl
  · intro p hp
    cases List.mem_singleton.mp hp
    exact ⟨fun h => (by cases h),fun h => by cases h⟩

theorem branchGood : Good live θ s env branch :=
  {valid with facts := fun p hp => by cases List.mem_singleton.mp hp; apply Agree.of; cbv; exact ⟨_,.refl,.refl⟩}

theorem checkedZ : check 64 (nm "Z") domain env branch = .ok (z,branch) := by cbv
theorem registeredHere : Reread.lambda 64 {} Flip5.params flipBody arrowTy env branch =
    .ok ((.global (waitName 0),arrowTy),active) := by cbv
theorem appliedHere : Reread.apply 64 {} (.global (waitName 0)) arrowTy [nm "Z"] env active =
    .ok ((callZ,N),active) := by cbv

def other : Reread.SigMap := {glob := fun _ => yes}
theorem distinct : ¬ UK3.Join N domain := by
  rintro ⟨w,p,q⟩
  have steady : other.Steady :=
    ⟨fun _ _ => by simp [other,yes],fun _ _ i => (by cases i),
      fun _ => ⟨Nat.le_refl _,fun _ _ i => by cases i⟩,fun _ => rfl⟩
  have j := (Reread.SigMap.join steady p).trans (Reread.SigMap.join steady q).symm
  have norm : UK3.Star (other.act domain) (pairTy N) := UK3.Compute.star (n := 100) (by cbv)
  have b := (j.trans norm.join).unique (by cbv) (by cbv)
  simp [other,N,pairTy,Reread.SigMap.act] at b

theorem rawFails : ¬ Judges branch.env [] z domain := by
  have j : Judges branch.env [] z N := .intro (f := n.shape) (row := ⟨[],[]⟩) rfl rfl .nil
  exact fun k => distinct (uniqueByNames branchStart.unique j k)

theorem noRawCall (a) : ¬ Judges active.env [] callZ a := by
  have unique : UniqueNames active.env.globals := by
    intro e he g hg eq
    simp only [active,Case.register,Case.more,branch,before,List.mem_cons,List.not_mem_nil,or_false] at he hg
    rcases he with rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl <;> first | rfl | contradiction
  have fn : Judges active.env [] (.global (waitName 0)) arrowTy :=
    .global (e := ⟨waitName 0,⟨reuse,arrowTy⟩,.external⟩) (i := 0) (.head _) rfl
  have j : Judges active.env [] z N := .intro (f := n.shape) (row := ⟨[],[]⟩) rfl rfl .nil
  exact fun k => distinct (uniqueByNames unique j (appliedAt unique fn k).1)

theorem typeOfDomain : Judges branch.env [] domain (.univ 0) := by
  have j : Judges branch.env [] N (.univ 0) := .fam (f := n.shape) rfl .nil
  have p : Judges branch.env [] (pairTy N) (.univ 0) :=
    .sigma j (.fam (f := n.shape) rfl .nil)
  let m := Expr.lam .many .index N (.univ 0)
  have jm : Judges branch.env [] m (UK2.motiveTy "N" n.shape 1) := .lam j Judges.univ
  have z' : Judges branch.env [] u N :=
    .global (e := ⟨freshName 0,⟨reuse,N⟩,.external⟩) (i := 0) (.head _) rfl
  refine Judges.cast (Judges.elim (f := n.shape) (ix := []) (l := 1) (routes := [[],[]])
    (bs := [N,pairTy N]) rfl rfl rfl jm z' .refl ?_) ?_
  · refine .branch (s := {}) rfl ?_ (.branch (s := {}) rfl ?_ .empty)
    · exact j.cast (UK3.Compute.star (n := 80) (by cbv)).join.symm
    · exact p.cast (UK3.Compute.star (n := 80) (by cbv)).join.symm
  · exact (UK3.Compute.star (n := 80) (by cbv)).join

theorem expected : IsTy s (Now s (· = θ) live env branch) live domain := by
  refine ⟨⟨⟨trivial,trivial⟩,⟨trivial,⟨trivial,trivial⟩,trivial⟩,.inr rfl⟩,?_⟩
  rintro η ⟨rfl,_⟩
  apply zv.ty.conv
  apply Ev.symm
  apply Even.of
  apply UK3.Star.join
  exact UK3.Compute.star (n := 80) (by cbv)

theorem settledDomain : settle domain env branch = .ok (N,branch) := by cbv

theorem notPreserved :
    ¬ (∀ {v c d t a} e, Started s (· = θ) live v c →
      IsTy s (Now s (· = θ) live v c) live a → Judges c.env [] a (.univ 0) →
      check 64 e a v c = .ok (t,d) → Judges d.env [] t a) :=
  fun h => rawFails (h _ branchStart expected typeOfDomain checkedZ)

theorem caseZ : InCase s (· = θ) live env branch z domain := by
  refine .conv (.kernel (a' := N) ⟨⟨trivial,trivial,?_⟩,?_⟩) expected.live ⟨N,by cbv,by cbv⟩
  · rintro η ⟨rfl,_⟩
    simpa [N,z,Reread.SigMap.act,θ] using zv
  · exact .intro (f := n.shape) (row := ⟨[],[]⟩) rfl rfl .nil

theorem caseCall : ∃ η, Good allowed η s env active ∧
    InCase s (· = η) allowed env active callZ N := by
  have k : UK3.In live 0 arrowTy := ⟨expected.live,trivial⟩
  have m := branchStart.toMade.back (laterMore branch N) rfl
  have good' := branchGood.back branchStart.toMade (laterMore branch N) rfl
  have a : El s.fams flip (θ.act arrowTy) := by
    apply flipValue.conv
    apply Ev.symm
    apply Even.of
    apply UK3.Star.join
    exact UK3.Compute.star (n := 90) (by cbv)
  obtain ⟨η,e,g,_⟩ := good'.register (p := {}) (ps := Flip5.params) (b := flipBody)
    m k (fun _ => by simp [Flip5.flip,N,z,yes,UK3.up]) a
  refine ⟨η,g,?_⟩
  have j : InCase s (· = η) allowed env active z N := by
    refine .kernel ⟨⟨trivial,trivial,?_⟩,.intro (f := n.shape) (row := ⟨[],[]⟩) rfl rfl .nil⟩
    rintro ξ ⟨rfl,_⟩
    simpa [N,z,Reread.SigMap.act,e.fam,θ] using zv
  have r := InCase.call (f := ⟨waitName 0,env,(branch.more N).toFrame,{},Flip5.params,flipBody,arrowTy⟩)
    (k := .many) (b := reuse) (B := N)
    (m.register (p := {}) (ps := Flip5.params) (b := flipBody) k).2 (.head _) (by cbv) j
  simp only [show UK2.subst [z] N = N by simp [N,UK2.subst,mapVars]] at r
  exact r

#print axioms caseZ
#print axioms caseCall
#print axioms typeOfDomain
#print axioms expected
#print axioms notPreserved
#print axioms learned
#print axioms branchStart
#print axioms branchGood
#print axioms checkedZ
#print axioms rawFails
#print axioms registeredHere
#print axioms appliedHere
#print axioms noRawCall
end Right.Conversion5
