import research.Right.Paths5

namespace Right.Flip5
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Right.Kept3
open Right.Waiting3.Example (N A z constZ)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem started (P) : Started s P allowed env table := by
  refine ⟨state,fun η h e i l => h.2.typed e i ?_ l,fun _ i => (by cases i),?_,fun _ i => by cases i⟩
  · simp only [table,Case.register,frame,Case.more,before,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl <;> rfl
  · intro f i x h
    cases List.mem_singleton.mp i
    cases h

def byBit (m p q x : Expr) := Expr.elim "N" [[],[]] m [p,q] x
def pairTy (a : Expr) := Expr.sigma reuse reuse a N
def pair (a x : Expr) := Expr.pack (pairTy a) x z
def firstTy (x : Expr) := byBit (.lam .many .index N (.univ 0)) N (pairTy N) x
def mot := Expr.lam .many .index N (pairTy (firstTy (.var 0)))
def input := byBit mot (pair N z) (pair (pairTy N) (pair N z)) callZ
def resultTy := pairTy (firstTy callZ)
def pat := Pat.tuple {} (.var {} "x") (.wild {})

theorem readFirst : bindPat 66 pat input resultTy env table =
    .ok (some [("x",pair N z,firstTy callZ)],table) := by cbv

theorem byBitJ {Γ m l p q x}
    (mj : Judges table.env Γ m (UK2.motiveTy "N" n.shape l))
    (pj : Judges table.env Γ p (.app m z)) (qj : Judges table.env Γ q (.app m yes))
    (xj : Judges table.env Γ x N) : Judges table.env Γ (byBit m p q x) (.app m x) := by
  refine Judges.elim (f := n.shape) (ix := []) (l := l) (routes := [[],[]])
    (bs := [p,q]) rfl rfl rfl mj xj .refl ?_
  refine .branch (s := {}) rfl ?_ (.branch (s := {}) rfl ?_ .empty)
  · change Judges _ _ _ (.app (UK2.lift 0 m) z)
    rwa [UK3.lift_zero]
  · change Judges _ _ _ (.app (UK2.lift 0 m) yes)
    rwa [UK3.lift_zero]

theorem NJ {Γ} : Judges table.env Γ N (.univ 0) := .fam (f := n.shape) rfl .nil

theorem pairJ {a x} (aj : Judges table.env [] a (.univ 0)) (xj : Judges table.env [] x a) :
    Judges table.env [] (pair a x) (pairTy a) :=
  .pack (.sigma aj NJ) .refl (.cons (by rw [runEmpty]; exact xj) (.cons (by simpa [N,UK2.subst,mapVars] using noType) .nil))

theorem inputJ : Judges table.env [] input resultTy := by
  have m : Judges table.env [] mot (UK2.motiveTy "N" n.shape 0) := by
    refine Judges.lam NJ (.sigma (l := 0) ?_ NJ)
    refine Judges.cast (byBitJ (x := .var 0) (p := N) (q := pairTy N) (m := .lam .many .index N (.univ 0)) (l := 1) (.lam NJ Judges.univ) ?_ ?_ ?_) ?_
    · exact NJ.cast (UK3.Compute.star (n := 40) (by cbv)).join.symm
    · exact (Judges.sigma NJ NJ).cast (UK3.Compute.star (n := 40) (by cbv)).join.symm
    · simpa [N,UK2.lift,mapVars] using Judges.var (d := table.env) (g := [⟨.index,N⟩]) (i := 0) (b := ⟨.index,N⟩) rfl
    · exact (UK3.Compute.star (n := 40) (by cbv)).join
  have j := pairJ NJ noType
  refine Judges.cast (byBitJ m ?_ ?_ callType) ?_
  · exact j.cast (UK3.Compute.star (n := 80) (by cbv)).join.symm
  · exact (pairJ (.sigma NJ NJ) j).cast (UK3.Compute.star (n := 80) (by cbv)).join.symm
  · exact (UK3.Compute.star (n := 80) (by cbv)).join
theorem firstLive : UK3.In allowed 0 (firstTy callZ) :=
  ⟨⟨trivial,trivial⟩,⟨trivial,⟨trivial,trivial⟩,trivial⟩,.inr rfl,trivial⟩

theorem wrong {η} (e : Ext live θ η) (h : η.glob (waitName 0) = constZ) :
    Ev (η.act (firstTy callZ)) N := by
  apply Even.of
  apply UK3.Star.join
  apply UK3.Compute.star (n := 90)
  simp [firstTy,pairTy,byBit,N,callZ,z,h,Reread.SigMap.act,e.fam,θ]
  cbv

theorem misuse {η} (e : Ext live θ η) (h : η.glob (waitName 0) = constZ) :
    Subject s (· = η) allowed env table input resultTy := by
  refine ⟨⟨⟨?_,⟨firstLive,trivial⟩,?_⟩,inputJ⟩,?_⟩
  · simp [input,mot,pair,pairTy,firstTy,byBit,callZ,N,z,UK3.In,UK3.Ins]
    exact .inr rfl
  · rintro ξ ⟨rfl,_⟩
    have pv : El s.fams (pair N z) (pairTy N) :=
      El.pack (.sigma zv.ty fun _ _ _ => by simpa [N,UK2.subst,mapVars] using zv.ty) zv
        (by simpa [N,UK2.subst,mapVars] using zv)
    apply El.even (El.conv pv _)
    · apply Ev.symm
      apply Even.of
      apply UK3.Star.join
      apply UK3.Compute.star (n := 100)
      simp [input,mot,firstTy,pairTy,pair,byBit,N,callZ,z,h,Reread.SigMap.act,e.fam,θ]
      cbv
    · apply Ev.symm
      apply Even.of
      apply UK3.Star.join
      apply UK3.Compute.star (n := 100)
      simp [resultTy,firstTy,pairTy,byBit,N,callZ,z,h,Reread.SigMap.act,e.fam,θ]
      cbv
  · intro key x f depth focus found k b a B pi
    cases focus with
    | elim step =>
      obtain ⟨rfl,rfl,rfl⟩ := here step
      cases hit.symm.trans found
      cases ty.symm.trans pi
      refine .kernel ⟨⟨trivial,trivial,?_⟩,noType⟩
      rintro ξ ⟨rfl,_⟩
      simpa [N,z,Reread.SigMap.act,e.fam,θ] using zv

theorem impossible : ¬ El s.fams (pair N z) N := by
  intro h
  have sh : Shut (pair N z) := fun _ => by simp [pair,pairTy,N,z]
  obtain ⟨i,r,ys,_,_,ev,_⟩ := h.data declared rfl (f := n) rfl rfl sh (by simp)
  simp only [Ev,pair,OneContext.Many.erase] at ev
  obtain ⟨_,p,q⟩ := ev
  obtain ⟨_,_,_,eq,_⟩ := p.pack
  obtain ⟨_,eq',_⟩ := q.intro
  cases eq.symm.trans eq'

theorem derivedFalse : ¬ DerivedReads s 66 := by
  have j : El s.fams constZ A :=
    .lam arrow fun _ _ _ => by simpa [N,z,UK2.subst,mapVars] using zv
  obtain ⟨η,e,g,h,c⟩ := interpret (u := constZ) (fun _ => by simp [constZ,N,z]) j
  intro r
  obtain ⟨M,_,_,_,post⟩ := (r.bindPat pat input resultTy (started _) (misuse e h)).ok _ _ readFirst
  obtain ⟨ξ,ext,_,out⟩ := post η g rfl
  have bad : El s.fams (ξ.act (pair N z)) (ξ.act (firstTy callZ)) := out _ rfl _ (.head _)
  rw [ext.act (t := pair N z) (n := 0) ⟨⟨trivial,trivial⟩,trivial,trivial⟩,ext.act firstLive] at bad
  apply impossible
  simpa [pair,pairTy,N,z,Reread.SigMap.act,e.fam,θ] using bad.conv (wrong e h)

#print axioms started
#print axioms inputJ
#print axioms readFirst
#print axioms misuse
#print axioms derivedFalse
end Right.Flip5
