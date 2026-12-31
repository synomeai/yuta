import Yuta.Ownership.JointLayout

namespace AutoRegion.Joint.DirectHeap
open Yuta.Term Surface.Machine
open Yuta.Admission (Fams Scope Issued)
variable {D : Fams} {S : Scope} {t : Expr}

open IssuedMemory (Permits Mem)
open Research.Ownership (Rights)

section
open Yuta.Admission Yuta.Metatheory
open Research.Ownership (noneHeld Join)

structure Input (D : Fams) (S P : Scope) (u : Uses) (g : List Value) (ps : List Ptr)
    (s : Store) (m : Mem) (a f : Rights)
    (ρ : Sub := Expr.var) (live : List Bool := S.names.map (·.live)) : Prop where
  fr : Frame D true live g S ρ (used u)
  perm : Permits P S
  last : ∀ i, P.names[i]? = some (.linear) → Last u i
  env : RepOn s g ps u
  fit : Layout P ps u s m a f
  back : Backed s m

variable {P : Scope} {u v : Uses} {g : List Value} {ρ : Sub} {live : List Bool}

-- Insert one unused variable immediately beyond the scope. Invariance
-- under this weakening forces the entire unused suffix to vanish.
private theorem gap (i : Nat) : ∃ r : Ren, r.Fixes i ∧ r.back i = none := by
  induction i with
  | zero => exact ⟨.fresh,fun _ h => False.elim (Nat.not_lt_zero _ h),rfl⟩
  | succ i ih =>
    obtain ⟨r,h,e⟩ := ih
    exact ⟨r.up,h.up,by simp [Ren.up,e]⟩

theorem outsideCost (ad : Admit D S true t u) (i : Nat) (h : S.names.length ≤ i) :
    u i = 0 := by
  obtain ⟨r,f,e⟩ := gap i
  exact (congrFun (ad.fixed (r := r) (fun j l => f j (Nat.lt_of_lt_of_le l h))).2 i).symm.trans
    (r.pullNo e _)

theorem Input.empty (no : ∀ i, ¬ used u i) :
    Input D {} {} u [] [] #[] Research.Ownership.empty noneHeld noneHeld := by
  have vacant : ∀ p, graph #[] p = none := by simp [graph,Cells.graph]
  refine ⟨⟨?_,?_,fun i _ e => (no i e).elim,?_⟩,fun _ h => h,?_,fun _ _ => .absent,
    ⟨Research.Ownership.initial,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [Yuta.Typing.Maps,Yuta.Metatheory.ContextMap.empty,IssuedMemory.Assigned,IssuedMemory.Holds,
    noneHeld,Regions.OK,vacant,slots,Backed,BackedSize,Research.Ownership.empty]

/-- A reduction can reduce unrestricted demand. At an exclusive slot the
usage preorder forces equality, so no ticket has to be created or moved. -/
theorem Input.within {ps h m a f} (source : Input D S P u g ps h m a f ρ live)
    (le : Within v u) : Input D S P v g ps h m a f ρ live := by
  have support : ∀ i, used v i → used u i :=
    fun i read z => read (((le i 1).2 (by rw [z]; decide)).trans z)
  refine ⟨source.fr.use id (fun _ => support),source.perm,?_,source.env.within le,
    source.fit.within source.last le,source.back⟩
  intro i l before after eq paid
  have active : used v i := eq ▸ used.left (v := after) paid
  have one := (source.last i l u zero (plusZero u).symm (support i active)).1
  exact lastOfOnce (((le i 1).2 (by rw [one]; decide)).trans one) before after eq paid

theorem Input.substitute {ps h m a f out} {F : Uses → Uses}
    (T : Yuta.Admission.Table D) (q : Issued D S t) (bounds : Bounds D S F)
    (steps : Star (S.at_ t) out)
    (source : Input D S P (F q.cost.den) g ps h m a f ρ live) :
    Yuta.Typing.Types D.sig S.ctx out q.ty ∧
    ∃ bill, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) S.ctx out bill ∧
      Within bill (F q.cost.den) ∧ Yuta.Typing.Budget (Yuta.Typing.frame D.sig S.ctx) bill ∧
      Input D S P bill g ps h m a f ρ live := by
  obtain ⟨typed,bill,sp,le,cap⟩ := IssuedMemory.substituted T q bounds steps
  exact ⟨typed,bill,sp,le,cap,source.within le⟩

#print axioms Input.substitute

end

open Yuta.Admission (Ren subject)
theorem subject_rename (r : Ren) (t : Expr) :
    subject (Yuta.Metatheory.run r.sub t) = (subject t).map r.to := by
  cases t
  case' app f _ => cases f
  case' split x _ _ => cases x
  case' elim _ _ _ _ x => cases x
  all_goals simp only [Yuta.Metatheory.runVar,Yuta.Metatheory.runGlobal,Yuta.Metatheory.runUniv,Yuta.Metatheory.runPi,Yuta.Metatheory.runLam,
    Yuta.Metatheory.runApp,Yuta.Metatheory.runPack,Yuta.Metatheory.runSplit,Yuta.Metatheory.runFam,Yuta.Metatheory.runIntro,Yuta.Metatheory.runElim,Yuta.Metatheory.runSigma,
    Ren.sub,subject] <;> rfl

end AutoRegion.Joint.DirectHeap
