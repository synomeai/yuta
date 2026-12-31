import ReleaseMinimum
import JointInitial
import research.DerivationMinimum

/-! One issued call, including its actual loader mask and physical result.
The order on masks is inclusion of demanded positions, ignoring trailing
false bits. It says nothing about the number of allocated cells. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open Yuta.Minimality (Least holdsRight rights supports)
variable {D : Fams} {S : Scope} {t : Expr} {kernel : Surface.Kernel}

def selected (mask : List Bool) (i : Nat) := mask.getD i false = true

/-- Allow the competitor any derivation of the same written expression.
Extra positions are allowed. This does not authorize executing extra loads. -/
def coversUse (D : Fams) (S : Scope) (t : Expr) (mask : List Bool) :=
  ∃ u, Admit D S true t u ∧ ∀ i, used u i → selected mask i

theorem leastRoots (w : Walk D S t) (q : Issued D S t) {roots : List Bool}
    (paid : roots = Direct.demand q.cost) :
    Least (coversUse D S t) selected roots := by
  subst roots
  refine (Yuta.Minimality.realize _ _ (used q.cost.den) _ ?_ (Direct.demand_iff _)).1
  intro mask
  constructor
  · rintro ⟨v,h,keep⟩
    obtain rfl := w.usage_unique ⟨_,q.typed⟩ q.admit h
    exact keep
  · exact fun h => ⟨_,q.admit,h⟩

/-- Bind the observation, ownership transition and residual layout to the
very pair returned by runClosed. No second execution is used as a witness. -/
def Correct (c : kernel.Call t) (whole : Whole kernel.module.items) : Prop :=
  let x := kernel.module.scope.at_ (kernel.entry t)
  ∃ v w z out m a f,
    runClosed c whole = (z,out.map pack) ∧ Rep out v z ∧
    Star x w ∧ Compute.settled w = true ∧
    Yuta.Typing.Types kernel.fams.sig kernel.module.scope.ctx w c.issued.ty ∧
    (∀ l b, viewAt (families kernel.fams.sig) l v = .ok b ↔
      Yuta.Observation.payload (families kernel.fams.sig) l w = .ok b) ∧
    Reached out m a f ∧ ∃ P ps s before localPart frame total,
      Resumes (assemble c).1 P ps (s.map pack) ∧ Reached s before localPart frame ∧
      Gives (((assemble c).2 P).runAt ps (s.map pack)) (z,out.map pack) ∧
      Transition s before localPart out m total ∧
      Least (Release.safe s before out m) Release.owns (Release.minimum before m) ∧
      (∀ p g, Yuta.Minimality.required (Release.safe s before out m) Release.owns (p,g) ↔
        (∃ i, kernel.module.scope.names[i]? = some (.pass .linear) ∧
          P.names[i]? = some (.pass .linear) ∧ used c.issued.cost.den i ∧ ps[i]?.getD none = some p) ∧
        (before p).gen = g ∧ Research.Ownership.active m p ≠ some g) ∧
      Layout (((assemble c).2 P).bind P ⟨.pass .linear,c.issued.ty⟩)
        (z::ps) (Yuta.Metatheory.push 1 Yuta.Metatheory.zero) out m a f

private theorem normalType (T : Yuta.Admission.Table D) (mod : Yuta.Admission.Module D)
    (q : Issued D mod.scope t) {w} (path : Star (mod.scope.at_ t) w) :
    Yuta.Typing.Types D.sig mod.scope.ctx w q.ty := by
  obtain ⟨is,_,rfl,built,_⟩ := mod
  exact (built.safeAt T q.typed q.admit q.budget path).1

def Certified (c : kernel.Call t) (whole : Whole kernel.module.items) : Prop :=
    Correct c whole ∧
    Least (coversUse kernel.fams kernel.module.scope (kernel.entry t)) selected c.roots ∧
    Least (supports kernel.fams kernel.module.scope true (kernel.entry t))
      (holdsRight (S := kernel.module.scope)) (rights kernel.module.scope c.issued.cost.den)

/-- The module supplies all declarations. SafeRun constructs the physical
environment from the empty heap, so callers supply no heap invariant. -/
theorem certifiedMinimum (c : kernel.Call t) (whole : Whole kernel.module.items) :
    Certified c whole := by
  unfold Certified
  have T := kernel.log.tabled.table.2
  have ctx := kernel.module.known
  refine ⟨?_,?_⟩
  · obtain ⟨v,z,out,m,a,f,holds,⟨_,eq⟩,rep,reached,
      P,ps,s,before,localPart,frame,total,resume,init,perm,fit,hit,step,layout⟩ := closed c whole
    have back := init.choose_spec.choose_spec.1.backed
    have sn := Yuta.Typing.rawSN T.ready ctx.formed c.issued.typed
    rw [c.eq] at sn
    obtain ⟨w,path,normal,view,_⟩ := holds.normal sn
    have path' := path
    rw [← c.eq] at path'
    exact ⟨v,w,z,out,m,a,f,eq,rep,path,normal,normalType T kernel.module c.issued path',
      view,reached,P,ps,s,before,localPart,frame,total,resume,init,hit,step,
      Release.safeLeast back fit.valid step,
      fun p g => (Release.safe_iff back fit.valid step (p,g)).trans
        (Release.issued c.issued perm fit back step p g),layout⟩
  · rw [← c.eq]
    exact ⟨leastRoots (walk T.ready ctx _) c.issued c.paid,
      Yuta.Minimality.issued T.ready ctx c.issued⟩

/-- No precompiled call, generation proof, logical evaluation or input
heap is assumed. The converse recovers the exact original judgment. -/
theorem fromTerm (d : Surface.Kernel) (whole : Whole d.module.items)
    (t a : Expr) (u : Uses) :
    TermOK d.fams d.module.scope (d.entry t) a u ↔
    ∃ c : d.Call t,
      Direct.issue d.log.tabled.table.2.ready d.module.known c.body = .ok c.issued ∧
      Join c.issued.ty (d.module.scope.at_ a) ∧ c.issued.cost.den = u ∧
      Certified c whole := by
  constructor
  · intro j
    obtain ⟨q,hit,ty,cost,_⟩ :=
      (Direct.issue_iff_term d.log.tabled.table.2.ready d.module.known).mpr j
    let c : d.Call t := ⟨d.entry t,rfl,q,Direct.demand q.cost,rfl⟩
    exact ⟨c,hit,ty,cost,certifiedMinimum c whole⟩
  · rintro ⟨⟨body,rfl,q,_,_⟩,_,ty,rfl,_⟩
    exact ⟨q.typed.conv ty,q.admit,q.budget⟩

#print axioms fromTerm
#print axioms leastRoots
#print axioms certifiedMinimum
end AutoRegion.Joint.Closure.IssuedRun
