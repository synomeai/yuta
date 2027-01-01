import Yuta.Ownership_ClosureResult

/-! Specialize the checked conclusion directly to a closure. The source
witness lives in Prop. Only type, sparse bill and entry function remain. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Admission Surface.Machine Emission.Closure
variable {D : Fams} {t : Expr}

abbrev Runnable (D : Fams) (t : Expr) :=
  Issued.Projected (fun q : Issued D {} t => emit q)

@[inline] def prepare (q : Issued D {} t) : Runnable D t := q.project emit

/-- The erased source witness need not be reconstructed to specify the
entry. The very same typing and usage premises determine the callable. -/
theorem generates (p : Runnable D t) :
    Generates ops D.sig ({} : Scope) [] t p.val.emit := by
  obtain ⟨_,q,rfl⟩ := p
  exact generated q

theorem uniqueEntry (p r : Runnable D t) : p.val.emit = r.val.emit :=
  (generates p).unique (generates r)

/-- An open call preserves the caller's cells and rights, even if the
result aliases a capture. No uniqueness condition on the pointers. -/
theorem physicalIn {h : Heap} {g ps f n v} (env : Logical.Env h g ps)
    (base : ClosedHeap h) (gen : Logical.Generated f)
    (ran : Logical.eval n g f = .ok v) :
    ∃ ready : Driver.Ready (Driver.bounded layer) (.term ps f h),
    let r := executeIn ps f h ready
    ∃ peak, (Worker.direct ps f h ready).val = (r.1,peak) ∧
      r.2 = peak.shrink (max h.size (limit r.1)) ∧
      Logical.At r.2 v r.1 ∧ ClosedHeap r.2 ∧ Accounted h peak r.2 ∧
      ∀ {i : Nat} {b}, h[i]? = some b → r.2[i]? = some b := by
  obtain ⟨ptr,peak,done,grow,rep⟩ := Logical.realizes env gen ran
  have ready : Driver.Ready (Driver.bounded layer) (.term ps f h) := ⟨n,(ptr,peak),done⟩
  refine ⟨ready,?_⟩
  have eq := (Worker.direct ps f h ready).agrees n done
  dsimp only [executeIn,keep]
  rw [eq]
  exact ⟨peak,rfl,rfl,grow.finish base rep⟩

theorem live (ok : Yuta.Typing.Ready D.sig) (p : Runnable D t) :
    Driver.Ready (Driver.bounded layer) (.term [] p.val.emit #[]) := by
  obtain ⟨v,_,n,ran⟩ := Logical.runs ok p.val (generates p)
  exact (physicalIn (h := #[]) .nil (by intro i b e; simp at e)
    (Logical.gen (generates p)) (ran n (Nat.le_refl _))).choose

def execute (ok : Yuta.Typing.Ready D.sig) (p : Runnable D t) : Result :=
  Closure.run p.val.emit (live ok p)

/-- Termination and observations of the projected callable. This
calculation uses abstract slots. There is no table of method bodies. -/
theorem result (T : Yuta.Admission.Table D) (p : Runnable D t) :
    let x := ({} : Scope).at_ t
    ∃ v w, HoldsFor Logical.semantics D true v x ∧ Yuta.Metatheory.Star x w ∧
      Yuta.Metatheory.Compute.settled w = true ∧
      (∀ l b, viewAt (families D.sig) l v = .ok b ↔ Yuta.Observation.payload (families D.sig) l w = .ok b) ∧
      Yuta.Typing.Types D.sig [] w p.val.ty ∧ Shown D [] w ∧
      (∃ u, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] w u ∧ Yuta.Typing.Budget (Yuta.Typing.frame D.sig []) u) ∧
      ∃ n, ∀ k ≥ n, Logical.eval k [] p.val.emit = .ok v ∧ computeAt k x = .ok w := by
  exact Direct.preservation (R := Logical.semantics) T .nil p.val
    (Logical.runs T.ready p.val (generates p))

/-- The worker uses precisely the callable whose observations and
source budget were proved above. The raw and returned heaps account for
each allocation and each disposal, including unobservable temporary cells. -/
theorem physical (T : Yuta.Admission.Table D) (p : Runnable D t) :
    let x := ({} : Scope).at_ t
    let r := execute T.ready p
    ∃ v w peak, HoldsFor Logical.semantics D true v x ∧ Yuta.Metatheory.Star x w ∧
      Yuta.Metatheory.Compute.settled w = true ∧
      (∀ l b, viewAt (families D.sig) l v = .ok b ↔ Yuta.Observation.payload (families D.sig) l w = .ok b) ∧
      Yuta.Typing.Types D.sig [] w p.val.ty ∧ Shown D [] w ∧
      (∃ u, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] w u ∧ Yuta.Typing.Budget (Yuta.Typing.frame D.sig []) u) ∧
      (Worker.direct [] p.val.emit #[] (live T.ready p)).val = (r.1,peak) ∧
      r.2 = peak.shrink (limit r.1) ∧ Logical.At r.2 v r.1 ∧ ClosedHeap r.2 ∧
      Accounted #[] peak r.2 := by
  obtain ⟨v,w,hv,path,normal,view,typed,shown,budget,n,ran⟩ := result T p
  obtain ⟨_,peak,eq,trim,rep,closed,ownership,_⟩ := physicalIn (h := #[]) .nil
    (by intro i b e; simp at e) (Logical.gen (generates p))
    (ran n (Nat.le_refl _)).1
  simp only [Array.size_empty,Nat.zero_max] at trim
  exact ⟨v,w,peak,hv,path,normal,view,typed,shown,budget,eq,trim,rep,closed,ownership⟩

#print axioms physical

theorem run_prepare (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    execute ok (prepare q) = Closure.execute ok q := rfl

/-- The actual worker exchanges the two fields for every input environment
and heap, including aliases. This backend appends a pair. -/
theorem swap {S : Scope} {i motive b c A B} {live : List Bool}
    (q : Issued D S (swapTerm i motive b c A B))
    (on : live[i]? = some true) (l : b.live = true) (r : c.live = true)
    {g : List Ptr} {h : Heap} {z : Nat} {x y : Ptr} {u v : Bool}
    (slot : g[i]? = some (some z)) (cell : h[z]? = some (.pair u v x y)) :
    let f := q.output.build live .same (k := .closure) ops
    ∃ ready, (Worker.direct g f h ready).val =
      (some h.size,h.push (.pair true true y x)) := by
  let f := q.output.build live .same (k := .closure) ops
  have hit : Driver.bounded layer 3 (.term g f h) = .ok (some h.size,h.push (.pair true true y x)) := by
    unfold f
    rw [generatesSwap (q.output.generated live (z := .closure) ops) on l r]
    simp only [Driver.bounded,layer,rule,ops,Fn.apply,Driver.term,Driver.readCell,
      Driver.saveCell,Driver.foldPlan,slot,cell,Option.getD,Driver.Plan.seq,bind,pure,StateT.bind,StateT.pure,Except.bind]
    rfl
  have live' : Driver.Ready (Driver.bounded layer) (.term g f h) := ⟨3,_,hit⟩
  exact ⟨live',(Worker.direct g f h live').agrees 3 hit⟩

def check (d : Surface.Kernel) (t : Expr) : E (Runnable d.fams t) :=
  CheckedEmission.checkWith d.log.tabled.table.2.ready t prepare

theorem check_eq (d : Surface.Kernel) (t : Expr) :
    check d t = (Depth.check d t).map prepare :=
  CheckedEmission.checkWith_eq _ _ _

def checkRun (d : Surface.Kernel) (t : Expr) : E Result :=
  (check d t).map (execute d.log.tabled.table.2.ready)

/-- Switch the entire recursive interpretation, including under binders.
The certified closure and its existing safety theorem remain usable. -/
theorem sameInterpreter (d : Surface.Kernel) (t : Expr)
    (i : DerivationFold.Certified d.log.tabled.table.2.ready
      (DerivationFold.CPS d.fams) (DerivationFold.answers d.fams)) :
    (CheckedEmission.issueWith i t prepare).map (execute d.log.tabled.table.2.ready) =
      checkRun d t := by
  simp only [checkRun, check_eq, CheckedEmission.issue_eq, Depth.check]

#print axioms sameInterpreter

/-- The target cannot affect acceptance, the inferred type or the bill. -/
theorem sameCheck {α β : Type} (ok : Yuta.Typing.Ready D.sig)
    (f : Issued D {} t → α) (g : Issued D {} t → β) :
    (CheckedEmission.checkWith ok t (fun q => q.project f)).map
        (fun r => (r.val.ty,r.val.cost)) =
    (CheckedEmission.checkWith ok t (fun q => q.project g)).map
        (fun r => (r.val.ty,r.val.cost)) := by
  rw [CheckedEmission.checkWith_eq,CheckedEmission.checkWith_eq]
  cases Direct.issue ok .empty t <;> rfl

theorem resource_preserved {S : Scope} {α β : Type} (q : Issued D S t α)
    (f : Issued D S t α → β) :
    (q.project f).val.consume = q.consume ∧
    (q.project f).val.remaining = q.remaining ∧
    (q.project f).val.cost = q.cost := ⟨rfl,rfl,rfl⟩

#print axioms sameCheck
#print axioms resource_preserved

end AutoRegion.Joint.Closure.IssuedRun

namespace AutoRegion.Joint.Closure
open Yuta.Term Surface.Machine Yuta.Admission
open IssuedRun (Runnable prepare checkRun)
variable {t : Expr}

/-- The runnable retains the inferred type, bill and actual callable.
Both the logical and physical certificates refer to that one projection. -/
theorem success (d : Surface.Kernel) (p : Runnable d.fams t) :
    let ok := d.log.tabled.table.2.ready
    IssuedRun.check d t = .ok p ↔ ∃ q : Issued d.fams {} t, Depth.check d t = .ok q ∧
      p = prepare q ∧ IssuedRun.execute ok p = execute ok q ∧ Safe q (IssuedRun.execute ok p) := by
  dsimp only
  rw [IssuedRun.check_eq]
  constructor
  · intro hit
    cases eq : Depth.check d t with
    | error => rw [eq] at hit; contradiction
    | ok q =>
      rw [eq] at hit
      cases hit
      exact ⟨q,rfl,rfl,rfl,preservation d.log.tabled.table.2.ready q⟩
  · rintro ⟨q,eq,rfl,_⟩
    rw [eq]; rfl

theorem checkRun_ok (d : Surface.Kernel) (q : Issued d.fams {} t)
    (hit : Depth.check d t = .ok q) :
    checkRun d t = .ok (execute d.log.tabled.table.2.ready q) ∧
    Safe q (execute d.log.tabled.table.2.ready q) := by
  have safe := preservation d.log.tabled.table.2.ready q
  have eq := (success d (prepare q)).mpr ⟨q,hit,rfl,rfl,safe⟩
  exact ⟨by unfold checkRun; rw [eq]; rfl,safe⟩

/-- The live bill characterizes the exact result of physical execution. -/
theorem certifiedRun (d : Surface.Kernel) (w : Walk d.fams {} t) {u} :
    w.bill true = some u ↔ ∃ q : Issued d.fams {} t,
      Depth.check d t = .ok q ∧ q.cost.den = u ∧
      checkRun d t = .ok (execute d.log.tabled.table.2.ready q) ∧
      Safe q (execute d.log.tabled.table.2.ready q) := by
  constructor
  · intro bill
    have ok := d.log.tabled.table.2.ready
    obtain ⟨q,hit,cost⟩ := (CheckedEmission.issueBill ok w).mp bill
    exact ⟨q,hit,cost,checkRun_ok d q hit⟩
  · rintro ⟨q,_,rfl,_⟩
    exact w.bill_iff.mpr ⟨⟨_,q.typed⟩,q.admit⟩

#print axioms checkRun_ok
#print axioms certifiedRun

/-- A single closed derivation, observed through the normalizer, the
slot machine and its physical realization. No equality of function values
or assumption about an input heap is needed. -/
theorem projections (d : Surface.Kernel) (q : Issued d.fams {} t)
    (hit : Depth.check d t = .ok q) :
    let tab := d.log.tabled.table.2
    let x := ({} : Scope).at_ t
    ∃ r, ∃ s : Store, ∃ y v w, checkRun d t = .ok r ∧ Safe q r ∧
      r.2 = s.map pack ∧ Rep s y r.1 ∧
      Yuta.Typing.Types d.fams.sig [] w q.ty ∧
      (∃ u, Yuta.Typing.Spends (Yuta.Typing.flat d.fams.sig) [] w u ∧
        Yuta.Typing.Budget (Yuta.Typing.frame d.fams.sig []) u) ∧
      (∀ l b, viewAt (families d.fams.sig) l y = .ok b ↔
        viewAt (families d.fams.sig) l v = .ok b) ∧
      (∀ l b, viewAt (families d.fams.sig) l v = .ok b ↔
        Yuta.Observation.payload (families d.fams.sig) l w = .ok b) ∧
      ∃ n, ∀ k ≥ n, Direct.run tab.ready .empty (by simp [Whole,Yuta.Admission.Module.empty]) k q = .ok v ∧
        computeAt k x = .ok w := by
  obtain ⟨runOk,safe⟩ := checkRun_ok d q hit
  obtain ⟨s,y,heap,holds,_,⟨rep,_⟩,_⟩ := safe.memory
  obtain ⟨v,w,_,p,settled,view,ty,_,budget,both⟩ :=
    Direct.projections d.log.tabled.table.2 .empty (by simp [Whole,Yuta.Admission.Module.empty]) q
  exact ⟨_,s,y,v,w,runOk,safe,heap,rep,ty,budget,
    fun l b => (shows l holds p settled).trans (view l b).symm,view,both⟩

#print axioms projections

end AutoRegion.Joint.Closure
