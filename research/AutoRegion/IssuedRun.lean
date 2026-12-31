import ClosureResult

/-! Specialize the checked conclusion directly to a closure. The source
witness lives in Prop. Only type, sparse bill and entry function remain. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Admission Surface.Machine Native.Closure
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
    ∃ ready : Worker.Ready (.term ps f h),
    let r := executeIn ps f h ready
    ∃ peak, (Worker.direct ps f h ready).val = (r.1,peak) ∧
      r.2 = peak.shrink (max h.size (limit r.1)) ∧
      Logical.At r.2 v r.1 ∧ ClosedHeap r.2 ∧ Accounted h peak r.2 ∧
      ∀ {i : Nat} {b}, h[i]? = some b → r.2[i]? = some b := by
  obtain ⟨ptr,peak,done,grow,rep⟩ := Logical.realizes env gen ran
  have ready : Worker.Ready (.term ps f h) := ⟨n,(ptr,peak),done⟩
  refine ⟨ready,?_⟩
  have eq := Except.ok.inj (((Worker.direct ps f h ready).property
    n ⟨_,done⟩).symm.trans done)
  dsimp only [executeIn]
  rw [eq]
  exact ⟨peak,rfl,rfl,grow.finish base rep⟩

theorem live (ok : Yuta.Typing.Ready D.sig) (p : Runnable D t) :
    Worker.Ready (.term [] p.val.emit #[]) := by
  obtain ⟨v,_,n,ran⟩ := Logical.runs ok p.val (generates p)
  exact (physicalIn (h := #[]) .nil (by intro i b e; simp at e)
    (Logical.gen (generates p)) (ran n (Nat.le_refl _))).choose

def execute (ok : Yuta.Typing.Ready D.sig) (p : Runnable D t) : Result :=
  executeIn [] p.val.emit #[] (live ok p)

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
    execute ok (prepare q) = Closure.execute ok q :=
  by
    simp only [execute,executeIn,Array.size_empty,Nat.zero_max]
    rfl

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
  have hit : old 3 (.term g f h) = .ok (some h.size,h.push (.pair true true y x)) := by
    unfold f
    rw [generatesSwap (q.output.generated live (z := .closure) ops) on l r]
    simp only [old,body,layer,ops,Fn.apply,Eval.split,Eval.binary,term,Driver.term,readCell,Driver.readCell,
      saveCell,Driver.saveCell,Driver.foldPlan,slot,cell,Option.getD,Driver.Plan.seq,bind,pure,StateT.bind,StateT.pure,Except.bind]
    rfl
  have live' : Worker.Ready (.term g f h) := ⟨3,_,hit⟩
  exact ⟨live',Except.ok.inj (((Worker.direct g f h live').property 3 ⟨_,hit⟩).symm.trans hit)⟩

def check (d : Surface.Kernel) (t : Expr) : E (Runnable d.fams t) :=
  CheckedEmission.checkWith d.log.tabled.table.2.ready t prepare

theorem check_eq (d : Surface.Kernel) (t : Expr) :
    check d t = (Depth.check d t).map prepare :=
  CheckedEmission.checkWith_eq _ _ _

def checkRun (d : Surface.Kernel) (t : Expr) : E Result :=
  (check d t).map (execute d.log.tabled.table.2.ready)

theorem same (d : Surface.Kernel) (t : Expr) :
    checkRun d t = Closure.checkRun d t := by
  unfold checkRun Closure.checkRun
  rw [check_eq,Closure.check_eq]
  cases Depth.check d t <;> rfl

/-- Switch the entire recursive interpretation, including under binders.
The certified closure and its existing safety theorem remain usable. -/
theorem sameInterpreter (d : Surface.Kernel) (t : Expr)
    (i : DerivationFold.Certified d.log.tabled.table.2.ready
      (DerivationFold.CPS d.fams) (DerivationFold.answers d.fams)) :
    (CheckedEmission.issueWith i t prepare).map (execute d.log.tabled.table.2.ready) =
      Closure.checkRun d t := by
  simp only [← same, checkRun, check_eq, CheckedEmission.issue_eq, Depth.check]

#print axioms sameInterpreter
#print axioms same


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

section Examples
private def bit := Expr.fam "B" []
private def one := Expr.intro "B" 1 []
private def many := YutaUsage.Mode.pass .reuse

private def trial (t : Expr) : Option Result := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let r ← (check d (d.entry t)).toOption
  return execute d.log.tabled.table.2.ready r

#guard (trial (.var 0)).isNone
#guard (trial (.lam .once lin bit one)).isNone
#guard match trial (.lam .once lin bit (.var 0)) with
  | some (some 0,#[.fn [] f]) => match f.apply [some 7] with
    | .ret (some 7) => true
    | _ => false
  | _ => false
#guard match trial (.app (.app (.lam .once many bit (.lam .many many bit (.var 1))) one)
    (.intro "B" 0 [])) with
  | some (some p,h) => match h[p]? with
    | some (.node _ 1 []) => true
    | _ => false
  | _ => false
end Examples
end AutoRegion.Joint.Closure.IssuedRun
