import ViaReturn
import ResultComposition

/-! One result support in the existing pre-erasure walk. Build with the
reference dependencies of ViaReturn and ResultComposition. No change to
the kernel. A direct variable reuses the generated fragment's use row;
all other rules carry one support in (result :: inputs), including the
original freshness guarantee at slot zero. No query mode or second mask.
The option distinguishes rules at generation time, never heap cells. -/
namespace DirectResult
open UK2 UK3 Yuta.Memory OneContext Param
open ReadSub (Mask both)
open BindingFlow (underResult Returned)

abbrev Out (T : Type) := T × Option Mask
variable {T : Type}
def full (use : T → Mask) (x : Out T) : Mask :=
  match x.2 with
  | none => use x.1
  | some m => ReadSub.bind m 1
def fields (x : Out T) : Mask :=
  match x.2 with
  | none => ReadSub.zero
  | some m => ReadSub.bind m 1
def fresh (x : Out T) : Bool :=
  match x.2 with
  | none => false
  | some m => m 0

-- The existing generators choose modes and rename variables before
-- composing these operations. No source/erasure walk is added.
def rules (A : Fused.Algebra) (use : A.Term → Mask) (armsUse : A.Arms → Mask) :
    Fused.Algebra where
  Term := Out A.Term
  Result := Out A.Term
  Args := A.Args × Mask
  Arms := A.Arms
  var i := (A.var i,none)
  imm := (A.imm,some ReadSub.zero)
  fn k b src x :=
    let p := A.fn k b src x.1
    (p,some (underResult true (use p)))
  pair b c xs := (A.pair b c xs.1,some (underResult true xs.2))
  node k i ms xs := (A.node k i ms xs.1,some (underResult true xs.2))
  call f xs := (A.call f.1 xs.1,some (underResult false (both (fields f) xs.2)))
  split b c x t := (A.split b c x.1 t.1,
    some (underResult (fresh t) (both (fields x) (ReadSub.bind (full use t) 2))))
  dispatch k x bs := (A.dispatch k x.1 bs,some (underResult false (both (fields x) (armsUse bs))))
  nil := (A.nil,ReadSub.zero)
  cons x xs := (A.cons x.1 xs.1,both (full use x) xs.2)
  empty := A.empty
  branch ms bits x bs := A.branch ms bits x.1 bs
  finish := id

abbrev machine := rules Fused.Algebra.machine Frag.uses
  (fun bs i => bs.any fun m => m.method.uses i)
abbrev target := Fused.runtime machine
abbrev Source := Fused.Code machine
def compile (d : Surface.Kernel) (x a : Expr) :=
  Fused.compileFor machine d x a

-- A proof-only view of the previous representation.
noncomputable def view (use : T → Mask) (x : Out T) : Returned T :=
  ⟨x.1,fun b => underResult (fresh x) (if b then full use x else fields x)⟩

variable (A : Fused.Algebra) (use : A.Term → Mask) (armsUse : A.Arms → Mask)

private theorem ext {x y : Returned T} (s : x.schedule = y.schedule)
    (e : ∀ b i, x.support b i = y.support b i) : x = y := by
  have f := funext fun b => funext (e b)
  cases x; cases y; cases s; cases f; rfl

theorem simulation (varUse : ∀ j i, use (A.var j) i = (i == j)) (z : Tree) :
    (BindingFlow.returning A use armsUse).eval z =
      view use ((rules A use armsUse).eval z) := by
  induction z using Tree.rec
    (motive_2 := fun xs => (BindingFlow.returning A use armsUse).args xs =
      (rules A use armsUse).args xs)
    (motive_3 := fun bs => (BindingFlow.returning A use armsUse).arms bs =
      (rules A use armsUse).arms bs) <;> intros
  all_goals simp only [Fused.Algebra.eval,Fused.Algebra.args,Fused.Algebra.arms, *]
  all_goals try rfl

  all_goals refine ext rfl ?_; intro b i; cases b <;> cases i <;> try rfl
  exact (varUse _ _).symm

theorem machine_eq (z : Tree) :
    BindingFlow.binding.eval z = view Frag.uses (machine.eval z) :=
  simulation _ _ _ (fun _ _ => rfl) z

-- The same proof for ownership instructions. This preserves the entire
-- plan, not just its serial projection, for every chosen release action.
abbrev owned (a : PaidCode.After) := rules (LocalRelease.emit a)
  (fun p => p.body.uses) (fun bs i => bs.any fun m => m.body.uses i)

theorem owned_eq (a : PaidCode.After) (z : Tree) :
    (BindingFlow.returning (LocalRelease.emit a)
      (fun p => p.body.uses) (fun bs i => bs.any fun m => m.body.uses i)).eval z =
    view (fun p : LocalRelease.Issued.Plan => p.body.uses) ((owned a).eval z) :=
  simulation _ _ _ (fun _ _ => rfl) z

-- The tree is quantified only in propositions.
def Exact (x : Out Frag) (z : Tree) (u : Uses) : Prop :=
  x.1 = z.lower ∧
  full Frag.uses x = (ReadSub.need z).ask true ∧
  fields x = (ReadSub.need z).ask false ∧
  fresh x = BindingFlow.birth.eval z ∧
  UseSplit.Part u (full Frag.uses x) ∧ UseSplit.Part u (fields x)

theorem ofPaid {d g t z u} (p : Yuta.Memory.Paid d g t z u) :
    Exact (machine.eval z) z u := by
  have h := BindingFlow.result z
  rw [machine_eq] at h
  have f : full Frag.uses (machine.eval z) = (ReadSub.need z).ask true :=
    congrFun h.2.1 true
  have i : fields (machine.eval z) = (ReadSub.need z).ask false :=
    congrFun h.2.1 false
  exact ⟨h.1,f,i,h.2.2,f.symm ▸ UseSplit.fromPaid p true,i.symm ▸ UseSplit.fromPaid p false⟩

theorem atSource {s g t z u} (c : Source s g t)
    (p : Yuta.Memory.Paid (flat s) g t z u) : Exact (c.gen id) z u := by
  rw [← c.atId p.tree]
  exact ofPaid p

-- Share the visit. The sparse cost belongs to the unexpanded source;
-- u belongs to its placed term. They need not be equal.
variable {D : Fams} {S : Scope} {t : Expr}
theorem useProjection (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings Source D.sig S) (live : Bool) :
    ((ViaReturn.result v target env).use live).run.map Prod.fst = (v.good.use live).run :=
  ViaReturn.projection ..

theorem atUse (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings Source D.sig S) (live : Bool) {cost code}
    (hit : ((ViaReturn.result v target env).use live).run = some (cost,code)) :
    Admit D S live t cost.den ∧
    ∀ {ρ g z u}, Maps D.sig (Fused.sub ρ) S.ctx g →
      Yuta.Memory.Paid (flat D.sig) g (UK3.run (Fused.sub ρ) (S.at_ t)) z u →
      Exact ((code ()).gen ρ) z u := by
  refine ⟨(((ViaReturn.result v target env).use live).iff_run _).mp (by rw [hit]; rfl),?_⟩
  intro ρ g z u m p
  rw [← (code ()).correct m p.tree]
  exact ofPaid p

theorem compiled {d : Surface.Kernel} {x a o} (hit : compile d x a = some o) :
    d.accepts x a = true ∧
    ∃ u z, Spends (flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Yuta.Memory.Paid (flat d.fams.sig) [] (Generate.Entry d x) z u ∧
      Exact o.payload z u := by
  obtain ⟨w,ok,c⟩ := Fused.certifiedFor (alg := machine) hit
  obtain ⟨u,z,sp,p,e⟩ := c.paid w
  refine ⟨ok,u,z,sp,p,?_⟩
  rw [← e]
  exact ofPaid p

-- Exactly the outer variable rule of the placed source, even for open
-- terms. A global may be replaced by a variable by the time we get here.
def variableHead : Expr → Bool
  | .var _ => true
  | _ => false

theorem direct_iff {s g t z u} (c : Source s g t)
    (p : Yuta.Memory.Paid (flat s) g t z u) :
    (c.gen id).2.isNone = variableHead t := by
  rw [← c.atId p.tree]
  cases p.tree <;> rfl

-- The equality can also be stated entirely with the pre-erasure head.
theorem head_rule {s g t z u} (c : Source s g t)
    (p : Yuta.Memory.Paid (flat s) g t z u) :
    fields (c.gen id) =
      if variableHead t then ReadSub.zero else full Frag.uses (c.gen id) := by
  rw [← direct_iff c p]
  unfold fields full
  cases (c.gen id).2 <;> rfl

-- At a visit boundary Good.out already tells us which observation to use.
-- This projection needs neither a tree nor the option tag after full is taken.
def fromHead (e : Expr) (r : Mask) := if variableHead e then ReadSub.zero else r

theorem goodHead (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings Source D.sig S) (live : Bool) {cost code}
    (hit : ((ViaReturn.result v target env).use live).run = some (cost,code))
    {z u} (p : Yuta.Memory.Paid (flat D.sig) S.ctx (S.at_ t) z u) :
    let r := full Frag.uses ((code ()).gen id)
    (v.good.use live).run = some cost ∧
    r = (ReadSub.need z).ask true ∧
    fromHead v.good.out r = (ReadSub.need z).ask false ∧
    UseSplit.Part u r ∧ UseSplit.Part u (fromHead v.good.out r) := by
  have bill := useProjection v env live
  rw [hit] at bill
  obtain ⟨_,f,i,_,a,b⟩ := atSource (code ()) p
  dsimp only [fromHead]
  rw [v.good.eq,← head_rule (code ()) p]
  exact ⟨bill.symm,f,i,a,b⟩

open LocalRelease.Issued (drive) in
theorem order (a : PaidCode.After) {s g t z u} (c : Fused.Code (owned a) s g t)
    (_p : Yuta.Memory.Paid (flat s) g t z u) (depth : Nat)
    {len : Fin ((c.gen id).1.lanes depth).length → Nat}
    {l r : List (Weave.Event len)} (left : Weave.Linear l) (right : Weave.Linear r) :
    drive ((c.gen id).1.lanes depth).get (l.map Sigma.fst) =
    drive ((c.gen id).1.lanes depth).get (r.map Sigma.fst) :=
  UnifiedRelease.order (view (fun p : LocalRelease.Issued.Plan => p.body.uses)
    (c.gen id)) depth left right

-- Checking the raw syntax would misclassify the identity redex.
theorem identity_head (k : YutaUsage.Calls) (b : YutaUsage.Grant) (a x : Expr) :
    S.at_ (.app (.lam k b a (.var 0)) x) = S.at_ x := by
  rw [atRedex]
  unfold Scope.at_ Scope.put
  rw [place]
  rfl

#print axioms simulation
#print axioms atUse
#print axioms compiled
#print axioms head_rule
#print axioms goodHead
#print axioms order
#print axioms identity_head
end DirectResult
