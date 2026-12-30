import StockRoute

namespace BindingFlow
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open ReadSub StockRoute

-- A compile-time guarantee. No flag is added to a slot or object.
noncomputable def birth : Fused.Algebra where
  Term := Bool
  Args := Unit
  Arms := Unit
  Result := Bool
  var _ := false
  imm := false
  fn _ _ _ _ := true
  pair _ _ _ := true
  node _ _ _ _ := true
  call _ _ := false
  split _ _ _ body := body
  dispatch _ _ _ := false
  nil := ()
  cons _ _ := ()
  empty := ()
  branch _ _ _ _ := ()
  finish := id

-- Support in the extended context (result :: inputs). The bound position
-- names a newly constructed shell. The tail refers to the original inputs.
def underResult (b : Bool) (m : Mask) : Mask := fun i => Nat.casesOn i b m

-- Close over the head and the tail once, including for nested splits.
@[noinline] private def fixedResult (b : Bool) (m : Mask) : Bool → Mask :=
  fun _ => underResult b m

structure Returned (T : Type) where
  schedule : T
  support : Bool → Mask

abbrev Returned.ask {T} (x : Returned T) := fun full i => x.support full (i+1)
abbrev Returned.fresh {T} (x : Returned T) := x.support true 0

-- Ordinary and annotated instructions use the same typed rules.
@[inline] def returning (A : Fused.Algebra) (use : A.Term → Mask)
    (armsUse : A.Arms → Mask) : Fused.Algebra where
  Term := Returned A.Term
  Args := A.Args × Mask
  Arms := A.Arms
  Result := Returned A.Term
  var i := ⟨A.var i,fun full => underResult false (fun j => full && j == i)⟩
  imm := ⟨A.imm,fun _ => zero⟩
  fn k b src x :=
    let p := A.fn k b src x.schedule
    ⟨p,fixedResult true (use p)⟩
  call f xs := ⟨A.call f.schedule xs.1,fixedResult false (both (f.ask false) xs.2)⟩
  pair b c xs := ⟨A.pair b c xs.1,fixedResult true xs.2⟩
  node k i ms xs := ⟨A.node k i ms xs.1,fixedResult true xs.2⟩
  split b c x t := ⟨A.split b c x.schedule t.schedule,
    fixedResult t.fresh (both (x.ask false) (bind (t.ask true) 2))⟩
  dispatch k x bs := ⟨A.dispatch k x.schedule bs,fixedResult false (both (x.ask false) (armsUse bs))⟩
  nil := (A.nil,zero)
  cons x xs := (A.cons x.schedule xs.1,both (x.ask true) xs.2)
  empty := A.empty
  branch ms bits x bs := A.branch ms bits x.schedule bs
  finish := id

abbrev Produced := Returned Frag
def Produced.code (x : Produced) : Output := ⟨x.schedule,⟨x.schedule.uses,x.ask⟩⟩
abbrev binding := returning Fused.Algebra.machine Frag.uses
  (fun bs i => bs.any fun m => m.method.uses i)
abbrev target := Fused.runtime binding

variable {s : Param.Sig} {g : Ctx} {e : Expr} {tr : Tree} {u : Uses}
abbrev Source := Fused.Code binding
def produce (c : Source s g e) : Produced := c.gen id

-- The previous independent interpretations serve only as specifications.
theorem result (z : Tree) :
    (binding.eval z : Produced).schedule = z.lower ∧
    (binding.eval z : Produced).ask = (need z).ask ∧
    (binding.eval z : Produced).fresh = (birth.eval z : Bool) := by
  induction z using Tree.rec
    (motive_2 := fun xs => (binding.args xs).1 = xs.lower ∧ (binding.args xs).2 = (args xs).ask true)
    (motive_3 := fun bs => binding.arms bs = bs.lower) <;> intros
  case' fn k m a e body ih => have h := ReadSub.usage body
  case' dispatch k x bs ih j => have h := ReadSub.usesArms bs
  all_goals simp only [Fused.Algebra.eval,Fused.Algebra.args,Fused.Algebra.arms,
    Tree.lower,Trees.lower,Methods.lower,need,args,arms] at *
  all_goals simp only [binding,returning,Fused.Algebra.machine,birth,alg,Returned.fresh,
    fixedResult,underResult,ReadSub.zero] at *
  all_goals simp_all only [ReadSub.make,ReadSub.join,ReadSub.openWith,
    fixed,Frag.fn,Tree.use,Methods.use,true_and,and_true]
  all_goals repeat first | rfl | constructor

noncomputable def codeOf (c : Source s g e) : ReadSub.Code s g e where
  gen r := let x : Produced := c.gen r; (x.schedule,x.code.rights)
  correct := by
    intro r h z m j
    rw [← c.correct m j,Fused.Algebra.product_eval,Fused.Algebra.lower]
    obtain ⟨a,b,_⟩ := result z
    simp only [Produced.code,a,b,Tree.use,← ReadSub.usage]
    rfl

-- Both cached and uncached entry points return the same representation.
abbrev Cache := Fused.SourceCache target
abbrev cache := Fused.prepareSource target
variable {d : Surface.Kernel}

def compileWith (c : Cache d) (t a : Expr) : Option Produced :=
  (Fused.sourceWith d c t a).map fun r => produce r.term

def compile (d : Surface.Kernel) (t a : Expr) : Option Produced :=
  (Fused.compileSource target d t a).map fun r => produce r.term

theorem cached (c : Cache d) (t a : Expr) :
    (compileWith c t a).isSome = true ↔ d.accepts t a = true := by
  simpa [compileWith] using Fused.sourceWith_ok c t a

theorem agrees (d : Surface.Kernel) (t a : Expr) :
    (compile d t a).isSome = (WalkEmit.compile d t a).isSome := by
  apply Bool.eq_iff_iff.mpr
  simpa [compile] using (Fused.source_ok target d t a).trans WalkEmit.accepts.symm

-- Pair and node allocation follows argument evaluation. The right side of
-- split runs in a world containing the subject's allocation history.
theorem newResult {sh h r w out v} (ev : Eval sh h r tr w out v)
    (yes : (birth.eval tr : Bool) = true) : ∃ i, v = .ptr i ∧ h.length ≤ i := by
  induction ev using Eval.rec
    (motive_2 := fun h _ _ w _ _ _ => h.length ≤ w.length)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ _ _ _ _ => True) with
  | fn => exact ⟨_,rfl,Nat.le_refl _⟩
  | pair _ _ _ len | node _ _ _ len => exact ⟨_,rfl,len⟩
  | split x _ _ _ _ _ _ _ body =>
    obtain ⟨i,eq,lt⟩ := body yes
    exact ⟨i,eq,Nat.le_trans (semantics x).1.length_le lt⟩
  | nil => exact Nat.le_refl _
  | cons _ x len _ => exact Nat.le_trans len (semantics x).1.length_le
  | _ => intros; first | trivial | contradiction

theorem producedFresh {sh h r w out v} (c : Source s g e)
    (paid : Paid (Param.flat s) g e tr u) (ev : Eval sh h r tr w out v)
    (yes : (produce c).fresh = true) : ∃ i, v = .ptr i ∧ h.length ≤ i := by
  apply newResult ev
  unfold produce at yes
  rw [← c.atId paid.tree,(result tr).2.2] at yes
  exact yes
end BindingFlow
