import Fused

/-! Projections of the pre-erasure source algebra. No runtime target is
needed to compute, and no logical recipe is needed to emit a program. -/
namespace Fused
open UK2 UK3 Param OneContext Yuta.Memory
def kernel : WalkWith.Target (fun _ _ _ => Unit) := by
  constructor <;> intros <;> exact ()

variable {d : Surface.Kernel} {x a : Expr} {alg : Algebra}

private def checkedOnly {D S t} : OneContext.Walk D S t → WalkWith.Checked false D S t
  | .no bad => .no bad
  | .yes g => .yes (ULift.up g)

-- No code environment or traversal of declaration bodies is needed for Unit.
def compileKernel (d : Surface.Kernel) (x a : Expr) : Option (EntryResult kernel d x a) :=
  if d.module.items.all (·.body.isSome) then
    if fixedAt 0 x && fixedAt 0 a then
      let n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
      match checkWith (src := kernel) d.log.tabled n (d.entry x) (d.entry a)
          (fun _ => checkedOnly (walk d.log.tabled.table.2.ready n (d.entry x))) (fun _ => ()) with
      | .no _ => none
      | .yes result => some result
    else none
  else none

private theorem unitCheck {D S} (tab : Tabled D) (n : Known D S) (t a : Expr)
    (env : WalkWith.Bindings (fun _ _ _ => Unit) D.sig S) :
    checkWith (src := kernel) tab n t a
      (fun _ => checkedOnly (walk tab.table.2.ready n t)) (fun _ => ()) =
    check (src := kernel) tab n env t a := by
  unfold check checkWith
  dsimp only
  rw [← WalkWith.forgetWalk]
  cases WalkWith.walkBoth tab.table.2.ready n t with
  | no => rfl
  | yes w =>
    iterate 2 (split <;> try rfl)
    dsimp only
    have hu : w.resume (.emit kernel env) = () := Subsingleton.elim _ _
    rw [hu]; simp only [WalkWith.View.good,checkedOnly,WalkWith.Checked.forget]; split <;> rfl

theorem compileKernel_eq (d : Surface.Kernel) (x a : Expr) :
    compileKernel d x a = compileSource kernel d x a := by
  unfold compileKernel compileSource
  split
  · rename_i h
    unfold sourceWith
    split
    · dsimp only
      rw [unitCheck _ _ _ _ (prepareSource kernel d (List.all_eq_true.mp h)).env]
      cases check (src := kernel) d.log.tabled (d.module.eq ▸ d.module.known) (prepareSource kernel d (List.all_eq_true.mp h)).env (d.entry x) (d.entry a) <;> rfl
    · rfl
  · rfl

#print axioms compileKernel_eq


def SourceResult.compute {D S t b} (r : SourceResult kernel D S t b) :=
  fun n : Nat => UK2.computeAt n r.out

def SourceResult.normalize {D S t b} (r : SourceResult kernel D S t b) :=
  M1.Total.nf r.out r.strongOut

def SourceResult.order {D S t b} (r : SourceResult kernel D S t b) :=
  M1.Direct.body (.eval [] r.out)

theorem kernelCorrect (r : EntryResult kernel d x a) :
    (∀ n, r.compute n = computeAt n (Generate.Entry d x)) ∧
    r.normalize = M1.Total.nf (Generate.Entry d x) r.strong ∧
    r.order = M1.Direct.body (.eval [] (Generate.Entry d x)) :=
  ⟨fun n => congrArg (UK2.computeAt n) r.eq, nf_eq_of_eq r.eq _ _,
   by rw [SourceResult.order,r.eq]⟩

-- The output of each separate compilation agrees with the joint one.
-- The same typed entry and the same usage-aware erasure witness both sides.
theorem separate {o : Emitted alg} (hit : compileFor alg d x a = some o) :
    ∃ l r, compileKernel d x a = some l ∧ compileSource (runtime alg) d x a = some r ∧
      Join l.inferred r.inferred ∧ l.usage.den = o.usage.den ∧ r.usage.den = o.usage.den ∧
      (∀ n, l.compute n = o.compute n) ∧ l.normalize = o.normalize () ∧
      l.order = o.order () ∧ r.emit = o.payload ∧
      ∃ u z, Spends (flat d.fams.sig) [] (Generate.Entry d x) u ∧
        Paid (flat d.fams.sig) [] (Generate.Entry d x) z u ∧
        alg.finish (alg.eval z) = r.emit := by
  obtain ⟨whole,ok,c⟩ := certifiedFor hit
  obtain ⟨l,left⟩ := Option.isSome_iff_exists.mp ((source_ok kernel d x a).mpr ⟨whole,ok⟩)
  obtain ⟨r,right,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨u,z,sp,p,code⟩ := ValidFor.paid c whole
  obtain ⟨depth,norm,plan⟩ := kernelCorrect l
  exact ⟨l,r,(compileKernel_eq _ _ _).trans left,right,typeUnique l.typed r.typed,sourceUsage l r.checked.admit,
    rfl,fun n => (depth n).trans (c.bounds n).symm,
    norm.trans (c.normal l.strong).symm,plan.trans c.schedule.symm,
    rfl,u,z,sp,p,code⟩

-- No restriction on the second interpretation. In particular it need not
-- be implemented by an erasure or by a known backend.
theorem kernelBeside {C : Sig → Ctx → Expr → Type} (other : WalkWith.Target C) (d : Surface.Kernel) (x a : Expr) :
    (compileSource other d x a).map (fun r => (r.out,r.inferred,r.usage)) =
      (compileKernel d x a).map (fun r => (r.out,r.inferred,r.usage)) := by
  rw [compileKernel_eq]
  unfold compileSource
  split
  · exact sameCheck _ _ _ _
  · rfl

-- The existing same-type, same-usage counterexample rules out *every*
-- interpretation that factors exclusively through runtime erasure.
theorem noErasedKernel (D : Fams) (B : Algebra) :
    ¬ ∃ recover : B.Result → Expr → Uses → Expr, ∀ t a u z nf,
      Types D.sig [] t a → Shown D [] t → Spends (flat D.sig) [] t u →
      TreeOf D.sig t z → computeAt 8 t = .ok nf →
      recover (B.finish (B.eval z)) a u = nf := by
  rintro ⟨f,h⟩
  exact Projection.Limits.noRecovery D ⟨fun z => f (B.finish (B.eval z)),h⟩

#print axioms source_ok
#print axioms kernelCorrect
#print axioms kernelBeside
#print axioms separate
#print axioms noErasedKernel
end Fused
