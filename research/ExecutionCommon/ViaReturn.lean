import GoodWitness
import UseSplit

/-! Use the existing walk for every rule. The reference binary predates the
    parametric Good, so GoodWitness compiles the current declaration under
    Shared. This is the only bridge from that binary's monomorphic record. -/
namespace ViaReturn
open UK2 UK3 OneContext Param
open BindingFlow (Source target)
variable {D : Fams} {S : Scope} {t a : Expr}
variable {C : Sig → Ctx → Expr → Type} {src : WalkWith.Target C}

@[inline] def plain (g : Good D S t) : Shared.Good D S t :=
  ⟨g.out,g.eq,g.ty,g.typed,g.formed,(),g.use⟩

-- No separate Info, term recursion, field traversal or branch checker.
-- All consumers use one visit. The payload stays delayed until demanded.
@[inline] def result (v : WalkWith.Visit D S t) (op : WalkWith.Target C)
    (env : WalkWith.Bindings C D.sig S) :=
  (plain v.good).withResult (fun _ : Unit => v.resume (.emit op env))

theorem projection (v : WalkWith.Visit D S t) (op : WalkWith.Target C)
    (env : WalkWith.Bindings C D.sig S) (live : Bool) :
    ((result v op env).use live).run.map Prod.fst = (v.good.use live).run :=
  Shared.Good.withResult_fst _ _ _

theorem returning (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings Source D.sig S) (live : Bool) {cost code}
    (hit : ((result v target env).use live).run = some (cost,code)) :
    Admit D S live t cost.den ∧
    ∀ {ρ h z}, Maps D.sig (Fused.sub ρ) S.ctx h →
      Yuta.Memory.TreeAt (flat D.sig) h (UK3.run (Fused.sub ρ) (S.at_ t)) z →
      (code ()).gen ρ = BindingFlow.binding.eval z :=
  ⟨(((result v target env).use live).iff_run _).mp (by rw [hit]; rfl),
    fun m er => ((code ()).correct m er).symm⟩

def buy {α : Type} : Fused.Purchase D S t α := fun g make =>
  ⟨(((plain g).withResult make).use true).run.bind fun (cost,emit) =>
    if @decide _ (budgetR S.frame cost.den) then some (cost,emit ()) else none, by
    intro z
    have h := (Fused.purchase g make).iff_run z
    rw [Shared.Good.withResult_run]
    dsimp only [plain]
    dsimp only [Fused.purchase] at h
    cases e : (g.use true).run <;> rw [e] at h <;> exact h⟩

private theorem viaExt {α β} {den : β → α} {p : M1.Total.Rule α}
    {x y : Via den p} (h : x.run = y.run) : x = y := by
  cases x; cases y; cases h; rfl

-- Equality of the full witness includes rejection before/after the budget
-- check. No equality test on generated code is needed.
theorem buy_eq {α : Type} :
    (buy : Fused.Purchase D S t α) = Fused.purchase := by
  funext g make
  apply viaExt
  dsimp only [buy,Fused.purchase]
  rw [Shared.Good.withResult_run]
  dsimp only [plain]
  cases (g.use true).run <;> rfl

@[inline] def check (op : WalkWith.Target C) (tab : Tabled D) (n : Known D S)
    (env : WalkWith.Bindings C D.sig S) (t a : Expr) : Fused.Decision op D S t a :=
  Fused.checkWith (src := op) tab n t a
    (fun _ => WalkWith.walkBoth tab.table.2.ready n t)
    (fun v => v.resume (.emit op env)) buy

theorem check_eq (op : WalkWith.Target C) (tab : Tabled D) (n : Known D S)
    (env : WalkWith.Bindings C D.sig S) (t a : Expr) :
    check op tab n env t a = Fused.check (src := op) tab n env t a := by
  unfold check Fused.check
  rw [buy_eq]

variable {d : Surface.Kernel} {x : Expr}

def entry (cache : Fused.SourceCache src d) (x a : Expr) :
    Option (Fused.EntryResult src d x a) :=
  if fixedAt 0 x && fixedAt 0 a then
    match check src d.log.tabled (d.module.eq ▸ d.module.known) cache.env (d.entry x) (d.entry a) with
    | .no _ => none
    | .yes r => some r
  else none

-- Includes type, exact sparse usage, and the entire target-specific result.
theorem entry_eq (cache : Fused.SourceCache src d) (x a : Expr) :
    entry cache x a = Fused.sourceWith d cache x a := by
  unfold entry Fused.sourceWith
  rw [check_eq]; rfl

def compileWith (cache : BindingFlow.Cache d) (x a : Expr) :=
  (entry cache x a).map fun r => BindingFlow.produce r.term

def compile (d : Surface.Kernel) (x a : Expr) :=
  if h : d.module.items.all (·.body.isSome) then
    compileWith (BindingFlow.cache d (List.all_eq_true.mp h)) x a
  else none

theorem cached (cache : BindingFlow.Cache d) (x a : Expr) :
    compileWith cache x a = BindingFlow.compileWith cache x a := by
  unfold compileWith BindingFlow.compileWith
  rw [entry_eq]

theorem allRules (d : Surface.Kernel) (x a : Expr) :
    compile d x a = BindingFlow.compile d x a := by
  unfold compile BindingFlow.compile Fused.compileSource
  split
  · exact cached _ _ _
  · rfl

def checkAt (tab : Tabled D) (ctx : Fused.Context target D S) (t a : Expr) :=
  match check target tab ctx.known ctx.env t a with
  | .no _ => none
  | .yes r => some (BindingFlow.produce r.term)

theorem open_eq (tab : Tabled D) (ctx : Fused.Context target D S) (t a : Expr) :
    checkAt tab ctx t a = BindingRelease.checkAt tab ctx t a := by
  unfold checkAt BindingRelease.checkAt
  rw [check_eq]; rfl

-- The user chooses any split depth after the single accepted entry.
theorem parallel {cache : WalkEmit.Cache d} {o : Fused.EntryResult WalkEmit.target d x a}
    (hit : entry cache x a = some o) (depth : Nat) :
    let ps := (o.term.gen id : ResourceAlgebra.Piece).lanes depth
    DerivationIR.SafePool d.fams.sig ps ps.length := by
  have ok := (Fused.sourceWith_ok cache x a).mp (by rw [← entry_eq,hit]; rfl)
  exact WalkEmit.parallel ⟨o,cache.whole,ok⟩ depth

open LocalRelease.Issued (drive) in
theorem order {cache : Fused.SourceCache UnifiedRelease.target d}
    {o : Fused.EntryResult UnifiedRelease.target d x a}
    (_hit : entry cache x a = some o) (depth : Nat)
    {len : Fin ((UnifiedRelease.emit o.term).schedule.lanes depth).length → Nat}
    {u v : List (Weave.Event len)} (l : Weave.Linear u) (r : Weave.Linear v) :
    let ps := (UnifiedRelease.emit o.term).schedule.lanes depth
    drive ps.get (u.map Sigma.fst) = drive ps.get (v.map Sigma.fst) :=
  UnifiedRelease.order _ depth l r

end ViaReturn
