import BindingRelease
import LocalRelease

namespace UnifiedRelease
open UK2 OneContext Param Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open Arena.OriginDrop
open LocalRelease.Issued (Block strip plain Sim)
open PaidCode (Instr)
open Fused (Renaming next)
open M1.Total (Each)
open LocalRelease (decideAfter)
abbrev Output := BindingFlow.Returned LocalRelease.Issued.Plan

abbrev Output.body (q : Output) := q.schedule.body
def Output.rights (q : Output) : ReadSub.Need := ⟨q.body.uses,q.ask⟩

-- The same return substitution that determines ownership at a binder.
private abbrev rules (a : PaidCode.After) :=
  BindingFlow.returning (LocalRelease.emit a) (fun p => p.body.uses)
    (fun bs i => bs.any fun m => m.body.uses i)

variable {s : Param.Sig} {g : Ctx} {t : Expr}

structure Source (s : Param.Sig) (g : Ctx) (t : Expr) where
  gen : Renaming → Output
  valid : ∃ (l : LocalRelease.Output s g t) (d : Fused.Code ReadSub.alg s g t),
    (∀ r, (gen r).schedule = l.gen r) ∧ (∀ r, (gen r).rights = d.gen r) ∧
    ∃ w : Fused.Code BindingFlow.birth s g t, ∀ r, (gen r).fresh = w.gen r

-- These projections occur only in proofs. Their generators reduce by projection.
noncomputable def Source.machine (c : Source s g t) : LocalRelease.Output s g t :=
  ⟨fun r => (c.gen r).schedule,by
    obtain ⟨l,_,e,_⟩ := c.valid
    exact ⟨l.ref,fun r => by rw [e]; exact l.ok r⟩⟩

noncomputable def Source.need (c : Source s g t) : Fused.Code ReadSub.alg s g t :=
  ⟨fun r => (c.gen r).rights,by
    obtain ⟨_,d,_,e,_⟩ := c.valid
    intro r h z m j
    rw [e]; exact d.correct m j⟩

noncomputable def Source.birth (c : Source s g t) : Fused.Code BindingFlow.birth s g t :=
  ⟨fun r => (c.gen r).fresh,by
    obtain ⟨_,_,_,_,w,e⟩ := c.valid
    intro r h z m j
    rw [e]; exact w.correct m j⟩

private abbrev base := rules .keep

private theorem fields {ts} (cs : Each (Source s g) ts) (r : Renaming) (ms : List YutaUsage.Grant) :
    let xs := base.inputs Source.gen r ms cs
    xs.1 = LocalRelease.ordinary.inputs LocalRelease.Output.gen r ms (cs.map fun _ c => c.machine) ∧
    ReadSub.Need.mk (fun i => xs.1.any fun x => x.body.uses i) (fun _ => xs.2) =
      ReadSub.alg.inputs Fused.Code.gen r ms (cs.map fun _ c => c.need) := by
  induction cs generalizing ms with
  | nil => cases ms <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases ms with
    | nil => exact ⟨rfl,rfl⟩
    | cons m ms =>
      simp only [Fused.Algebra.inputs,Each.map]
      split
      · obtain ⟨h,e⟩ := ih ms
        refine ⟨congrArg (List.cons (x.gen r).schedule) h,?_⟩
        rw [← e]; rfl
      · exact ih ms

private theorem branches {ts} (cs : Each (Source s g) ts) (r : Renaming) (k : String)
    (rs : List (UK2.Row × Nat)) (p : UK3.Routes) (a : PaidCode.After) :
    let bs := (rules a).methods Source.gen k r rs p cs
    bs = (LocalRelease.emit a).methods LocalRelease.Output.gen k r rs p (cs.map fun _ c => c.machine) ∧
    (fun i => bs.any fun m => m.body.uses i) =
      ReadSub.alg.methods Fused.Code.gen k r rs p (cs.map fun _ c => c.need) := by
  induction cs generalizing rs p with
  | nil => cases rs <;> cases p <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases rs with
    | nil => exact ⟨rfl,rfl⟩
    | cons row rs =>
      cases p with
      | nil => exact ⟨rfl,rfl⟩
      | cons b p =>
        cases row
        obtain ⟨h,e⟩ := ih rs p
        simp only [Fused.Algebra.methods,Each.map,← h,← e]
        exact ⟨rfl,rfl⟩

def target : WalkWith.Target Source where
  variableCode := fun {s g} i =>
    ⟨base.generators.variableCode (s := s) (g := g) i,
      ⟨LocalRelease.target.variableCode i,Fused.variableCode i,fun _ => rfl,fun _ => rfl,
        Fused.variableCode i,fun _ => rfl⟩⟩
  weaken b x := ⟨fun r => x.gen (fun i => r (i+1)),
    ⟨LocalRelease.target.weaken b x.machine,x.need.weaken b,fun _ => rfl,fun _ => rfl,
        Fused.Code.weaken b x.birth,fun _ => rfl⟩⟩
  erasedHead := fun {s g} t h =>
    ⟨base.generators.erasedHead (s := s) (g := g) t h,
      ⟨LocalRelease.target.erasedHead t h,Fused.erasedHead t h,fun _ => rfl,fun _ => rfl,
        Fused.erasedHead t h,fun _ => rfl⟩⟩
  lambda := fun {s g k b a e} ok x =>
    ⟨base.generators.lambda (g := g) (k := k) (b := b) (a := a) (e := e) ok x.gen,
      ⟨LocalRelease.target.lambda ok x.machine,Fused.lambda ok x.need,fun _ => rfl,fun _ => rfl,
        Fused.lambda ok x.birth,fun _ => rfl⟩⟩
  application := fun {s g f x k b a e} ok j u v =>
    let act := decideAfter s (.pi k b a e) .app
    ⟨(rules act).generators.application (x := x) ok j u.gen v.gen,
      ⟨LocalRelease.target.application ok j u.machine v.machine,Fused.application ok j u.need v.need,
        fun r => by cases h : b.live <;> simp only [Fused.Algebra.generators,Fused.Algebra.inputs,
          LocalRelease.target,h,Bool.false_eq_true,↓reduceIte] <;> rfl,
        fun r => by cases h : b.live <;> simp only [Fused.Algebra.generators,Fused.Algebra.inputs,
          Fused.application,h,Bool.false_eq_true,↓reduceIte] <;> rfl,
        Fused.application ok j u.birth v.birth,fun _ => rfl⟩⟩
  pair := fun {s g a x y b c A B} j u v =>
    ⟨base.generators.pair (s := s) (g := g) (x := x) (y := y) j u.gen v.gen,
      ⟨LocalRelease.target.pair j u.machine v.machine,Fused.pair j u.need v.need,
        fun r => by cases hb : b.live <;> cases hc : c.live <;>
          simp only [LocalRelease.target,Fused.Algebra.generators,Fused.Algebra.inputs,
            hb,hc,Bool.false_eq_true,↓reduceIte] <;> rfl,
        fun r => by cases hb : b.live <;> cases hc : c.live <;>
          simp only [Fused.pair,Fused.Algebra.generators,Fused.Algebra.inputs,
            hb,hc,Bool.false_eq_true,↓reduceIte] <;> rfl,
        Fused.pair j u.birth v.birth,fun _ => rfl⟩⟩
  decompose := fun {s g x b c a e m t} ok j u v =>
    let act := decideAfter s (.sigma b c a e) (.split b c)
    ⟨(rules act).generators.decompose (motive := m) (body := t) ok j u.gen v.gen,
      ⟨LocalRelease.target.decompose ok j u.machine v.machine,Fused.decompose ok j u.need v.need,
        fun _ => rfl,fun _ => rfl,
        Fused.decompose ok j u.birth v.birth,fun _ => rfl⟩⟩
  node := fun k i _ _ row key tag xs =>
    ⟨base.construct Source.gen k i row xs,
      ⟨LocalRelease.target.node k i key tag (xs.map fun _ c => c.machine),
       Fused.node k i key tag (xs.map fun _ c => c.need),fun r => by
        have h := (fields xs r (Generate.modes k row)).1
        simp only [LocalRelease.target,Fused.Algebra.construct,← h]; rfl,
       fun r => by
        have h := (fields xs r (Generate.modes k row)).2
        simp only [Fused.node,Fused.Algebra.construct,← h]
        simp [Output.rights,Output.body,base,rules,BindingFlow.returning,LocalRelease.emit,LocalRelease.Issued.build,
          LocalRelease.Issued.make,Fused.Layout.make,ReadSub.alg,ReadSub.make,ReadSub.fixed,
          List.any_map,Function.comp_def] <;> rfl,
        Fused.node k i key tag (xs.map fun _ c => c.birth),fun _ => rfl⟩⟩
  dispatch := fun {s _} k p m _ _ f key bs x =>
    let a := decideAfter s (.fam k []) (.elim k [])
    ⟨(rules a).casesOf Source.gen k p f.shape.rows bs x.gen,
      ⟨LocalRelease.target.dispatch k p m key (bs.map fun _ c => c.machine) x.machine,
       Fused.dispatch k p m key (bs.map fun _ c => c.need) x.need,fun r => by
        have h := (branches bs r k f.shape.rows.zipIdx p a).1
        simp only [LocalRelease.target,Fused.Algebra.casesOf,← h,a]; rfl,
       fun r => by
        have h := (branches bs r k f.shape.rows.zipIdx p a).2
        simp only [Fused.dispatch,Fused.Algebra.casesOf,← h]; rfl,
        Fused.dispatch k p m key (bs.map fun _ c => c.birth) x.birth,fun _ => rfl⟩⟩

def emit (c : Source s g t) := c.gen id

-- Jobs use separate stores. The theorem includes after-actions and failures.
open LocalRelease.Issued (drive interleave) in
theorem order (q : Output) (depth : Nat)
    {len : Fin (q.schedule.lanes depth).length → Nat} {u v : List (Weave.Event len)}
    (a : Weave.Linear u) (b : Weave.Linear v) :
    drive (q.schedule.lanes depth).get (u.map Sigma.fst) =
      drive (q.schedule.lanes depth).get (v.map Sigma.fst) :=
  interleave _ a b

-- A single Paid witness fixes the mask, return query, code and every cut.
theorem outputs {tr u} (c : Source s g t) (paid : Paid (flat s) g t tr u) :
    (emit c).rights = ReadSub.need tr ∧ Sim (emit c).body tr.lower ∧
    ∀ n, ((emit c).schedule.lanes n).map PaidCode.erase = DerivationIR.splitAt n tr := by
  have z := c.machine.ok id
  rw [← c.machine.ref.atId paid.tree,ResourceAlgebra.Spec.correct] at z
  exact ⟨(c.need.atId paid.tree).symm,z.1,z.2⟩

theorem issued {tr u sh h r w z v} (c : Source s g t) (paid : Paid (flat s) g t tr u)
    (ev : Eval sh h r tr w z v) (yes : (emit c).fresh = true) :
    ∃ i, v = .ptr i ∧ h.length ≤ i := by
  apply BindingFlow.newResult ev
  rw [c.birth.atId paid.tree]
  exact yes

theorem transfer {tr u r σ b} {f : Nat → List Nat}
    (c : Source s g t) (paid : Paid (flat s) g t tr u) (stock : Stock s b g σ r u tr.reads)
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    Conserve.rights f (selectEnv (emit c).body.uses r) = Conserve.due f u r ∧
    (Conserve.due f u r ++ Conserve.rights f (burn (emit c).body.uses r)).Perm
      (Conserve.rights f r) := by
  have h : (emit c).body.uses = tr.reads :=
    (congrArg ReadSub.Need.use (outputs c paid).1).trans (ReadSub.usage tr)
  rw [h]
  exact LocalRelease.usage paid stock empty
def compile {D : Fams} {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (t a : Expr) : Option Output :=
  match Fused.check (src := target) tab ctx.known ctx.env t a with
  | .no _ => none
  | .yes o => some (emit o.term)

variable {D : Fams}
def visit {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (body result : Expr) : List Binder → Option Output
  | [] => compile tab ctx body result
  | b::bs =>
    let ok := tab.table.2.ready
    match (OneContext.walk ok ctx.known b.ty).sorted ok ctx.known.formed with
    | .no _ => none
    | .yes ty _ l j =>
      let x := Binder.mk b.mode ty.out
      match asksR ok ctx.known.formed x ⟨l,j⟩, Via.existsR (ty.use false) with
      | .isTrue _,.isTrue _ =>
        visit tab ⟨ctx.known.bind ok x ⟨l,j⟩,WalkWith.Bindings.bind target ctx.env x⟩ body result bs
      | _,_ => none

def build (d : Surface.Kernel) (params : List Binder) (body result : Expr) : Option Output :=
  if w : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built (List.all_eq_true.mp w)
    visit tab ctx (d.writeAt params.length body) (d.writeAt params.length result)
      (params.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩)
  else none

def Certified (D : Fams) (S : Scope) (body result : Expr) (q : Output) :=
  Types D.sig S.ctx (S.at_ body) (S.at_ result) ∧
  ∃ u tr, ∃ c : Source D.sig S.ctx (S.at_ body),
    Spends (flat D.sig) S.ctx (S.at_ body) u ∧
    Paid (flat D.sig) S.ctx (S.at_ body) tr u ∧ emit c = q

open UK3 in
theorem certified {S : Scope} {tab : Tabled D} {ctx : Fused.Context target D S} {t a q}
    (f : ReadSub.Funded D S) (hit : compile tab ctx t a = some q) :
    Certified D S t a q := by
  unfold compile at hit
  split at hit
  · contradiction
  · rename_i o _
    cases hit
    obtain ⟨F,pay,budget⟩ := f
    have T := tab.table.2
    obtain ⟨u,sp,le⟩ := o.checked.admit.pays T.ready rfl ⟨_,o.checked.typed⟩ pay
      (Usage.upperBudget (budget_iff.mpr o.checked.budget))
      (Usage.upperBudget (budget_iff.mpr (budget _ o.checked.budget)))
    obtain ⟨tr,paid⟩ := erasePaid (by simp [flat,T.closed]) sp
    exact ⟨o.checked.typed,u,tr,o.term,sp,paid,rfl⟩

structure Plan where
  image : PaidCode.Image
  ids : List Nat
  stack : Stack

def generate (q : Output) (xs : BindingRelease.ScopeCode) (r : Rho)
    (bs : List PaidCode.Code) (rest : Stack) : Plan :=
  let env := selectEnv q.rights.use r
  let stk := env.filterMap id
  let z := q.body.code (Yuta.Memory.dense env) bs
  ⟨⟨z.1 ++ plain (Frag.cleanup stk.length),z.2⟩,
    ReadSub.drops q.rights (StockRoute.routes (BindingRelease.rights xs)) (BindingRelease.issued xs),
    stk ++ rest⟩

def Plan.erase (p : Plan) : ReadSub.Plan := ⟨PaidCode.erase p.image,p.ids,p.stack⟩

-- The plain generator exists only in proofs.
noncomputable def reference (c : Source s g t) : ReadSub.Code s g t where
  gen r := ((c.machine.ref.gen r).frag,c.need.gen r)
  correct := by
    intro r h z maps tree
    rw [Fused.Algebra.product_eval,Fused.Algebra.lower,c.need.correct maps tree,
      ← c.machine.ref.correct maps tree,ResourceAlgebra.Spec.correct]
    rfl

theorem projection {tr u} (c : Source s g t) (ref : ReadSub.Code s g t)
    (paid : Paid (flat s) g t tr u) (xs r bs rest) :
    (generate (emit c) xs r bs rest).erase =
      BindingRelease.generate (ReadSub.emit ref) xs r (strip bs) rest := by
  obtain ⟨dep,sim,_⟩ := outputs c paid
  rw [ReadSub.emitted ref paid]
  simp only [Plan.erase,generate,dep,BindingRelease.generate,
    StockRoute.staticPlan,ReadSub.plan,sim.2,PaidCode.erase,List.map_append,LocalRelease.Issued.plain_eq]
  rfl

def pending (store : Pop.Store) (ids : List Nat) :=
  ids.filter fun i => (Pop.get store.rows i).isSome

theorem mem {store ids i} : i ∈ pending store ids ↔ i ∈ ids ∧ Pop.Has store i := by
  simp [pending,Pop.Has,Option.isSome_iff_exists]

def close (store : Pop.Store) (ids : List Nat) :=
  (pending store ids).foldl Live.release store

def Plan.run (p : Plan) (vs : List Value) (store : Pop.Store) (fuel : Nat) :
    Option (Pop.Store × Stack) := do
  let ⟨last,stk,[]⟩ ← PaidCode.run p.image.blocks ⟨store,p.stack,p.image.entry⟩ fuel | none
  return (close last (p.ids.map (BindingRelease.locations vs)),stk)

theorem exitSafe {c : Config} {store} {ids : List Nat} (ok : Sound c store) (own : OwnedStore store)
    (nd : ids.Nodup) (gone : ∀ i ∈ ids, ¬Visible c i) :
    Sound c (close store ids) ∧ OwnedStore (close store ids) ∧
      ∀ i ∈ ids, ¬Pop.Has (close store ids) i := by
  obtain ⟨h,l,tr⟩ := own
  obtain ⟨safe,auth,_⟩ := Uniqueness.freeRegion (bs := []) (ids := pending store ids) ok tr
    (nd.sublist List.filter_sublist) (fun _ m => (mem.mp m).2) (fun i m => gone i (mem.mp m).1)
  refine ⟨safe,⟨_,_,auth⟩,?_⟩
  intro i m hit
  obtain ⟨gen,ticket⟩ := (auth.2 i).mp hit
  rw [BindingRelease.cancelled] at ticket
  split at ticket
  · contradiction
  · rename_i no
    exact no (mem.mpr ⟨m,(tr.2 i).mpr ⟨gen,ticket⟩⟩)

def forget (x : PaidCode.State) : Arena.Frame Pop.Store := ⟨x.mem,x.stack,x.code.map Instr.op⟩
open PaidCode (openBox runOp)
open scoped CommonStep.Machine.Rules in
theorem openEq (bs : List PaidCode.Code) (s : Pop.Store) (op : Op) (ops : PaidCode.Code)
    (xs : Stack) (row : Arena.Row) :
    (openBox s bs op ops xs row).map forget =
      CommonStep.Machine.openRow s (strip bs) op (ops.map Instr.op) xs row := by
  rcases row with ⟨k,fs⟩
  cases op with
  | split => cases k <;> rfl
  | app =>
    cases k with
    | fn m j =>
      cases xs <;> cases h : m.live <;> cases b : bs[j]? <;>
        simp [openBox,h,b,forget,strip]
    | _ => rfl
  | elim name arms =>
    cases k with
    | node _ j =>
      cases h : arms[j]? with
      | none => simp [openBox,h]
      | some z => cases b : bs[z.1]? <;> simp [openBox,h,b,forget,strip]
    | _ => rfl
  | _ => rfl

theorem opEq (bs : List PaidCode.Code) (s : Pop.Store) (xs : Stack) (op : Op) (ops : PaidCode.Code) :
    (runOp bs s xs op ops).map forget =
    Arena.dispatch sparse (strip bs) ⟨s,xs,op::ops.map Instr.op⟩ := by
  cases op with
  | app | split | elim =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      rcases x with ⟨m,v⟩
      cases v with
      | ptr i =>
        cases h : Pop.get s.rows i <;> simp [runOp,Arena.dispatch,sparse,h,openEq]
      | _ => rfl
  | load i => cases h : xs[i]? <;> simp [runOp,Arena.dispatch,h,forget]
  | swap => cases xs with
    | nil => rfl
    | cons _ ys => cases ys <;> rfl
  | bind => cases xs <;> rfl
  | _ => rfl

-- Only actual freeTop sites require a proof. No run-time certificate.
def TypedSite (sig : Param.Sig) (c d : Config) (op : Op) (i : Nat) : Prop :=
  ∃ g x A σ w b a f past,
    Tidy sig ∧ Types sig g x A ∧ Param.Maps sig σ g [] ∧ UK3.Star (UK3.run σ x) w ∧
    SoundBook sig b ∧ Points b (.ptr i) w ∧ d.history <+: a ∧
    LocalRelease.decideAfter sig A op = .freeTop ∧
    Flow.Law (shareAt sig b.ty) a f ∧ Arena.Valid c ∧
    SlotsOK (shareAt sig b.ty) c.stack ∧ Flow.Balance (shareAt sig b.ty) f c past

def Audit (P : Config → Config → Op → Nat → Prop) (bs : List PaidCode.Code) (x : PaidCode.State) (start : Config) :=
  ∀ n (c d : Config) (s : Pop.Store) op tail,
    Trace (strip bs) start c → Rule (strip bs) c d →
    c.code = op :: tail.map Instr.op →
    PaidCode.run bs x n = some ⟨s,c.stack,⟨op,.freeTop⟩::tail⟩ →
    ∀ m i rest, c.stack = ⟨m,.ptr i⟩::rest →
    P c d op i

def Sites := Audit fun _ d _ i => ∀ t, Sound d t → Sound d (Live.release t i)

theorem typedSites {bs x start} (audit : Audit (TypedSite s) bs x start) : Sites bs x start := by
  intro n c d store op tail path rule code run m i rest stack t sound
  obtain ⟨_,_,_,_,_,_,_,_,_,tidy,ty,maps,red,book,point,pre,free,law,valid,slots,bal⟩ :=
    audit n c d store op tail path rule code run m i rest stack
  exact (LocalRelease.safe tidy ty maps red book point rule pre code stack free law valid slots bal sound).1

theorem replay {bs : List PaidCode.Code} {x y : Config} {store : Pop.Store} {code : PaidCode.Code}
    (tr : Trace (strip bs) x y) (ok : Sound x store) (own : OwnedStore store)
    (valid : Arena.Valid x) (eq : code.map Instr.op = x.code)
    (sites : Sites bs ⟨store,x.stack,code⟩ x) (done : y.code = []) :
    ∃ t N, Sound y t ∧ OwnedStore t ∧
      ∀ n ≥ N, PaidCode.run bs ⟨store,x.stack,code⟩ n = some ⟨t,y.stack,[]⟩ := by
  induction tr generalizing store code with
  | nil =>
    rw [done] at eq
    have nil := List.map_eq_nil_iff.mp eq
    subst code
    exact ⟨_,0,ok,own,fun n _ => by cases n <;> rfl⟩
  | @cons x y z rule tr ih =>
    cases code with
    | nil => cases rule <;> contradiction
    | cons inst tail =>
      obtain ⟨t,change,exec,post⟩ := Live.advance rule ok
      simp only [Pop.frame,← eq,List.map_cons] at exec
      rw [← opEq] at exec
      obtain ⟨⟨u,stk,ops⟩,hit,same⟩ := Option.map_eq_some_iff.mp exec
      simp only [forget,Arena.Frame.mk.injEq] at same
      obtain ⟨rfl,rfl,opsEq⟩ := same
      have auth := own.advance (exactGuard ok).sorted change
      have cut : Sound y (PaidCode.release inst.after x.stack u) ∧
          OwnedStore (PaidCode.release inst.after x.stack u) := by
        rcases inst with ⟨op,act⟩
        cases act with
        | keep => exact ⟨post,auth⟩
        | freeTop =>
          cases e : x.stack with
          | nil => exact ⟨post,auth⟩
          | cons head rest =>
            rcases head with ⟨m,v⟩
            cases v with
            | ptr i =>
              exact ⟨sites 0 x y store op tail .nil rule eq.symm rfl m i rest e u post,
                returnRegion auth (fun _ h => ((hasAfter (exactGuard post).sorted).mp h).2)⟩
            | _ => exact ⟨post,auth⟩
      have good := Arena.preserve rule valid
      obtain ⟨safe,kept⟩ := reclaimed cut.1 good cut.2
      let next := reclaim (PaidCode.release inst.after x.stack u) y.stack
      have one : PaidCode.step bs ⟨store,x.stack,inst::tail⟩ inst tail =
          some ⟨next,y.stack,ops⟩ := by simp [PaidCode.step,hit,next]
      have more : Sites bs ⟨next,y.stack,ops⟩ y := by
        intro n c d s op tail' path r e run
        apply sites (n+1) c d s op tail' (.cons rule path) r e
        simpa [PaidCode.run,one] using run
      obtain ⟨final,N,last,a,loop⟩ := ih safe kept good opsEq more done
      refine ⟨final,N+1,last,a,?_⟩
      intro n ge
      cases n with
      | zero => omega
      | succ n => simpa [PaidCode.run,one] using loop n (by omega)


open ReadSub
theorem checked {u tree σ b r a bs rest store H L xs vs}
    (c : Source D.sig g t)
    (ok : StockRoute.Ready (D := D) (reference c) u tree σ b r a (strip bs) rest store H L)
    (prior : BindingRelease.Valid xs vs a r rest store)
    (sites : let p := generate (emit c) xs r bs rest
             Sites p.image.blocks ⟨store,p.stack,p.image.entry⟩ (entry a tree r (strip bs) rest)) :
    let p := generate (emit c) xs r bs rest
    ∃ b' v w z post N,
      UK3.Star (UK3.run σ t) w ∧ Points b' v w ∧
      Sound (resumed z v rest []) post ∧ OwnedStore post ∧
      (∀ i ∈ p.ids.map (BindingRelease.locations vs), ¬Pop.Has post i) ∧
      ∀ n ≥ N, p.run vs store n = some (post,ret v::rest) := by
  intro p
  let ref := reference c
  let prog := StockRoute.program (ReadSub.emit ref) r (strip bs)
  have win : Window prog (strip bs) (OriginDrop.code tree r (strip bs)).2 := by
    unfold prog
    rw [emitted ref ok.paid]
    simp only [StockRoute.program,plan,usage]
    exact fun _ _ _ => rfl
  have sound := ok.sound
  rw [emitted (reference c) ok.paid] at sound
  simp only [startAt,usage] at sound
  change Sound (entry a tree r (strip bs) rest) store at sound
  obtain ⟨b',v,w,z,_,_,red,pt,corr,path,ev,_⟩ :=
    bodyWitness ok.tab ok.paid ok.stock ok.maps ok.book ok.checked win sound ok.link ok.order ok.caller
  have valid := validOf sound ok.order
  have low : Arena.Below (Lifetime.inputs tree.reads r ++ rest) a.length := valid.2
  have order : Ordered z := (invariant path.trace valid).1
  have proj : p.erase = _ := projection c ref ok.paid xs r bs rest
  have blocks : strip p.image.blocks = prog.blocks :=
    congrArg (fun q => q.program.blocks) proj
  have ops := congrArg (fun q => q.program.entry) proj
  have stk := congrArg ReadSub.Plan.stack proj
  have ids := congrArg ReadSub.Plan.ids proj
  rw [emitted ref ok.paid] at ops stk ids
  simp only [BindingRelease.generate,StockRoute.staticPlan,plan,usage,Plan.erase,PaidCode.erase] at ops stk ids
  have tr : Trace (strip p.image.blocks) (entry a tree r (strip bs) rest) (resumed z v rest []) :=
    blocks.symm ▸ path.trace
  have stackEq : p.stack = (entry a tree r (strip bs) rest).stack := stk
  change Sites p.image.blocks ⟨store,p.stack,p.image.entry⟩ _ at sites
  rw [stackEq] at sites
  obtain ⟨last,N,safe,auth,loop⟩ := replay tr sound ⟨H,L,ok.tracks⟩ valid ops sites rfl
  let loc := BindingRelease.locations vs
  have sub : (p.ids.map loc).Sublist ((BindingRelease.issued xs).map loc) := by
    rw [ids]; exact List.filter_sublist.map _
  have gone : ∀ i ∈ p.ids.map loc, ¬Visible (resumed z v rest []) i := by
    rw [← Uniqueness.region _ safe,Lifetime.cutIff (xs := [ret v]) (rest := rest) rfl safe,ids]
    intro i m
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    obtain ⟨mem,free⟩ := List.mem_filter.mp mj
    obtain ⟨_,born,older⟩ := prior.live j mem
    have lt' : loc j < b.objs.length := ok.link.size ▸ born.origin.1
    have fit : ReadSub.Fits ⟨z,loc j⟩ b'.objs := by
      refine ⟨order,?_⟩
      intro k obj hit
      obtain ⟨kind,h,_⟩ := corr.find hit
      exact ⟨kind,h⟩
    have env := pull (b := true) (t := tree) (z := z) path.grows ok.order
      (belowAppend.mp low).1 born.origin.2 (by simpa using free)
    exact ⟨full ((semantics ev).2.2 _ fit lt' true env),
      fun read => before ok.order older (shrink path.grows ok.order (belowAppend.mp low).2 read)⟩
  obtain ⟨post,own,absent⟩ := exitSafe safe auth (prior.distinct.sublist sub) gone
  refine ⟨b',v,w,z,_,N,red,pt,post,own,absent,?_⟩
  intro n ge
  unfold Plan.run
  rw [stackEq,loop n ge]
  rfl

-- A short fuel budget cannot trigger a premature scope exit.
theorem stable {bs x n s stk} (hit : PaidCode.run bs x n = some ⟨s,stk,[]⟩) (k : Nat) :
    PaidCode.run bs x (n+k) = some ⟨s,stk,[]⟩ := by
  induction n generalizing x with
  | zero =>
    simp only [PaidCode.run,Option.some.injEq] at hit
    subst x
    rw [Nat.zero_add]
    cases k <;> rfl
  | succ n ih =>
    rw [Nat.succ_add]
    cases x with
    | mk mem stack code =>
      cases code with
      | nil => exact hit
      | cons i tail =>
        simp only [PaidCode.run] at hit ⊢
        cases step : PaidCode.step bs ⟨mem,stack,i::tail⟩ i tail <;>
          simp [step] at hit ⊢
        exact ih hit

theorem unique {p : Plan} {vs store n result} (hit : p.run vs store n = some result)
    (k : Nat) : p.run vs store (n+k) = some result := by
  unfold Plan.run at hit ⊢
  cases run : PaidCode.run p.image.blocks ⟨store,p.stack,p.image.entry⟩ n with
  | none => simp [run] at hit
  | some state =>
    rcases state with ⟨s,stk,code⟩
    cases code with
    | cons => simp [run] at hit
    | nil => rw [stable run k,← run]; exact hit

#print axioms outputs
#print axioms issued
#print axioms transfer
#print axioms order
#print axioms certified
#print axioms unique
#print axioms projection
#print axioms typedSites
#print axioms checked
end UnifiedRelease
