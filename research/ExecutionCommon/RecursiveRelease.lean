import ContextRelease

namespace RecursiveRelease
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open ReadSub (Need both bind keeps fixed)
open BindingRelease (issued locations ScopeCode)
open ContextRelease (routes)
abbrev Row := ReadSub.Mask

-- Each row describes an intermediate return, in evaluation order.
-- The final return is kept separate so that a consumer can open its shell.
structure Plan where
  result : Need
  rows : List Row

def Plan.all (p : Plan) := p.rows ++ [p.result.ask true]
def protect (p : Plan) (m : Row) := p.all.map fun n => both n m
def serial (p q : Plan) := protect p q.result.use ++ protect q (p.result.ask true)
def splitRows (x t : Plan) :=
  protect x (bind t.result.use 2) ++ t.all.map fun n => both (x.result.ask true) (bind n 2)

-- Latent bodies are separate regions of control. A closure captures now.
-- Dispatch reserves the union of captures once, never a sum of arm releases.
structure Choices where
  uses : Row
  branches : List Plan

def alg : Fused.Algebra where
  Term := Plan
  Args := Plan
  Arms := Choices
  Result := Plan
  var j := ⟨ReadSub.alg.var j,[]⟩
  imm := ⟨ReadSub.alg.imm,[]⟩
  fn k m src t := ⟨ReadSub.alg.fn k m src t.result,[]⟩
  call f xs := ⟨ReadSub.alg.call f.result xs.result, serial xs f⟩
  pair b c xs := ⟨ReadSub.alg.pair b c xs.result,xs.all⟩
  node k j ms xs := ⟨ReadSub.alg.node k j ms xs.result,xs.all⟩
  split b c x t := ⟨ReadSub.alg.split b c x.result t.result,splitRows x t⟩
  dispatch k x bs := ⟨ReadSub.alg.dispatch k x.result bs.uses,protect x bs.uses⟩
  nil := ⟨ReadSub.alg.nil,[]⟩
  cons x xs := ⟨ReadSub.alg.cons x.result xs.result,serial xs x⟩
  empty := ⟨ReadSub.zero,[]⟩
  branch ms bits x xs := ⟨ReadSub.alg.branch ms bits x.result xs.uses,x::xs.branches⟩
  finish := id

noncomputable abbrev term (t : Tree) : Plan := alg.eval t
noncomputable abbrev args (t : Trees) : Plan := alg.args t
noncomputable abbrev arms (t : Methods) : Choices := alg.arms t

mutual
theorem project (t : Tree) : (term t).result = ReadSub.need t := by
  cases t with
  | var | imm => rfl
  | fn _ _ _ _ t => exact congrArg (ReadSub.alg.fn _ _ _) (project t)
  | call f xs => exact congr (congrArg ReadSub.alg.call (project f)) (projectArgs xs)
  | pair _ _ xs => exact congrArg (ReadSub.alg.pair _ _) (projectArgs xs)
  | node _ _ _ xs => exact congrArg (ReadSub.alg.node _ _ _) (projectArgs xs)
  | split _ _ x t => exact congr (congrArg (ReadSub.alg.split _ _) (project x)) (project t)
  | dispatch _ x bs => exact congr (congrArg (ReadSub.alg.dispatch _) (project x)) (projectArms bs)
theorem projectArgs (xs : Trees) : (args xs).result = ReadSub.args xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact congr (congrArg ReadSub.alg.cons (project x)) (projectArgs xs)
theorem projectArms (bs : Methods) : (arms bs).uses = ReadSub.arms bs := by
  cases bs with
  | nil => rfl
  | cons ms bits x xs => exact congr (congrArg (ReadSub.alg.branch ms bits) (project x)) (projectArms xs)
end

theorem selected {bs : Methods} {j ms bits t} (hit : bs.atTag j = some (ms,bits,t)) :
    (arms bs).branches[j]? = some (term t) := by
  induction j generalizing bs with
  | zero => cases bs <;> simp [Methods.atTag] at hit; obtain ⟨_,_,rfl⟩ := hit; rfl
  | succ j ih => cases bs with
    | nil => cases hit
    | cons => exact ih hit
-- A proof-only interpretation of each additive context. No runtime owner table.
def Fork (l m : Row) : Prop :=
  ∃ u v, Mask u l ∧ Mask v m ∧
    ∀ {s : Param.Sig} {b : Book} {g σ r}, Stock s b g σ r (plus u v) (both l m) →
      (∀ i, l i = true → m i = true → ∃ x, r[i]? = some (some x) ∧ x.mode = reuse) ∧
      ∀ f, (Conserve.due f (plus u v) r).Perm (Conserve.due f u r ++ Conserve.due f v r)

theorem fork {l m u v} (p : Mask u l) (q : Mask v m) : Fork l m :=
  ⟨u,v,p,q,fun st => Conserve.siblings p q st⟩


-- The same local theorem is instantiated at every paid subterm, even
-- under a lambda and in the unchosen alternatives. These are propositions.
section
variable (P : Tree → Prop)
mutual
def Rules : Tree → Prop
  | .var _ | .imm => True
  | .fn _ _ _ _ t => P t ∧ Rules t
  | .pair _ _ xs | .node _ _ _ xs => ArgRules xs
  | .call f xs => Fork f.reads xs.reads ∧ (P f ∧ Rules f) ∧ ArgRules xs
  | .split _ _ x t => Fork x.reads (bind t.reads 2) ∧ (P x ∧ Rules x) ∧ P t ∧ Rules t
  | .dispatch _ x bs => Fork x.reads bs.reads ∧ (P x ∧ Rules x) ∧ ArmRules bs
def ArgRules : Trees → Prop
  | .nil => True
  | .cons x xs => Fork x.reads xs.reads ∧ (P x ∧ Rules x) ∧ ArgRules xs
def ArmRules : Methods → Prop
  | .nil => True
  | .cons _ _ x xs => (P x ∧ Rules x) ∧ ArmRules xs
end

theorem recursive {d g t tr u} (p : Paid d g t tr u)
    (each : ∀ {g t x u}, Paid d g t x u → P x) : Rules P tr := by
  induction p using Paid.rec
    (motive_2 := fun _ _ _ es _ _ => ArgRules P es)
    (motive_3 := fun _ _ _ _ bs _ _ => ArmRules P bs) with
  | var | imm | nil | empty => trivial
  | lam x _ _ ih => exact ⟨each x,ih⟩
  | pack _ _ ih | intro _ _ _ ih | skip _ _ ih => exact ih
  | app _ _ x xs l r => exact ⟨fork x.tracks xs.tracks,⟨each x,l⟩,r⟩
  | split _ _ x t _ _ l r =>
    exact ⟨fork x.tracks (v := tail (tail _)) (fun i => t.tracks (i+2)),⟨each x,l⟩,each t,r⟩
  | elim _ _ _ x bs bill l r => exact ⟨fork x.tracks (bs.tracks bill),⟨each x,l⟩,r⟩
  | @keep _ _ _ u _ _ _ _ b on x xs l r =>
    refine ⟨fork (u := times b.weight u) ?_ xs.tracks,⟨each x,l⟩,r⟩
    intro i
    have z := weightMask b ((u i).get 1) _ (fun _ => x.tracks i)
    rw [on,Bool.true_and] at z
    exact z
  | cons _ x _ l r => exact ⟨⟨each x,l⟩,r⟩
end

-- Process boundaries backwards. A right can move to the previous return
-- exactly when the intermediate roots there do not require it.
def batches (u : Row) (ρ : ReadSub.Sub) : List Row → List Nat → List (List Nat)
  | [], ids => [ids]
  | m::ms, ids =>
    let retain := fun j => keeps (fixed u m) (ρ j)
    ids.filter retain :: batches u ρ ms (ids.filter fun j => !(retain j))

theorem partition (u ρ ms ids) : (batches u ρ ms ids).flatten.Perm ids := by
  induction ms generalizing ids with
  | nil => simp [batches]
  | cons m ms ih =>
    rw [batches,List.flatten_cons]
    exact (List.Perm.append_left _ (ih _)).trans (List.filter_append_perm _ _)

def schedule (p : Plan) (xs : ScopeCode) :=
  batches p.result.use (routes xs) p.rows.reverse (ReadSub.drops p.result (routes xs) (issued xs))

theorem once {xs vs a r rest store} (v : BindingRelease.Valid xs vs a r rest store) (p : Plan) :
    ((schedule p xs).flatten.map (locations vs)).Nodup := by
  unfold schedule
  exact ((partition _ _ _ _).map _).nodup_iff.mpr
    (v.distinct.sublist ((List.filter_sublist ..).map _))

-- Every later boundary is protected, including when an alias reappears.
theorem suffix {u ρ ms ids j k m} (atRow : ms[k]? = some m)
    (mem : j ∈ ((batches u ρ ms ids).drop (k+1)).flatten) :
    keeps (fixed u m) (ρ j) = false := by
  induction ms generalizing ids k with
  | nil => simp at atRow
  | cons x xs ih =>
    cases k with
    | zero =>
      simp at atRow
      subst x
      rw [batches,List.drop_succ_cons] at mem
      have h := (partition ..).mem_iff.mp mem
      simpa using (List.mem_filter.mp h).2
    | succ k =>
      rw [batches,List.drop_succ_cons] at mem
      exact ih atRow mem


open Arena.OriginDrop
variable {a z : History} {r o : Rho} {i : Nat} {m n : Row} {h w : World}
  {xs ys : Stack} {v : Value} {tr : Tree}

-- A compositional semantics for the roots visible at a logical return.
-- z can extend the history at which a subtree returned.
def Boundary (len : Nat) (z : History) (r : Rho) (m : Row) (xs : Stack) :=
  ∀ i, i < len → ReadSub.Env ⟨z,i⟩ r m → ReadSub.Slots ⟨z,i⟩ xs
variable {len : Nat}

theorem Boundary.join (l : Boundary len z r m xs) (q : Boundary len z r n ys) :
    Boundary len z r (both m n) (xs ++ ys) := by
  intro j lt e s mem
  exact (List.mem_append.mp mem).elim (l j lt e.left s) (q j lt e.right s)

theorem pending (m : Row) : Boundary len z r m (Lifetime.inputs m r) := by
  intro j _ e s mem
  obtain ⟨o,hit,eq⟩ := List.mem_filterMap.mp mem
  change o = some s at eq
  subst o
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨use,src⟩ := Yuta.Memory.selected get
  exact ReadSub.full (use ▸ e k s src : ReadSub.safe ⟨z,j⟩ true s.val)

theorem returned {sh} (ev : Eval sh h r tr w o v) (fit : ReadSub.Fits ⟨z,0⟩ w)
    (lt : len ≤ h.length) : Boundary len z r ((term tr).result.ask true) [ret v] := by
  rw [project]
  intro i old e s mem
  obtain rfl := List.mem_singleton.mp mem
  exact ReadSub.full ((ReadSub.semantics ev).2.2 ⟨z,i⟩ fit (Nat.lt_of_lt_of_le old lt) true e)

theorem arguments {ts vs} (ev : ReadSub.Many h r ts w o vs) (fit : ReadSub.Fits ⟨z,0⟩ w)
    (lt : len ≤ h.length) : Boundary len z r ((args ts).result.ask true) (vs.map ret) := by
  rw [projectArgs]
  intro i old e s mem
  obtain ⟨x,inV,rfl⟩ := List.mem_map.mp mem
  exact ev.2.2 ⟨z,i⟩ fit (Nat.lt_of_lt_of_le old lt) e x inV

theorem Boundary.frame (q : Boundary len z o m xs) (f : ReadSub.Frame r o) :
    Boundary len z r m xs := fun i old e => q i old (f.env e)

theorem Boundary.capture {caps} (q : Boundary len z o m xs) (g : Gather n r caps o) :
    Boundary len z r (both m n) (xs ++ caps.filterMap id) := by
  apply (q.frame (ReadSub.retained g)).join
  intro i _ e
  exact ((ReadSub.gather g).1 e).filter

theorem Boundary.split {sh b c fields parts j x}
    (ev : Eval sh h r x w o (.ptr j)) (get : w[j]? = some (.pair b c fields))
    (ex : Expand [b,c] fields parts) (fit : ReadSub.Fits ⟨z,0⟩ w) (lt : len ≤ h.length)
    (q : Boundary len z (parts.reverse ++ o) m xs) :
    Boundary len z r (both ((term x).result.ask true) (bind m 2)) xs := by
  rw [project]
  intro i old e
  have E := ReadSub.semantics ev
  have clean := ReadSub.full (E.2.2 ⟨z,i⟩ fit (Nat.lt_of_lt_of_le old lt) true e.left)
  have good := ReadSub.expand ex (ReadSub.fields (d := ⟨z,i⟩) fit get (.inl clean))
  exact q i old (ReadSub.pairEnv ex.sizes.1 good (E.2.1.env e.right))

theorem pullRow {path} (pre : a <+: z) (ord : Ordered a)
    (low : Arena.Below (Lifetime.inputs tr.reads r) a.length)
    (cov : ReadSub.Covers a r i path) (free : keeps (fixed tr.reads m) path = false) :
    ReadSub.Env ⟨z,i⟩ (selectEnv tr.reads r) m := by
  intro j s get
  obtain ⟨used,hit⟩ := Yuta.Memory.selected get
  by_cases no : ReadSub.clean ⟨z,i⟩ s.val
  · exact .inl no
  have mem : s ∈ Lifetime.inputs tr.reads r :=
    List.mem_filterMap.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨_,get⟩,rfl⟩
  have b : Arena.Below [⟨linear,s.val⟩] a.length := fun k h =>
    low k (List.mem_map.mpr ⟨s,mem,by simpa [vals,eq_comm] using h⟩)
  have f := List.any_eq_false.mp free
  rcases cov j s hit (ReadSub.shrink pre ord b (Classical.byContradiction no)) with h|⟨h,e⟩
  · have fail := f _ h
    simp [fixed,used] at fail
  · exact .inr ⟨Bool.eq_false_iff.mpr (f _ h),e⟩


variable {sc : ScopeCode} {vs : List Value} {rest : Stack} {store initial : Store}
  {H : Owner.Memory} {L : Owner.Tickets} {code : List Op} {k : Nat}

def batch (p : Plan) (sc : ScopeCode) (k : Nat) := ((schedule p sc)[k]?).getD []

theorem batchSub (ls : List (List Nat)) (j : Nat) :
    List.Sublist ((ls[j]?).getD []) (ls.drop j).flatten := by
  induction ls generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j => exact ih j

-- A non-final batch, with k counting from the exit. Requires the machine
-- to expose the logical roots, not an arbitrary stack of stale locals.
theorem release (bs : Blocks)
    (prior : BindingRelease.Valid sc vs a r rest initial)
    (pre : a <+: z) (ord : Ordered a)
    (low : Arena.Below (Lifetime.inputs tr.reads r) a.length)
    (row : (term tr).rows.reverse[k]? = some m)
    (cut : Boundary a.length z (selectEnv tr.reads r) m xs)
    (sound : Sound ⟨z,xs ++ rest,code⟩ store) (track : Owner.Tracks store H L)
    (live : ∀ j ∈ batch (term tr) sc (k+1), Has store (locations vs j)) :
    let ids := (batch (term tr) sc (k+1)).map (locations vs)
    let c : Config := ⟨z,xs ++ rest,code⟩
    Sound c (ids.foldl Live.release store) ∧
    Owner.Tracks (ids.foldl Live.release store) (Uniqueness.returnCells ids H)
      (Uniqueness.returnRights ids L) ∧
    ∀ i ∈ ids, ∀ d, Trace bs c d → ¬Visible d i := by
  intro ids c
  have sub : List.Sublist (batch (term tr) sc (k+1)) ((schedule (term tr) sc).drop (k+1)).flatten :=
    batchSub _ _
  have subdrop (ls : List (List Nat)) (j : Nat) : List.Sublist (ls.drop j).flatten ls.flatten := by
    conv => rhs; rw [← List.take_append_drop j ls,List.flatten_append]
    exact List.sublist_append_right ..
  have all := sub.trans (subdrop _ _)
  apply Uniqueness.freeRegion sound track ((once prior _).sublist (all.map _))
  · intro i h
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp h
    exact live j mem
  intro i h
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp h
  have h₁ := (partition ..).mem_iff.mp (all.subset mem)
  have h₂ := (List.mem_filter.mp h₁).1
  obtain ⟨_,born,below⟩ := prior.live j h₂
  have free := suffix row (sub.subset mem)
  rw [project,ReadSub.usage] at free
  have env := pullRow pre ord low born.origin.2 free
  change ¬Flow.ReadsAt z (xs ++ rest) _
  rw [Lifetime.readsAppend]
  rintro (read|read)
  · obtain ⟨s,hS,one⟩ := Lifetime.root read
    exact cut _ born.origin.1 env s hS
      (ReadSub.redirect (d := ⟨z,locations vs j⟩) (fun j h => .root (by simpa [vals] using h)) one)
  · exact before ord below (ReadSub.shrink pre ord prior.older read)

-- A local scope can instantiate its own binder routes. The theorem
-- only uses numbers issued there, never a caller-supplied list of IDs.
def Local (sig : Param.Sig) (t : Tree) : Prop :=
  (∃ g e u, Paid (Param.flat sig) g e t u ∧ Mask u (term t).result.use) ∧
  (∀ {sc vs a r rest store}, BindingRelease.Valid sc vs a r rest store →
    ((schedule (term t) sc).flatten.map (locations vs)).Nodup) ∧
  (∀ sc j, j ∈ (schedule (term t) sc).flatten ↔
    j ∈ issued sc ∧ keeps (ReadSub.need t) (routes sc j) = false) ∧
  ∀ sc j k m, (term t).rows.reverse[k]? = some m →
    j ∈ ((schedule (term t) sc).drop (k+1)).flatten →
    keeps (fixed t.reads m) (routes sc j) = false

theorem localOK {s g t u} (p : Paid (Param.flat s) g t tr u) : Local s tr := by
  refine ⟨⟨_,_,_,p,by rw [project,ReadSub.usage]; exact p.tracks⟩,
    fun v => once v _,?_,?_⟩
  · intro sc j
    unfold schedule
    rw [(partition ..).mem_iff,ReadSub.drops,List.mem_filter,project]
    simp
  · intro sc j k m row mem
    have f := suffix row mem
    rwa [project,ReadSub.usage] at f

def All (s : Param.Sig) (t : Tree) := Local s t ∧ Rules (Local s) t

theorem allPaid {s g t u} (p : Paid (Param.flat s) g t tr u) : All s tr :=
  ⟨localOK p,recursive _ p (fun h => localOK h)⟩

abbrev backend := Fused.Algebra.machine.product alg
abbrev target := Fused.runtime backend
abbrev Code := Fused.Code backend
structure Output where
  frag : Frag
  plan : Plan

def emit {s g t} (c : Code s g t) : Output :=
  let q : Frag × Plan := c.gen id
  ⟨q.1,q.2⟩

def erase {s g t} (c : Code s g t) : ReadSub.Code s g t where
  gen r := ((c.gen r).1, (c.gen r).2.result)
  correct := by
    intro r h t maps tree
    rw [Fused.Algebra.product_eval,← c.correct maps tree,Fused.Algebra.product_eval,project]

theorem emitted {s g t u} (c : Code s g t) (p : Paid (Param.flat s) g t tr u) :
    emit c = ⟨tr.lower,term tr⟩ := by
  rw [emit,← c.atId p.tree,Fused.Algebra.product_eval,Fused.Algebra.lower]

-- Exit-only lowering, with the very same batches, in reverse boundary order.
def execute (q : Output) (sc : ScopeCode) (r : Rho) (bs : Blocks) (rest : Stack) :=
  StockRoute.staticPlan ⟨q.frag,q.plan.result⟩ r bs rest (BindingRelease.rights sc)
    (schedule q.plan sc).flatten

theorem checked {D : Fams} {g t u σ b bs} {c : Code D.sig g t}
    (ok : StockRoute.Ready (D := D) (erase c) u tr σ b r a bs rest store H L)
    (prior : BindingRelease.Valid sc vs a r rest store) :
    All D.sig tr ∧ StockRoute.Safe (execute (emit c) sc r bs rest) (locations vs)
      D.sig (UK3.run σ t) store rest := by
  refine ⟨allPaid ok.paid,StockRoute.staticOK ok (once prior (emit c).plan) ?_⟩
  intro j mem
  exact prior.live j (List.mem_filter.mp ((partition ..).mem_iff.mp mem)).1


open Param
open ReadSub (Funded)
variable {D : Fams} {S : Scope}
def compile {D : Fams} {S : Scope} (tab : Tabled D) (n : Known D S)
    (env : WalkWith.Bindings (Fused.Code backend) D.sig S) (t a : Expr) : Option Output :=
  match Fused.check (src := target) tab n env t a with
  | .no _ => none
  | .yes o => some (emit o.term)
def visit {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (body result : Expr) : List Binder → Option Output
  | [] => compile tab ctx.known ctx.env body result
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
  ∃ u tr, ∃ c : Code D.sig S.ctx (S.at_ body),
    Spends (flat D.sig) S.ctx (S.at_ body) u ∧
    Paid (flat D.sig) S.ctx (S.at_ body) tr u ∧ All D.sig tr ∧ emit c = q

theorem certified {tab : Tabled D} {ctx : Fused.Context target D S} {t a q}
    (f : Funded D S) (hit : compile tab ctx.known ctx.env t a = some q) :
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
    exact ⟨o.checked.typed,u,tr,o.term,sp,paid,allPaid paid,rfl⟩
theorem visitOK {D S} {tab : Tabled D} {ctx : Fused.Context target D S} {t a q bs}
    (f : Funded D S) (hit : visit tab ctx t a bs = some q) :
    Certified D (ReadSub.under S bs) t a q := by
  induction bs generalizing S with
  | nil => exact certified (ctx := ctx) (tab := tab) f hit
  | cons b bs ih =>
    rw [visit] at hit
    dsimp only at hit
    split at hit
    · contradiction
    · rename_i ty _ _ _ _
      split at hit
      · rw [ReadSub.under,← ty.eq]
        exact ih (f.bind tab _) hit
      · contradiction

theorem buildOK {d bs t a q} (hit : build d bs t a = some q) :
    Certified d.fams (ReadSub.under (scope d.module.items)
      (bs.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩))
      (d.writeAt bs.length t) (d.writeAt bs.length a) q := by
  unfold build at hit
  split at hit
  · obtain ⟨F,bd⟩ := d.module.built.bounds d.log.tabled.table.2
    exact visitOK ⟨F,bd.toPays,bd.budget⟩ hit
  · contradiction

-- Public batch operation on a concrete sparse store. No world, mask or
-- coverage proof is passed to the allocator.
def runBatch (p : Plan) (sc : ScopeCode) (vs : List Value) (k : Nat) (s : Store) :=
  ReadSub.execute (batch p sc k) (locations vs) s

theorem runBatchOK {s g t u} {c : Code s g t} (p : Paid (flat s) g t tr u)
    (prior : BindingRelease.Valid sc vs a r rest initial)
    (pre : a <+: z) (ord : Ordered a)
    (low : Arena.Below (Lifetime.inputs tr.reads r) a.length)
    (row : (emit c).plan.rows.reverse[k]? = some m)
    (cut : Boundary a.length z (selectEnv tr.reads r) m xs)
    (sound : Sound ⟨z,xs ++ rest,code⟩ store) (track : Owner.Tracks store H L)
    (live : ∀ j ∈ batch (emit c).plan sc (k+1), Has store (locations vs j)) :
    let post := runBatch (emit c).plan sc vs (k+1) store
    let ids := (batch (emit c).plan sc (k+1)).map (locations vs)
    Sound ⟨z,xs ++ rest,code⟩ post ∧
    Owner.Tracks post (Uniqueness.returnCells ids H) (Uniqueness.returnRights ids L) ∧
    ∀ i ∈ ids, ¬Has post i := by
  rw [emitted c p] at row live ⊢
  intro post ids
  obtain ⟨safe,own,_⟩ := release [] prior pre ord low row cut sound track live
  refine ⟨safe,own,?_⟩
  intro i mem hit
  obtain ⟨q,eq⟩ := (own.2 i).mp hit
  rw [BindingRelease.cancelled,ite_eq_left mem] at eq
  contradiction

theorem exactIDs (q sc r bs rest) :
    (execute q sc r bs rest).ids = (schedule q.plan sc).flatten := by
  change ReadSub.drops q.plan.result (routes sc) (schedule q.plan sc).flatten = _
  apply List.filter_eq_self.mpr
  intro j mem
  exact (List.mem_filter.mp ((partition ..).mem_iff.mp mem)).2

#print axioms allPaid
#print axioms buildOK
#print axioms runBatchOK
#print axioms checked
#print axioms exactIDs
#print axioms selected
end RecursiveRelease
