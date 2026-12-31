import RecursiveRelease

namespace ForwardRelease
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open ReadSub (Need both bind keeps fixed)
open BindingRelease (issued locations ScopeCode)
open ContextRelease (routes)
abbrev Row := ReadSub.Mask


-- The test includes the continuation's pending inputs and saved results.
-- The accumulator counts consecutive clear boundaries since the last hit.
abbrev Test := Row → Bool
abbrev Pass := Test → Nat → Nat
def tick (busy : Bool) (k : Nat) := if busy then 0 else k+1
def idle : Pass := fun _ k => k
def seqP (p q : Pass) : Pass := fun test k => q test (p test k)
def underRow (f : Row → Row) (p : Pass) : Pass := fun test => p (test ∘ f)

structure Out where
  result : Need
  pass : Pass

def finish (x : Out) : Pass :=
  fun test k => tick (test (x.result.ask true)) (x.pass test k)
def protect (x : Out) (later : Row) :=
  underRow (fun m => both m later) (finish x)
def serial (x y : Out) :=
  seqP (protect x y.result.use) (protect y (x.result.ask true))
def splitP (x t : Out) :=
  seqP (protect x (bind t.result.use 2))
    (underRow (fun m => both (x.result.ask true) (bind m 2)) (finish t))

def alg : Fused.Algebra where
  Term := Out
  Args := Out
  Arms := Row
  Result := Out
  var j := ⟨ReadSub.alg.var j,idle⟩
  imm := ⟨ReadSub.alg.imm,idle⟩
  fn k m src t := ⟨ReadSub.alg.fn k m src t.result,idle⟩
  call f xs := ⟨ReadSub.alg.call f.result xs.result,serial xs f⟩
  pair b c xs := ⟨ReadSub.alg.pair b c xs.result,finish xs⟩
  node k j ms xs := ⟨ReadSub.alg.node k j ms xs.result,finish xs⟩
  split b c x t := ⟨ReadSub.alg.split b c x.result t.result,splitP x t⟩
  dispatch k x bs := ⟨ReadSub.alg.dispatch k x.result bs,protect x bs⟩
  nil := ⟨ReadSub.alg.nil,idle⟩
  cons x xs := ⟨ReadSub.alg.cons x.result xs.result,serial xs x⟩
  empty := ReadSub.zero
  branch ms bits x xs := ReadSub.alg.branch ms bits x.result xs
  finish := id

-- The only operands of a release are the logical boundary and the binder.
-- No list of instructions is needed by the consumer.
def position (o : Out) (path : ReadSub.Route) : Nat :=
  o.pass (fun m => keeps (fixed o.result.use m) path) 0

def send {α : Type} (o : Out) (sc : ScopeCode) (write : Nat → Nat → α → α)
    (init : α) : α :=
  let ρ := routes sc
  (issued sc).foldl (fun st j =>
    if keeps o.result (ρ j) then st else write (position o (ρ j)) j st) init

def runAt (o : Out) (sc : ScopeCode) (vs : List Value) (k : Nat) (st : Store) :=
  send o sc (fun atK j s => if atK = k then Live.release s (locations vs j) else s) st

-- The old lists are used only in the specification.
noncomputable def fold (ms : List Row) : Pass :=
  fun test k => ms.foldl (fun n m => tick (test m) n) k
noncomputable def spec (p : RecursiveRelease.Plan) : Out := ⟨p.result,fold p.rows⟩

theorem cat (ms ns) : fold (ms ++ ns) = seqP (fold ms) (fold ns) := by
  funext test k
  simp [fold,seqP,List.foldl_append]

theorem mapped (f : Row → Row) (ms) :
    fold (ms.map f) = underRow f (fold ms) := by
  funext test k
  simp [fold,underRow,List.foldl_map]

theorem endRow (p : RecursiveRelease.Plan) : fold p.all = finish (spec p) := by
  funext test k
  simp [RecursiveRelease.Plan.all,fold,finish,spec,List.foldl_append]

theorem saved (p : RecursiveRelease.Plan) (m) : fold (RecursiveRelease.protect p m) = protect (spec p) m := by
  rw [RecursiveRelease.protect,mapped,endRow]; rfl
theorem serialEq (p q : RecursiveRelease.Plan) : fold (RecursiveRelease.serial p q) = serial (spec p) (spec q) := by
  rw [RecursiveRelease.serial,cat,saved,saved]; rfl
theorem splitEq (p q : RecursiveRelease.Plan) : fold (RecursiveRelease.splitRows p q) = splitP (spec p) (spec q) := by
  rw [RecursiveRelease.splitRows,cat,saved,mapped,endRow]; rfl

noncomputable abbrev term (t : Tree) : Out := alg.eval t
noncomputable abbrev args (t : Trees) : Out := alg.args t
noncomputable abbrev arms (t : Methods) : Row := alg.arms t

mutual
theorem fusion (t : Tree) : term t = spec (RecursiveRelease.term t) := by
  cases t with
  | var | imm => rfl
  | fn k m a e t =>
    change alg.fn k m (fun _ => (a,e)) (term t) = _
    rw [fusion t]; rfl
  | call f xs =>
    change alg.call (term f) (args xs) = _
    rw [fusion f,fusionArgs xs]
    exact congrArg (Out.mk _) (serialEq (RecursiveRelease.args xs) (RecursiveRelease.term f)).symm
  | pair b c xs =>
    change alg.pair b c (args xs) = _
    rw [fusionArgs xs]
    exact congrArg (Out.mk _) (endRow (RecursiveRelease.args xs)).symm
  | node k j ms xs =>
    change alg.node k j ms (args xs) = _
    rw [fusionArgs xs]
    exact congrArg (Out.mk _) (endRow (RecursiveRelease.args xs)).symm
  | split b c x t =>
    change alg.split b c (term x) (term t) = _
    rw [fusion x,fusion t]
    exact congrArg (Out.mk _) (splitEq (RecursiveRelease.term x) (RecursiveRelease.term t)).symm
  | dispatch k x bs =>
    change alg.dispatch k (term x) (arms bs) = _
    rw [fusion x,fusionArms bs]
    exact congrArg (Out.mk _) (saved (RecursiveRelease.term x) (RecursiveRelease.arms bs).uses).symm
theorem fusionArgs (xs : Trees) : args xs = spec (RecursiveRelease.args xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change alg.cons (term x) (args xs) = _
    rw [fusion x,fusionArgs xs]
    exact congrArg (Out.mk _) (serialEq (RecursiveRelease.args xs) (RecursiveRelease.term x)).symm
theorem fusionArms (bs : Methods) : arms bs = (RecursiveRelease.arms bs).uses := by
  cases bs with
  | nil => rfl
  | cons ms bits x xs =>
    change alg.branch ms bits (term x) (arms xs) = _
    rw [fusion x,fusionArms xs]; rfl
end


-- A proof-only description from the exit. The implementation uses tick
-- in evaluation order, without constructing either orientation of the list.
noncomputable def distance (test : Test) : List Row → Nat
  | [] => 0
  | x::xs => tick (test x) (distance test xs)

theorem distanceEq (test ms) : distance test ms = fold ms.reverse test 0 := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    rw [distance,ih]
    simp [fold,List.foldl_append]

def busy (u : Row) (ρ : ReadSub.Sub) (j : Nat) : Test :=
  fun m => keeps (fixed u m) (ρ j)

theorem locate (u ρ ms ids k) :
    ((RecursiveRelease.batches u ρ ms ids)[k]?).getD [] =
      ids.filter (fun j => distance (busy u ρ j) ms == k) := by
  induction ms generalizing ids k with
  | nil => cases k <;> simp [RecursiveRelease.batches,distance]
           exact (List.filter_eq_self.mpr (by simp)).symm
  | cons m ms ih =>
    cases k with
    | zero =>
      rw [RecursiveRelease.batches,List.getElem?_cons_zero]
      change List.filter _ ids = _
      apply congrArg (fun f => List.filter f ids)
      funext j
      rw [distance]
      unfold busy
      cases keeps (fixed u m) (ρ j) <;> simp [tick]
    | succ k =>
      rw [RecursiveRelease.batches,List.getElem?_cons_succ,ih,List.filter_filter]
      apply congrArg (fun f => List.filter f ids)
      funext j
      rw [distance]
      cases h : busy u ρ j m <;> simp [tick,busy] at h ⊢ <;> simp [h]

theorem slotEq (p : RecursiveRelease.Plan) (sc k) :
    RecursiveRelease.batch p sc k =
    (ReadSub.drops p.result (routes sc) (issued sc)).filter
      (fun j => position (spec p) (routes sc j) == k) := by
  unfold RecursiveRelease.batch RecursiveRelease.schedule
  rw [locate]
  simp only [distanceEq,List.reverse_reverse]
  rfl

theorem sendEq {α : Type} (o : Out) (sc : ScopeCode) (write : Nat → Nat → α → α)
    (init : α) :
    send o sc write init =
      (ReadSub.drops o.result (routes sc) (issued sc)).foldl
        (fun st j => write (position o (routes sc j)) j st) init := by
  unfold send ReadSub.drops
  dsimp only
  generalize issued sc = ids
  induction ids generalizing init with
  | nil => rfl
  | cons j ids ih =>
    cases h : keeps o.result (routes sc j) <;> simp [h,ih]

theorem atEq (p : RecursiveRelease.Plan) (sc vs k st) :
    runAt (spec p) sc vs k st = RecursiveRelease.runBatch p sc vs k st := by
  rw [runAt,sendEq,RecursiveRelease.runBatch,slotEq,ReadSub.execute,List.foldl_map]
  change List.foldl _ st (ReadSub.drops p.result (routes sc) (issued sc)) = _
  generalize ReadSub.drops p.result (routes sc) (issued sc) = ids
  induction ids generalizing st with
  | nil => rfl
  | cons j ids ih =>
    by_cases h : position (spec p) (routes sc j) = k <;> simp [h,ih]


-- An enclosing continuation may additionally retain a direct alias or a
-- field. Decide on the same route as the result, before emitting anything.
def sendWith {α : Type} (o : Out) (later : Need) (sc : ScopeCode)
    (write : Nat → Nat → α → α) (init : α) :=
  send o sc (fun k j st =>
    if keeps later (routes sc j) then st else write k j st) init

theorem together (a b : Need) (path : ReadSub.Route) :
    keeps (ReadSub.join a b) path = (keeps a path || keeps b path) := by
  induction path with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,c⟩ := x
    unfold keeps ReadSub.query at *
    cases c <;> simp only [List.any_cons,ReadSub.join,ReadSub.fixed,both] <;> grind

theorem sendWithEq {α : Type} (o : Out) (later : Need) (sc : ScopeCode)
    (write : Nat → Nat → α → α) (init : α) :
    sendWith o later sc write init =
      (ReadSub.drops (ReadSub.join o.result later) (routes sc) (issued sc)).foldl
        (fun st j => write (position o (routes sc j)) j st) init := by
  unfold sendWith send ReadSub.drops
  dsimp only
  generalize issued sc = ids
  induction ids generalizing init with
  | nil => rfl
  | cons j ids ih =>
    cases h : keeps o.result (routes sc j) <;> cases f : keeps later (routes sc j) <;>
      simp [together,h,f,ih]

variable {tr : Tree} {sc : ScopeCode} {vs : List Value} {a z : History}
  {r : Rho} {rest xs : Stack} {store initial : Store} {H : Owner.Memory}
  {L : Owner.Tickets} {code : List Op} {k : Nat} {m : Row}

theorem project (t : Tree) : (term t).result = ReadSub.need t := by
  rw [fusion]; exact RecursiveRelease.project t

def Local (s : Param.Sig) (t : Tree) :=
  RecursiveRelease.Local s t ∧ (term t).result = ReadSub.need t ∧
  ∀ sc vs k st, runAt (term t) sc vs k st =
    RecursiveRelease.runBatch (RecursiveRelease.term t) sc vs k st

def All (s : Param.Sig) (t : Tree) := Local s t ∧ RecursiveRelease.Rules (Local s) t

theorem localOK {s g e u} (p : Paid (Param.flat s) g e tr u) : Local s tr :=
  ⟨RecursiveRelease.localOK p,project tr,fun sc vs k st => by rw [fusion,atEq]⟩

theorem allPaid {s g e u} (p : Paid (Param.flat s) g e tr u) : All s tr :=
  ⟨localOK p,RecursiveRelease.recursive _ p (fun h => localOK h)⟩


abbrev backend := Fused.Algebra.machine.product alg
abbrev target := Fused.runtime backend
abbrev Code := Fused.Code backend
structure Output where
  frag : Frag
  out : Out

def emit {s g t} (c : Code s g t) : Output :=
  let q : Frag × Out := c.gen id
  ⟨q.1,q.2⟩

def erase {s g t} (c : Code s g t) : ReadSub.Code s g t where
  gen r := ((c.gen r).1, (c.gen r).2.result)
  correct := by
    intro r h t maps tree
    rw [Fused.Algebra.product_eval,← c.correct maps tree,Fused.Algebra.product_eval,project]

theorem emitted {s g t u} (c : Code s g t) (p : Paid (Param.flat s) g t tr u) :
    emit c = ⟨tr.lower,term tr⟩ := by
  rw [emit,← c.atId p.tree,Fused.Algebra.product_eval,Fused.Algebra.lower]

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

theorem runAtOK {s g t u} {c : Code s g t} (p : Paid (flat s) g t tr u)
    (prior : BindingRelease.Valid sc vs a r rest initial)
    (pre : a <+: z) (ord : Ordered a)
    (low : Arena.Below (Lifetime.inputs tr.reads r) a.length)
    (row : (RecursiveRelease.term tr).rows.reverse[k]? = some m)
    (cut : RecursiveRelease.Boundary a.length z (selectEnv tr.reads r) m xs)
    (sound : Sound ⟨z,xs ++ rest,code⟩ store) (track : Owner.Tracks store H L)
    (live : ∀ j ∈ RecursiveRelease.batch (RecursiveRelease.term tr) sc (k+1), Has store (locations vs j)) :
    let post := runAt (emit c).out sc vs (k+1) store
    let ids := (RecursiveRelease.batch (RecursiveRelease.term tr) sc (k+1)).map (locations vs)
    Sound ⟨z,xs ++ rest,code⟩ post ∧
    Owner.Tracks post (Uniqueness.returnCells ids H) (Uniqueness.returnRights ids L) ∧
    ∀ i ∈ ids, ¬Has post i := by
  rw [emitted c p]
  simp only [fusion,atEq]
  obtain ⟨safe,own,_⟩ := RecursiveRelease.release [] prior pre ord low row cut sound track live
  refine ⟨safe,own,?_⟩
  intro i mem hit
  obtain ⟨q,eq⟩ := (own.2 i).mp hit
  rw [BindingRelease.cancelled,ite_eq_left mem] at eq
  contradiction


-- Forgetting the sites gives the existing certified exit operation.
theorem exitEq (o : Out) (sc vs st) :
    send o sc (fun _ j s => Live.release s (locations vs j)) st =
    ReadSub.execute (ReadSub.drops o.result (routes sc) (issued sc)) (locations vs) st := by
  rw [sendEq,ReadSub.execute,List.foldl_map]

theorem checked {D : Fams} {g t u σ b bs} {c : Code D.sig g t}
    (ok : StockRoute.Ready (D := D) (erase c) u tr σ b r a bs rest store H L)
    (prior : BindingRelease.Valid sc vs a r rest store) :
    All D.sig tr ∧
    StockRoute.Safe (BindingRelease.generate ⟨(emit c).frag,(emit c).out.result⟩ sc r bs rest)
      (locations vs) D.sig (UK3.run σ t) store rest :=
  ⟨allPaid ok.paid,StockRoute.staticOK ok prior.distinct prior.live⟩

-- Observe only binder IDs in a proof. No list is used by the allocator.
noncomputable def emittedIDs (o : Out) (later : Need) (sc : ScopeCode) :=
  sendWith o later sc (fun _ j (ids : List Nat) => ids ++ [j]) []

theorem idsEq (o later sc) :
    emittedIDs o later sc =
    ReadSub.drops (ReadSub.join o.result later) (routes sc) (issued sc) := by
  rw [emittedIDs,sendWithEq]
  suffices ∀ (l acc : List Nat), l.foldl (fun ids j => ids ++ [j]) acc = acc ++ l by
    exact this _ []
  intro l
  induction l with
  | nil => simp
  | cons j l ih => intro acc; simp [ih]

theorem once (o later) (prior : BindingRelease.Valid sc vs a r rest store) :
    ((emittedIDs o later sc).map (locations vs)).Nodup := by
  rw [idsEq]
  exact prior.distinct.sublist ((List.filter_sublist ..).map _)

theorem consume (o later sc j) :
    j ∈ emittedIDs o later sc ↔
      j ∈ issued sc ∧ keeps o.result (routes sc j) = false ∧
        keeps later (routes sc j) = false := by
  rw [idsEq,ReadSub.drops,List.mem_filter,together]
  simp

#print axioms consume
#print axioms once
#print axioms allPaid
#print axioms buildOK
#print axioms runAtOK
#print axioms checked
#print axioms sendWithEq
#print axioms exitEq
end ForwardRelease
