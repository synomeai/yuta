import UnifiedRelease

namespace StaticRelease
open UK2 OneContext Param Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open Arena.OriginDrop UnifiedRelease

-- A direct opening has a fixed execution point: load, open, then continuation.
-- No origin is propagated through calls or through a choice of branches.
inductive Head where
  | variableAt (j : Nat)
  | opens (j : Nat)
  | other
  deriving Repr, DecidableEq

def Head.shift : Head → Head
  | .variableAt j => .variableAt (j+1)
  | .opens j => .opens (j+1)
  | .other => .other

def opening (a : PaidCode.After) (h : Head) : Head :=
  match a,h with
  | .freeTop,.variableAt j => .opens j
  | _,_ => .other

abbrev Mark (_ : Param.Sig) (_ : Ctx) (_ : Expr) := Head
def decide : WalkWith.Target Mark where
  variableCode j := .variableAt j
  weaken _ h := h.shift
  erasedHead _ _ := .other
  lambda _ _ := .other
  application := fun {s _ _ _ k m A B} _ _ f _ =>
    if m.live then .other else opening (LocalRelease.decideAfter s (.pi k m A B) .app) f
  pair _ _ _ := .other
  decompose := fun {s _ _ b c A B _ _} _ _ x _ =>
    opening (LocalRelease.decideAfter s (.sigma b c A B) (.split b c)) x
  node _ _ _ _ _ _ _ _ := .other
  -- Captures can precede a dispatch, so it is not a two-step opening.
  dispatch _ _ _ _ _ _ _ _ _ := .other

abbrev target := ReadSub.target.product decide
structure Compiled where
  body : ReadSub.Output
  head : Head

def compile {D : Fams} {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (t a : Expr) : Option Compiled :=
  match Fused.check (src := target) tab ctx.known ctx.env t a with
  | .no _ => none
  | .yes o => some ⟨ReadSub.emit o.term.1,o.term.2⟩

variable {D : Fams}
def visit {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (body result : Expr) : List Binder → Option Compiled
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

def build (d : Surface.Kernel) (params : List Binder) (body result : Expr) : Option Compiled :=
  if w : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built (List.all_eq_true.mp w)
    visit tab ctx (d.writeAt params.length body) (d.writeAt params.length result)
      (params.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩)
  else none

-- This function needs only compiler data. The two lists are binder indices.
structure Schedule where
  now : Option Nat
  later : List Nat
  deriving Repr, DecidableEq

def choose (h : Head) (ids : List Nat) : Schedule :=
  match h with
  | .opens j => if j ∈ ids then ⟨some j,ids.erase j⟩ else ⟨none,ids⟩
  | _ => ⟨none,ids⟩

def schedule (q : Compiled) (xs : BindingRelease.ScopeCode) :=
  choose q.head (ReadSub.drops q.body.rights (StockRoute.routes (BindingRelease.rights xs))
    (BindingRelease.issued xs))

theorem partition (h : Head) (ids : List Nat) :
    ((choose h ids).now.toList ++ (choose h ids).later).Perm ids := by
  cases h with
  | opens j =>
    by_cases hj : j ∈ ids
    · simpa [choose,hj] using (List.perm_cons_erase hj).symm
    · simp [choose,hj]
  | _ => simp [choose]

theorem exclusive {ids : List Nat} {loc : Nat → Nat} (h : Head)
    (nd : (ids.map loc).Nodup) :
    (((choose h ids).now.toList.map loc) ++ ((choose h ids).later.map loc)).Nodup := by
  rw [← List.map_append]
  exact ((partition h ids).map loc).nodup_iff.mpr nd

structure Plan where
  code : Program
  stack : Stack
  actions : Schedule

private def generate (q : Compiled) (xs : BindingRelease.ScopeCode) (r : Rho)
    (bs : Blocks) (rest : Stack) : Plan :=
  let p := BindingRelease.generate q.body xs r bs rest
  ⟨p.program,p.stack,choose q.head p.ids⟩

def close (ids : List Nat) (loc : Nat → Nat) (x : Arena.Frame Pop.Store) :=
  (ReadSub.execute ids loc x.store,x.stack)

def execute (bs : Blocks) (s : Schedule) (loc : Nat → Nat)
    (x : Arena.Frame Pop.Store) (fuel : Nat) := do
  match s.now with
  | none => return close s.later loc (← OriginDrop.run bs x fuel)
  | some j =>
    let n+2 := fuel | none
    let y ← Arena.dispatch sparse bs x
    let z ← Arena.dispatch sparse bs y
    let w ← OriginDrop.run bs {z with store := Live.release z.store (loc j)} n
    return close s.later loc w

def Plan.run (p : Plan) (vs : List Value) (store : Pop.Store) (fuel : Nat) :=
  execute p.code.blocks p.actions (BindingRelease.locations vs) ⟨store,p.stack,p.code.entry⟩ fuel


variable {x y z : Config} {bs : Blocks} {store : Pop.Store} {loc : Nat → Nat}
  {H : Owner.Memory} {L : Owner.Tickets} {ids : List Nat}

-- After the chosen point no collector or other cut runs. All reserved
-- tickets survive to the end, and the spent generation cannot reappear.
theorem tailSafe (tr : Trace bs x z) (done : z.code = [])
    (sound : Sound x store) (auth : Owner.Tracks store H L)
    (nd : (ids.map loc).Nodup) (live : ∀ i ∈ ids.map loc, Pop.Has store i)
    (dead : ∀ i ∈ ids.map loc, ¬Visible z i) :
    ∃ post N, Sound z post ∧ OwnedStore post ∧
      (∀ i ∈ ids.map loc, ¬Pop.Has post i) ∧
      (∀ i, i < store.next → ¬Pop.Has store i → ¬Pop.Has post i) ∧
      ∀ n ≥ N, (OriginDrop.run bs (Pop.frame store x) n).map (close ids loc) =
        some (post,z.stack) := by
  obtain ⟨t,h,l,N,last,own,keep,run⟩ := ReadSub.runAll tr sound auth done
  have held : ∀ i ∈ ids.map loc, Pop.Has t i := by
    intro i m
    rw [own.2,keep i (live i m)]
    exact (auth.2 i).mp (live i m)
  obtain ⟨safe,track,_⟩ := Uniqueness.freeRegion (bs := []) last own nd held dead
  refine ⟨_,N,safe,⟨_,_,track⟩,?_,?_,fun n ge => by rw [run n ge]; rfl⟩
  · intro i m hit
    obtain ⟨_,ticket⟩ := (track.2 i).mp hit
    rw [BindingRelease.cancelled,ite_eq_left m] at ticket
    contradiction
  · intro i old gone hit
    obtain ⟨gen,ticket⟩ := (track.2 i).mp hit
    rw [BindingRelease.cancelled] at ticket
    split at ticket
    · contradiction
    obtain ⟨u,h',l',K,_,own',same,_,run'⟩ := preserveTicket tr sound auth old done
    have eq := (run (max N K) (Nat.le_max_left ..)).symm.trans (run' _ (Nat.le_max_right ..))
    have eq' : t = u := congrArg Arena.Frame.store (Option.some.inj eq)
    subst u
    exact gone ((auth.2 i).mpr (same ▸ (own'.2 i).mp ((own.2 i).mpr ⟨gen,ticket⟩)))

def Opening (sig : Param.Sig) (y z : Config) (i : Nat) :=
  (¬Visible z i) ∨ ∃ op ops m rest, y.code = op::ops ∧ y.stack = ⟨m,.ptr i⟩::rest ∧ TypedSite sig y z op i

theorem Opening.safe {sig i} (p : Opening sig y z i) (r : Rule bs y z)
    (cov : Sound z store) : Sound z (Live.release store i) := by
  rcases p with no | p
  · exact (releaseIff cov).mpr no
  obtain ⟨_,_,_,_,code,stack,_,_,_,_,_,_,_,_,_,tidy,ty,maps,red,book,point,
    pre,free,law,valid,slots,bal⟩ := p
  exact (LocalRelease.safe tidy ty maps red book point r pre code stack free law valid slots bal cov).1

-- The only extra local obligation is at the selected opening.
def Audit (sig : Param.Sig) (s : Schedule) (loc : Nat → Nat) (bs : Blocks) (x : Config) :=
  ∀ j, s.now = some j → x.code ≠ [] ∧
    ∀ y, Rule bs x y → y.code ≠ [] ∧ ∀ w, Rule bs y w → Opening sig y w (loc j)


theorem advanceHeld (r : Rule bs x y) (ok : Sound x store) (own : OwnedStore store) :
    ∃ t, Arena.dispatch sparse bs (Pop.frame store x) = some (Pop.frame t y) ∧
      Sound y t ∧ OwnedStore t ∧ ∀ i, Pop.Has store i → Pop.Has t i := by
  obtain ⟨t,change,run,good⟩ := Live.advance r ok
  refine ⟨_,run,good,own.advance (exactGuard ok).sorted change,?_⟩
  rcases change with rfl|⟨row,rfl⟩
  · exact fun _ h => h
  intro i h
  obtain ⟨v,get⟩ := h
  have lt := (exactGuard ok).sorted.bound get
  exact ⟨v,by simp [push,Pop.get,Nat.ne_of_gt lt,get]⟩

theorem safe {sig : Param.Sig} {h : Head}
    (tr : Trace bs x z) (done : z.code = [])
    (sound : Sound x store) (auth : Owner.Tracks store H L)
    (nd : (ids.map loc).Nodup) (live : ∀ i ∈ ids.map loc, Pop.Has store i)
    (dead : ∀ i ∈ ids.map loc, ¬Visible z i)
    (audit : Audit sig (choose h ids) loc bs x) :
    ∃ post N, Sound z post ∧ OwnedStore post ∧
      (∀ i ∈ ids.map loc, ¬Pop.Has post i) ∧
      ∀ n ≥ N, execute bs (choose h ids) loc (Pop.frame store x) n =
        some (post,z.stack) := by
  have perm := (partition h ids).map loc
  generalize choose h ids = s at perm audit ⊢
  rcases s with ⟨_|j,js⟩
  · change (js.map loc).Perm _ at perm
    obtain ⟨post,N,good,own,gone,_,run⟩ := tailSafe (ids := js) tr done sound auth
      (perm.nodup_iff.mpr nd) (fun i m => live i (perm.mem_iff.mp m))
      (fun i m => dead i (perm.mem_iff.mp m))
    refine ⟨_,N,good,own,fun i m => gone i (perm.mem_iff.mpr m),?_⟩
    intro n ge
    have eq := run n ge
    unfold execute
    cases run' : OriginDrop.run bs (Pop.frame store x) n <;> simp [run'] at eq ⊢
    exact eq
  · change (loc j :: js.map loc).Perm _ at perm
    obtain ⟨notin,distinct⟩ := List.nodup_cons.mp (perm.nodup_iff.mpr nd)
    obtain ⟨ne,first⟩ := audit j rfl
    cases tr with
    | nil => contradiction
    | @cons _ y _ r tail =>
      obtain ⟨ne',second⟩ := first y r
      cases tail with
      | nil => contradiction
      | @cons _ w _ r' rest =>
        obtain ⟨u,step,ok,own,old⟩ := advanceHeld r sound ⟨H,L,auth⟩
        obtain ⟨v,step',ok',⟨h,l,own'⟩,old'⟩ := advanceHeld r' ok own
        have kept : ∀ i ∈ loc j :: js.map loc, Pop.Has v i :=
          fun i m => old' i (old i (live i (perm.mem_iff.mp m)))
        have hold := kept _ (.head _)
        have ord := (exactGuard ok').sorted
        have released := (second w r').safe r' ok'
        obtain ⟨_,_,_,track,_,_⟩ := Uniqueness.freeOne ord own' hold
        have stay : ∀ i ∈ js.map loc, Pop.Has (Live.release v (loc j)) i := by
          intro i m
          exact (hasAfter ord).mpr ⟨fun e => notin (e ▸ m),kept _ (.tail _ m)⟩
        obtain ⟨post,N,good,final,gone,missing,loop⟩ := tailSafe rest done released track
          distinct stay (fun i m => dead i (perm.mem_iff.mp (.tail _ m)))
        refine ⟨_,N+2,good,final,?_,?_⟩
        · intro i m
          rcases List.mem_cons.mp (perm.mem_iff.mpr m) with rfl|m
          · exact missing _ (ord.bound hold.choose_spec) (fun hit => ((hasAfter ord).mp hit).1 rfl)
          · exact gone i m
        · intro n ge
          obtain _|_|n := n
          · omega
          · omega
          have eq := loop n (by omega)
          simp [execute,step,step']
          cases hit : OriginDrop.run bs (Pop.frame (Live.release v (loc j)) w) n <;>
            simp [hit] at eq
          change (do let q ← OriginDrop.run bs (Pop.frame (Live.release v (loc j)) w) n
                     return close js loc q) = _
          simp [hit,eq]


open UK3 in
theorem certified {S : Scope} {tab : Tabled D} {ctx : Fused.Context target D S} {t a q}
    (f : ReadSub.Funded D S) (hit : compile tab ctx t a = some q) :
    ReadSub.Certified D S t a q.body := by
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
    exact ⟨o.checked.typed,u,tr,o.term.1,sp,paid,rfl⟩

open ReadSub
private theorem checked {u tree σ b r a bs rest store H L xs vs}
    (c : ReadSub.Code D.sig g t) (h : Head)
    (ok : StockRoute.Ready (D := D) c u tree σ b r a bs rest store H L)
    (prior : BindingRelease.Valid xs vs a r rest store)
    (audit : Audit D.sig (schedule ⟨ReadSub.emit c,h⟩ xs) (BindingRelease.locations vs)
      (generate ⟨ReadSub.emit c,h⟩ xs r bs rest).code.blocks (entry a tree r bs rest)) :
    let p := BindingRelease.generate (ReadSub.emit c) xs r bs rest
    ∃ b' v w z post N,
      UK3.Star (UK3.run σ t) w ∧ Points b' v w ∧
      Sound (resumed z v rest []) post ∧ OwnedStore post ∧
      (∀ i ∈ p.ids.map (BindingRelease.locations vs), ¬Pop.Has post i) ∧
      ∀ n ≥ N, (generate ⟨ReadSub.emit c,h⟩ xs r bs rest).run vs store n = some (post,ret v::rest) := by
  intro p
  let prog := StockRoute.program (ReadSub.emit c) r bs
  have win : Window prog bs (OriginDrop.code tree r bs).2 := by
    unfold prog
    rw [emitted c ok.paid]
    simp only [StockRoute.program,plan,usage]
    exact fun _ _ _ => rfl
  have sound := ok.sound
  rw [emitted c ok.paid] at sound
  simp only [startAt,usage] at sound
  change Sound (entry a tree r bs rest) store at sound
  obtain ⟨b',v,w,z,_,_,red,pt,corr,path,ev,_⟩ :=
    bodyWitness ok.tab ok.paid ok.stock ok.maps ok.book ok.checked win sound ok.link ok.order ok.caller
  have valid := validOf sound ok.order
  have low : Arena.Below (Lifetime.inputs tree.reads r ++ rest) a.length := valid.2
  have order : Ordered z := (invariant path.trace valid).1
  have tr : Trace p.program.blocks (entry a tree r bs rest) (resumed z v rest []) :=
    path.trace
  have ids : p.ids = ReadSub.drops (need tree) (StockRoute.routes (BindingRelease.rights xs))
      (BindingRelease.issued xs) := by unfold p; rw [emitted c ok.paid]; rfl
  have start : (⟨store,p.stack,p.program.entry⟩ : Arena.Frame Pop.Store) =
      Pop.frame store (entry a tree r bs rest) := by
    unfold p
    rw [emitted c ok.paid]
    simp only [BindingRelease.generate,StockRoute.staticPlan,plan,usage]
    rfl
  obtain ⟨_,_,_,_,cov,_⟩ := ReadSub.runAll tr sound ok.tracks rfl
  let loc := BindingRelease.locations vs
  have sub : (p.ids.map loc).Sublist ((BindingRelease.issued xs).map loc) := by
    rw [ids]; exact List.filter_sublist.map _
  have gone : ∀ i ∈ p.ids.map loc, ¬Visible (resumed z v rest []) i := by
    rw [← Uniqueness.region _ cov,Lifetime.cutIff (xs := [ret v]) (rest := rest) rfl cov,ids]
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
  have held : ∀ i ∈ p.ids.map loc, Pop.Has store i := by
    intro i m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (sub.subset m)
    exact (prior.live j hj).1
  obtain ⟨post,N,good,own,missing,loop⟩ := safe (h := h) tr rfl sound ok.tracks
    (prior.distinct.sublist sub) held gone audit
  refine ⟨b',v,w,z,_,N,red,pt,good,own,missing,?_⟩
  intro n ge
  change execute p.program.blocks (choose h p.ids) loc
    ⟨store,p.stack,p.program.entry⟩ n = _
  rw [start]
  exact loop n ge


-- A proof without site hypotheses for the first binder. A selected first
-- owner is newer than every other binding and than the whole continuation.
theorem selectedBelow {r : Rho} {i} (h : Arena.Below (r.filterMap id) i) (mask) :
    Arena.Below ((selectEnv mask r).filterMap id) i := by
  intro j m
  obtain ⟨v,hv,e⟩ := List.mem_map.mp m
  obtain ⟨q,mq,g⟩ := List.mem_filterMap.mp hv
  change q = some v at g
  subst q
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mq
  exact h _ (List.mem_map.mpr ⟨v,List.mem_filterMap.mpr
    ⟨_,List.mem_iff_getElem?.mpr ⟨_,(selected get).2⟩,rfl⟩,e⟩)

theorem newest {a r ns i j} (born : StockRoute.Born a r ns j i) (zero : j = 0) :
    ∀ s, r[0]? = some (some s) →
      s.val = .ptr i ∧ Arena.Below (r.tail.filterMap id) i := by
  induction born with
  | here ord st arg eq fresh sz =>
    intro s get
    simp only [List.getElem?_cons_zero,Option.some.injEq] at get
    subst s
    exact ⟨eq,fun k m => Nat.lt_of_lt_of_le (StockRoute.selectedLow st k m) fresh⟩
  | step | skip => contradiction
  | @select _ r _ _ _ mask _ ih =>
    intro s get
    obtain ⟨val,low⟩ := ih zero s (selected get).2
    refine ⟨val,?_⟩
    rw [show (selectEnv mask r).tail = selectEnv (fun j => mask (j+1)) r.tail by cases r <;> rfl]
    exact selectedBelow low _

theorem openBelow {i op ops tail} (r : Rule bs y z) (ord : Ordered y.history)
    (stack : y.stack = ⟨linear,.ptr i⟩::tail) (code : y.code = op::ops)
    (opens : LocalRelease.opens op = true) (low : Arena.Below tail i) : ¬Visible z i := by
  cases r with
  | openBox get use =>
    simp only [List.cons.injEq,Yuta.Memory.Slot.mk.injEq,Value.ptr.injEq] at stack
    obtain ⟨⟨_,rfl⟩,rfl⟩ := stack
    have fields := ord _ _ _ get
    cases use <;> apply before ord <;> simp at low ⊢ <;> grind
  | new b _ _ => cases b <;> simp at code <;> grind [LocalRelease.opens]
  | _ => simp at code <;> grind [LocalRelease.opens]

theorem direct {sig : Param.Sig} {a i tail op ops s j}
    (ord : Ordered a) (old : Arena.Below tail i)
    (opens : LocalRelease.opens op = true) (now : s.now = some j)
    (location : loc j = i) :
    Audit sig s loc bs ⟨a,⟨linear,.ptr i⟩::tail,.load 0::op::ops⟩ := by
  intro k e
  rw [now] at e
  cases e
  refine ⟨by simp,?_⟩
  intro y r
  have tick := Arena.tickRule r
  simp [Arena.tick,Arena.dispatch,linear,reuse] at tick
  subst y
  refine ⟨by simp,?_⟩
  intro w r'
  left
  rw [location]
  apply openBelow r' ord rfl rfl opens (by simp [tomb,old])

-- Validate the fixed layout once during code emission. No pointer equality,
-- store access, or scan of blocks. The conservative case reserves all exits.
def layout : List Op → Bool
  | .load 0 :: op :: _ => LocalRelease.opens op
  | _ => false

def admitHead (g : Ctx) (q : Compiled) (ops : List Op) : Head :=
  if q.head == .opens 0 && (g[0]?.map Binder.mode == some linear) &&
      q.body.rights.use 0 && layout ops then .opens 0 else .other

def auto (g : Ctx) (q : Compiled) (xs : BindingRelease.ScopeCode) (r : Rho)
    (bs : Blocks) (rest : Stack) : Plan :=
  let p := BindingRelease.generate q.body xs r bs rest
  ⟨p.program,p.stack,choose (admitHead g q p.program.entry) p.ids⟩

theorem layoutSpec {ops} (ok : layout ops = true) :
    ∃ op tail, ops = .load 0::op::tail ∧ LocalRelease.opens op = true := by
  unfold layout at ok
  split at ok
  · exact ⟨_,_,rfl,ok⟩
  · contradiction

theorem autoAudit {u tree σ b r a bs rest store H L xs vs}
    (c : ReadSub.Code D.sig g t) (h : Head)
    (ok : StockRoute.Ready (D := D) c u tree σ b r a bs rest store H L)
    (prior : BindingRelease.Valid xs vs a r rest store) :
    let p := auto g ⟨ReadSub.emit c,h⟩ xs r bs rest
    Audit D.sig p.actions (BindingRelease.locations vs) p.code.blocks (entry a tree r bs rest) := by
  intro p
  let raw := BindingRelease.generate (ReadSub.emit c) xs r bs rest
  let start := entry a tree r bs rest
  have code : raw.program.entry = start.code := by
    unfold raw
    rw [ReadSub.emitted c ok.paid]
    simp only [BindingRelease.generate,StockRoute.staticPlan,ReadSub.plan,ReadSub.usage]
    rfl
  change Audit D.sig (choose (admitHead g ⟨ReadSub.emit c,h⟩ raw.program.entry) raw.ids)
    _ _ start
  unfold admitHead
  split
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    obtain ⟨⟨⟨_,mode⟩,used⟩,shape⟩ := yes
    by_cases cand : 0 ∈ raw.ids
    · have now : (choose (.opens 0) raw.ids).now = some 0 := by simp [choose,cand]
      have own : 0 ∈ BindingRelease.issued xs := (List.mem_filter.mp cand).1
      obtain ⟨_,born,older⟩ := prior.live 0 own
      rw [ReadSub.emitted c ok.paid] at used
      change (ReadSub.need tree).use 0 = true at used
      rw [ReadSub.usage] at used
      obtain ⟨slot,binder,get,find,matchMode,_⟩ := ok.stock.read 0 used
      rw [find] at mode
      obtain ⟨eq,low⟩ := newest born rfl slot get
      have mode' : slot.mode = linear := matchMode.trans (Option.some.inj mode)
      obtain ⟨op,tail,ops,opens⟩ := layoutSpec shape
      have first : start.code = _ := code.symm.trans ops
      have stk : start.stack = ⟨linear,.ptr (BindingRelease.locations vs 0)⟩ ::
          (Lifetime.inputs (fun i => tree.reads (i+1)) r.tail ++ rest) := by
        unfold start entry Lifetime.inputs
        cases r with
        | nil => contradiction
        | cons x rs =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at get
          subst x
          cases slot
          simp [selectEnv,used,← mode',← eq]
      have asConfig : start = ⟨a,_,_⟩ :=
        show start = ⟨a,⟨linear,.ptr (BindingRelease.locations vs 0)⟩ ::
          (Lifetime.inputs (fun i => tree.reads (i+1)) r.tail ++ rest),.load 0::op::tail⟩ from
          by rw [← stk,← first]; rfl
      rw [asConfig]
      exact direct ok.order (belowAppend.mpr ⟨selectedBelow low _,older⟩) opens now rfl
    · simp [Audit,choose,cand]
  · simp [Audit,choose]


theorem autoChecked {u tree σ b r a bs rest store H L xs vs}
    (c : ReadSub.Code D.sig g t) (h : Head)
    (ok : StockRoute.Ready (D := D) c u tree σ b r a bs rest store H L)
    (prior : BindingRelease.Valid xs vs a r rest store) :
    let p := BindingRelease.generate (ReadSub.emit c) xs r bs rest
    ∃ b' v w z post N,
      UK3.Star (UK3.run σ t) w ∧ Points b' v w ∧
      Sound (resumed z v rest []) post ∧ OwnedStore post ∧
      (∀ i ∈ p.ids.map (BindingRelease.locations vs), ¬Pop.Has post i) ∧
      ∀ n ≥ N, (auto g ⟨ReadSub.emit c,h⟩ xs r bs rest).run vs store n = some (post,ret v::rest) := by
  exact checked c (admitHead g ⟨ReadSub.emit c,h⟩
    (BindingRelease.generate (ReadSub.emit c) xs r bs rest).program.entry) ok prior
    (autoAudit c h ok prior)

theorem compileSafe {S : Scope} {tab : Tabled D} {ctx : Fused.Context target D S}
    {t ty q} (funded : ReadSub.Funded D S) (hit : compile tab ctx t ty = some q) :
    ∃ u tree, ∃ c : ReadSub.Code D.sig S.ctx (S.at_ t),
      Spends (flat D.sig) S.ctx (S.at_ t) u ∧
      Paid (flat D.sig) S.ctx (S.at_ t) tree u ∧
      ∀ {σ b r a bs rest store H L xs vs},
        StockRoute.Ready (D := D) c u tree σ b r a bs rest store H L →
        BindingRelease.Valid xs vs a r rest store →
        ∃ b' v w z post N,
          UK3.Star (UK3.run σ (S.at_ t)) w ∧ Points b' v w ∧
          Sound (resumed z v rest []) post ∧ OwnedStore post ∧
          (∀ i ∈ (BindingRelease.generate q.body xs r bs rest).ids.map (BindingRelease.locations vs),
            ¬Pop.Has post i) ∧
          ∀ n ≥ N, (auto S.ctx q xs r bs rest).run vs store n = some (post,ret v::rest) := by
  obtain ⟨_,u,tree,c,sp,paid,eq⟩ := certified funded hit
  refine ⟨u,tree,c,sp,paid,?_⟩
  intro σ b r a bs rest store H L xs vs ok prior
  cases q with
  | mk body h =>
    change ReadSub.emit c = body at eq
    subst body
    exact autoChecked c h ok prior

#print axioms compileSafe
#print axioms certified
#print axioms exclusive
#print axioms autoAudit
#print axioms autoChecked
end StaticRelease
