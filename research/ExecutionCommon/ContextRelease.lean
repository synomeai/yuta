import BindingRelease
import SharedHeap

namespace ContextRelease
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open Arena.OriginDrop
open Arena.Lifetime (inputs)
open Arena.Conserve (due rights)
open ReadSub (Need Route keeps drops)
open BindingRelease (locations issued ScopeCode)

variable {D : Fams} {s : Param.Sig} {g : Ctx} {u v : Uses} {l m : Yuta.Memory.ReadsAt}
  {b : Book} {σ : UK3.Sub} {r : Rho} {a : History} {i : Nat} {f : Nat → List Nat}
  {xs : ScopeCode} {vs : List Value} {rest : Stack} {store : Pop.Store}
  {H : Owner.Memory} {L : Owner.Tickets}

-- The same addition of bills separates all private rights, including fields.
-- No exact-row assumption: an unused private allocation may still be present.
theorem separate (left : Mask u l) (right : Mask v m)
    (st : Stock s b g σ r (plus u v) (fun k => l k || m k))
    (law : Flow.Law (shareAt s b.ty) a f) (ord : Ordered a)
    (lo : Arena.Below (inputs m r) a.length)
    (nd : (rights f r).Nodup) (priv : ¬shareAt s b.ty i) (paid : i ∈ due f u r) :
    ¬Flow.ReadsAt a (inputs m r) i := by
  have all := (Conserve.budget f (plus u v) r).nodup_iff.mpr nd
  have split := (Conserve.siblings left right st).2 f
  have unique := split.nodup_iff.mp (List.nodup_append.mp all).1
  have other : Stock s b g σ r v m := st.flip.first right
  intro read
  have mem := Flow.carried law read priv (fun _ => Live.below ord lo)
  have eq := (Conserve.ofStock right other law.shared).1
  exact (List.nodup_append.mp unique).2.2 i paid i (eq ▸ (show i ∈ rights f (selectEnv m r) from mem)) rfl

-- At a left return boundary the sibling disappears from the exact release
-- criterion. The result and the external continuation cannot be discarded.
theorem privateIff {z : History} {x : Value}
    (left : Mask u l) (right : Mask v m)
    (st : Stock s b g σ r (plus u v) (fun k => l k || m k))
    (law : Flow.Law (shareAt s b.ty) a f) (ord : Ordered a)
    (lo : Arena.Below (inputs m r) a.length)
    (nd : (rights f r).Nodup) (priv : ¬shareAt s b.ty i) (paid : i ∈ due f u r)
    (pre : a <+: z) (ok : Sound (resumed z x (inputs m r ++ rest) []) store) :
    Sound (resumed z x (inputs m r ++ rest) []) (Live.release store i) ↔
      ¬Flow.ReadsAt z [ret x] i ∧ ¬Flow.ReadsAt z rest i := by
  have no : ¬Flow.ReadsAt z (inputs m r) i :=
    fun read => separate left right st law ord lo nd priv paid (ReadSub.shrink pre ord lo read)
  rw [Live.releaseIff ok]
  change (¬Flow.ReadsAt z ([ret x] ++ (inputs m r ++ rest)) i) ↔ _
  rw [Lifetime.readsAppend,Lifetime.readsAppend]
  simp [no]

-- One route may reach multiple aliases, even when the original slot is unused.
def touches (mask : Yuta.Memory.ReadsAt) (path : Route) :=
  path.any fun p => mask p.1

theorem untouched {path} (cov : ReadSub.Covers a r i path) (no : touches m path = false) :
    ¬Flow.ReadsAt a (inputs m r) i := by
  intro read
  obtain ⟨y,mem,one⟩ := Lifetime.root read
  obtain ⟨o,memb,e⟩ := List.mem_filterMap.mp mem
  change o = some y at e
  subst o
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp memb
  obtain ⟨use,hit⟩ := selected get
  have path' : Flow.ReadsAt a [⟨linear,y.val⟩] i :=
    ReadSub.redirect (d := ⟨a,i⟩) (fun j h => .root (by simpa [vals] using h)) one
  unfold touches at no
  rcases cov k y hit path' with h|⟨h,_⟩ <;> exact List.any_eq_false.mp no _ h use

def routes (xs : ScopeCode) := StockRoute.routes (BindingRelease.rights xs)
def candidates (p q : Need) (xs : ScopeCode) :=
  drops (ReadSub.join p q) (routes xs) (issued xs)
def later (p q : Need) (xs : ScopeCode) :=
  (candidates p q xs).filter fun j => touches q.use (routes xs j)
def early (p q : Need) (xs : ScopeCode) :=
  (candidates p q xs).filter fun j => !(touches q.use (routes xs j))

theorem partition (p q xs) :
    (later p q xs ++ early p q xs).Perm (candidates p q xs) :=
  List.filter_append_perm _ _

theorem parts {p q j} (h : j ∈ candidates p q xs) :
    j ∈ issued xs ∧ keeps p (routes xs j) = false ∧ keeps q (routes xs j) = false := by
  obtain ⟨mem,free⟩ := List.mem_filter.mp h
  simp only [Bool.not_eq_true'] at free
  refine ⟨mem,?_,?_⟩ <;> apply List.any_eq_false.mpr <;> rintro ⟨k,b⟩ m <;>
    have h := List.any_eq_false.mp free _ m <;>
    cases b <;> simp [ReadSub.join,ReadSub.fixed,ReadSub.both] at h ⊢ <;> grind


def phase (q : ReadSub.Output) (r : Rho) (bs : Blocks) (rest : Stack) (ids : List Nat) :
    ReadSub.Plan := ⟨StockRoute.program q r bs,ids,inputs q.rights.use r ++ rest⟩

-- The continuation includes the next computation's inputs. When it runs,
-- those inputs replace the current frame and the first result becomes a root.
def first (p q : ReadSub.Output) (xs : ScopeCode) (r : Rho) (bs : Blocks) (rest : Stack) :=
  phase p r bs (inputs q.rights.use r ++ rest) (early p.rights q.rights xs)

def second (p q : ReadSub.Output) (xs : ScopeCode) (r : Rho) (bs : Blocks) (rest : Stack)
    (x : Value) :=
  phase q r (StockRoute.program p r bs).blocks (ret x::rest) (later p.rights q.rights xs)

def run (p q : ReadSub.Output) (xs : ScopeCode) (vs : List Value) (r : Rho) (bs : Blocks)
    (rest : Stack) (store : Pop.Store) (fuel : Nat) := do
  let one := first p q xs r bs rest
  let left ← one.run (locations vs) store fuel
  let x::_ := left.stack | none
  (phase q r one.program.blocks (ret x.val::rest) (later p.rights q.rights xs)).run
    (locations vs) left.store fuel

variable {t e : Expr} {tr tr' : Tree} {bs : Blocks} {start : History}

-- The result barrier is derived for every candidate, not only the rights
-- consumed at this particular phase. This allows the next phase to release.
theorem stage {c : ReadSub.Code D.sig g t} {ids : List Nat}
    (ok : StockRoute.Ready (D := D) c u tr σ b r start bs rest store H L)
    (ord : Ordered a) (pre : a <+: start) (low : Arena.Below (inputs tr.reads r) a.length)
    (nd : (ids.map (locations vs)).Nodup)
    (cut : ∀ j ∈ ids, Pop.Has store (locations vs j) ∧
      StockRoute.Origin a r (routes xs) j (locations vs j) ∧
      keeps (ReadSub.emit c).rights (routes xs j) = false ∧
      ¬Flow.ReadsAt start rest (locations vs j)) :
    let p := phase (ReadSub.emit c) r bs rest ids
    let loc := locations vs
    ∃ b' v w z post h l N,
      Ext b b' ∧ SoundBook D.sig b' ∧ Star (UK3.run σ t) w ∧ Points b' v w ∧
      Corresponds (shareAt D.sig b'.ty) p.program b'.objs z ∧
      start <+: z ∧ Ordered z ∧ Sound (resumed z v rest []) post ∧ Owner.Tracks post h l ∧
      (∀ j i, StockRoute.Origin a r (routes xs) j i →
        keeps (ReadSub.emit c).rights (routes xs j) = false → ¬Flow.ReadsAt z [ret v] i) ∧
      (∀ i, i < store.next → l i = if i ∈ ids.map loc then none else L i) ∧
      ∀ n ≥ N, p.run loc store n = some (Pop.frame post (resumed z v rest [])) := by
  intro p loc
  have win : Window (StockRoute.program (ReadSub.emit c) r bs) bs (OriginDrop.code tr r bs).2 := by
    rw [ReadSub.emitted c ok.paid]
    simp only [StockRoute.program,ReadSub.plan,ReadSub.usage]
    exact fun _ _ _ => rfl
  have sound := ok.sound
  rw [ReadSub.emitted c ok.paid] at sound
  simp only [ReadSub.startAt,ReadSub.usage] at sound
  change Sound (entry start tr r bs rest) store at sound
  obtain ⟨b',v,w,z,ext,sb,red,pt,corr,path,ev,_⟩ :=
    bodyWitness ok.tab ok.paid ok.stock ok.maps ok.book ok.checked win sound ok.link ok.order ok.caller
  have valid := validOf sound ok.order
  have order : Ordered z := (invariant path.trace valid).1
  obtain ⟨t',h,l,N,last,auth,keep,loop⟩ := ReadSub.runAll path.trace sound ok.tracks rfl
  have barrier : ∀ j i, StockRoute.Origin a r (routes xs) j i →
      keeps (ReadSub.emit c).rights (routes xs j) = false → ¬Flow.ReadsAt z [ret v] i := by
    intro j i origin free
    rw [ReadSub.emitted c ok.paid] at free
    have fit : ReadSub.Fits ⟨z,i⟩ b'.objs := by
      refine ⟨order,?_⟩
      intro k obj hit
      obtain ⟨kind,h,_⟩ := corr.find hit
      exact ⟨kind,h⟩
    have env := ReadSub.pull (b := true) (t := tr) (z := z) (pre.trans path.grows)
      ord low origin.2 free
    have lt := Nat.lt_of_lt_of_le origin.1 pre.length_le
    exact ReadSub.full ((ReadSub.semantics ev).2.2 _ fit (ok.link.size ▸ lt) true env)
  have held : ∀ i ∈ ids.map loc, Pop.Has t' i := by
    intro i m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    have hit := (cut j hj).1
    rw [auth.2,keep _ hit]
    exact (ok.tracks.2 _).mp hit
  have gone : ∀ i ∈ ids.map loc, ¬Flow.ReadsAt z [ret v] i ∧ ¬Flow.ReadsAt z rest i := by
    intro i m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,origin,free,no⟩ := cut j hj
    exact ⟨barrier _ _ origin free,fun read => no (ReadSub.shrink path.grows ok.order
      (belowAppend.mp valid.2).2 read)⟩
  obtain ⟨safe,own,_⟩ := (Lifetime.relinquish (xs := [ret v]) (rest := rest) bs
    rfl last auth nd held).mpr gone
  refine ⟨b',v,w,z,_,_,_,N,ext,sb,red,pt,corr,path.grows,order,safe,own,barrier,?_,?_⟩
  · intro i old
    rw [BindingRelease.cancelled]
    split
    · rfl
    obtain ⟨other,_,l',K,_,a',eq,_,run'⟩ := preserveTicket path.trace sound ok.tracks old rfl
    have frame := (loop (max N K) (Nat.le_max_left ..)).symm.trans (run' _ (Nat.le_max_right ..))
    have same : t' = other := congrArg Arena.Frame.store (Option.some.inj frame)
    subst other
    by_cases hit : Pop.Has t' i
    · have orig : Pop.Has store i := (ok.tracks.2 i).mpr (eq ▸ (a'.2 i).mp hit)
      exact keep _ orig
    · have nil : l i = none := by cases e : l i with
      | none => rfl
      | some => exact (hit ((auth.2 i).mpr ⟨_,e⟩)).elim
      rw [nil,← eq]
      cases e : l' i with
      | none => rfl
      | some => exact (hit ((a'.2 i).mpr ⟨_,e⟩)).elim
  · intro n ge
    have same : (⟨store,p.stack,p.program.entry⟩ : Arena.Frame Pop.Store) =
        Pop.frame store (entry start tr r bs rest) := by
      unfold p
      rw [ReadSub.emitted c ok.paid]
      simp only [phase,StockRoute.program,ReadSub.plan,ReadSub.usage]
      rfl
    unfold ReadSub.Plan.run ReadSub.finishRun
    rw [same]
    change (do let y ← OriginDrop.run (StockRoute.program (ReadSub.emit c) r bs).blocks
                  (Pop.frame store (entry start tr r bs rest)) n
               return {y with store := ReadSub.execute ids loc y.store}) = _
    rw [loop n ge]
    rfl


theorem released {p q : Need} (prior : BindingRelease.Valid xs vs a r rest store) :
    let loc := locations vs
    ((early p q xs).map loc ++ (later p q xs).map loc).Nodup := by
  intro loc
  have nd : ((candidates p q xs).map loc).Nodup :=
    prior.distinct.sublist (List.filter_sublist.map _)
  have perm := (List.perm_append_comm.trans (partition p q xs)).map loc
  rw [List.map_append] at perm
  exact perm.nodup_iff.mpr nd

theorem linkMore {c : ReadSub.Code s g t} (paid : Paid (Param.flat s) g t tr u) :
    bs <+: (StockRoute.program (ReadSub.emit c) r bs).blocks := by
  rw [ReadSub.emitted c paid]
  exact tr.extendsCode _ _

theorem chosenSlots (st : Stock s b g σ r v m) :
    SlotsOK (shareAt s b.ty) (inputs m r) := by
  intro x mem
  obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp mem
  change o = some x at eq
  subst o
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,_,allow,_⟩ := st.captured get
  exact allow

theorem restrict {P} (root : Holds P (r.filterMap id)) (mask) :
    Holds P (inputs mask r) := by
  intro i mem
  obtain ⟨x,hit,eq⟩ := List.mem_map.mp mem
  obtain ⟨o,mem,e⟩ := List.mem_filterMap.mp hit
  change o = some x at e
  subst o
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  exact root _ (List.mem_map.mpr ⟨x,List.mem_filterMap.mpr
    ⟨_,List.mem_iff_getElem?.mpr ⟨_,(selected get).2⟩,rfl⟩,eq⟩)

theorem checked (c : ReadSub.Code D.sig g t) (d : ReadSub.Code D.sig g e)
    (tab : Tabled D) (left : Paid (Param.flat D.sig) g t tr u)
    (right : Paid (Param.flat D.sig) g e tr' v)
    (stock : Stock D.sig b g σ r (plus u v) (fun k => tr.reads k || tr'.reads k))
    (maps : Param.Maps D.sig σ g []) (book : SoundBook D.sig b)
    (ct : Checked D (UK3.run σ t)) (ce : Checked D (UK3.run σ e))
    (ord : Ordered a) (initial : Sound ⟨a,r.filterMap id ++ rest,[]⟩ store)
    (link : Corresponds (shareAt D.sig b.ty) ⟨[],bs⟩ b.objs a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest)
    (own : Owner.Tracks store H L) (prior : BindingRelease.Valid xs vs a r rest store) :
    let p := ReadSub.emit c
    let q := ReadSub.emit d
    let loc := locations vs
    ∃ b' x y w w' z z' mid post h l N,
      Star (UK3.run σ t) w ∧ Star (UK3.run σ e) w' ∧
      Points b' x w ∧ Points b' y w' ∧
      Sound (resumed z x (inputs q.rights.use r ++ rest) []) mid ∧
      Sound (resumed z' y (ret x::rest) []) post ∧ Owner.Tracks post h l ∧
      (∀ i, i < store.next → l i =
        if i ∈ (candidates p.rights q.rights xs).map loc then none else L i) ∧
      ∀ n ≥ N, run p q xs vs r bs rest store n =
        some (Pop.frame post (resumed z' y (ret x::rest) [])) := by
  intro p q loc
  let tail := inputs q.rights.use r ++ rest
  have rq : q.rights.use = tr'.reads := by
    unfold q; rw [ReadSub.emitted d right]; exact ReadSub.usage _
  have val := validOf initial ord
  have leftLow : Arena.Below (inputs tr.reads r) a.length :=
    restrict (belowAppend.mp val.2).1 _
  have rightLow : Arena.Below (inputs tr'.reads r) a.length :=
    restrict (belowAppend.mp val.2).1 _
  have rstock := stock.flip.first right.tracks
  have ready : StockRoute.Ready (D := D) c u tr σ b r a bs tail store H L := by
    refine ⟨tab,left,stock.first left.tracks,maps,book,ct,?_,
      SharedHeap.extendLink link (linkMore left),ord,?_,own⟩
    · obtain ⟨P,guard,root⟩ := initial
      obtain ⟨inR,out⟩ := Live.append.mp root
      exact ⟨P,guard,Live.append.mpr ⟨restrict inR _,Live.append.mpr ⟨restrict inR _,out⟩⟩⟩
    · unfold tail; rw [rq]; exact (chosenSlots rstock).append caller
  obtain ⟨nd,nd',dis⟩ := List.nodup_append.mp (released (p := p.rights) (q := q.rights) prior)
  have firstCut : ∀ j ∈ early p.rights q.rights xs, Pop.Has store (loc j) ∧
      StockRoute.Origin a r (routes xs) j (loc j) ∧ keeps p.rights (routes xs j) = false ∧
      ¬Flow.ReadsAt a tail (loc j) := by
    intro j mem
    obtain ⟨m,free⟩ := List.mem_filter.mp mem
    obtain ⟨issued,drop,_⟩ := parts m
    obtain ⟨hit,born,low⟩ := prior.live j issued
    refine ⟨hit,born.origin,drop,?_⟩
    rw [show tail = _ ++ rest from rfl,Lifetime.readsAppend,not_or]
    exact ⟨untouched (path := routes xs j) born.origin.2 (by simpa using free),before ord low⟩
  obtain ⟨b₁,x,w,z,mid,h₁,l₁,N,ext,sb,red,pt,corr,grow,order,safe,auth,barrier,ledger,loop⟩ :=
    stage (xs := xs) ready ord (List.prefix_refl _) leftLow nd firstCut
  let blocks := (StockRoute.program p r bs).blocks
  have next : StockRoute.Ready (D := D) d v tr' σ b₁ r z blocks (ret x::rest) mid h₁ l₁ := by
    refine ⟨tab,right,rstock.ext ext,maps,sb,ce,?_,
      SharedHeap.extendLink corr (linkMore right),order,?_,auth⟩
    · obtain ⟨P,guard,roots⟩ := safe
      obtain ⟨result,others⟩ := Live.cons.mp roots
      obtain ⟨args,k⟩ := Live.append.mp others
      exact ⟨P,guard,Live.append.mpr ⟨args,Live.cons.mpr ⟨result,k⟩⟩⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl|m
      · simp [Allows,ret,linear,reuse]
      intro sh i ptr
      have lt := prior.older i (List.mem_map.mpr ⟨_,m,ptr⟩)
      unfold shareAt
      rw [(ext.2 i (link.size ▸ lt)).2]
      exact caller y m sh i ptr
  have secondCut : ∀ j ∈ later p.rights q.rights xs, Pop.Has mid (loc j) ∧
      StockRoute.Origin a r (routes xs) j (loc j) ∧ keeps q.rights (routes xs j) = false ∧
      ¬Flow.ReadsAt z (ret x::rest) (loc j) := by
    intro j mem
    obtain ⟨issued,dl,dr⟩ := parts (List.mem_filter.mp mem).1
    obtain ⟨hit,born,low⟩ := prior.live j issued
    have lt := (exactGuard initial).sorted.bound hit.choose_spec
    have no := fun m => dis (loc j) m (loc j) (List.mem_map.mpr ⟨j,mem,rfl⟩) rfl
    refine ⟨(auth.2 _).mpr ?_,born.origin,dr,?_⟩
    · rw [ledger _ lt,ite_eq_right no]; exact (own.2 _).mp hit
    · change ¬Flow.ReadsAt z ([ret x] ++ rest) _
      rw [Lifetime.readsAppend,not_or]
      exact ⟨barrier _ _ born.origin dl,before order low⟩
  obtain ⟨b₂,y,w',z',post,h,l,M,ext',_,red',pt',_,_,_,safe',auth',_,ledger',loop'⟩ :=
    stage (xs := xs) next ord grow rightLow nd' secondCut
  refine ⟨b₂,x,y,w,w',z,z',mid,post,h,l,max N M,red,red',pt.ext ext',pt',safe,safe',auth',?_,?_⟩
  · intro i lt
    have lt' : i < mid.next := by
      rw [(exactGuard safe).size]
      rw [(exactGuard initial).size] at lt
      exact Nat.lt_of_lt_of_le lt grow.length_le
    have perm := (partition p.rights q.rights xs).map loc
    rw [List.map_append] at perm
    rw [ledger' _ lt',ledger _ lt]
    simp only [← perm.mem_iff,List.mem_append,loc]
    by_cases m : i ∈ (later p.rights q.rights xs).map (locations vs) <;> simp [m]
  · intro n ge
    have eq : (first p q xs r bs rest).run loc store n = _ := loop n (Nat.le_trans (Nat.le_max_left ..) ge)
    have eq' : (second p q xs r bs rest x).run loc mid n = _ := loop' n (Nat.le_trans (Nat.le_max_right ..) ge)
    unfold run
    dsimp only
    rw [show locations vs = loc from rfl,eq]
    exact eq'


-- Keep the actual children of a linear pair while the checker visits it.
-- Other terms have just the ordinary ReadSub generator.
open Param
inductive Boundary (s : Param.Sig) (g : Ctx) : Expr → Type where
  | other {t : Expr} : Boundary s g t
  | pair {a x y A B : Expr} : UK3.Join a (.sigma linear linear A B) →
      ReadSub.Code s g x → ReadSub.Code s g y → Boundary s g (.pack a x y)

structure Dual (s : Param.Sig) (g : Ctx) (t : Expr) where
  code : ReadSub.Code s g t
  boundary : Boundary s g t := .other

def target : WalkWith.Target Dual where
  variableCode i := ⟨ReadSub.target.variableCode i,.other⟩
  weaken a x := ⟨ReadSub.target.weaken a x.code,.other⟩
  erasedHead t h := ⟨ReadSub.target.erasedHead t h,.other⟩
  lambda ok x := ⟨ReadSub.target.lambda ok x.code,.other⟩
  application ok j x y := ⟨ReadSub.target.application ok j x.code y.code,.other⟩
  pair := fun {_ _ _ _ _ b c _ _} j u v =>
    ⟨ReadSub.target.pair j u.code v.code,
      if h : b = linear ∧ c = linear then .pair (h.1 ▸ h.2 ▸ j) u.code v.code else .other⟩
  decompose ok j x y := ⟨ReadSub.target.decompose ok j x.code y.code,.other⟩
  node k i _ _ _ key tag xs := ⟨ReadSub.target.node k i key tag (xs.map fun _ x => x.code),.other⟩
  dispatch k p m _ _ _ key bs x :=
    ⟨ReadSub.target.dispatch k p m key (bs.map fun _ b => b.code) x.code,.other⟩

abbrev Two := ReadSub.Output × ReadSub.Output
def extract {t} : Boundary s g t → Option Two
  | .other => none
  | .pair _ x y => some (ReadSub.emit x,ReadSub.emit y)

def compile {S : Scope} (tab : Tabled D) (n : Known D S)
    (env : WalkWith.Bindings Dual D.sig S) (t a : Expr) : Option Two :=
  match Fused.check (src := target) tab n env t a with
  | .no _ => none
  | .yes o => extract o.term.boundary

def Certified (D : Fams) (S : Scope) (body result : Expr) (q : Two) :=
  Types D.sig S.ctx (S.at_ body) (S.at_ result) ∧
  ∃ a x y l r u v, ∃ c : ReadSub.Code D.sig S.ctx x, ∃ d : ReadSub.Code D.sig S.ctx y,
    S.at_ body = .pack a x y ∧
    Spends (flat D.sig) S.ctx (S.at_ body) (plus u v) ∧
    Paid (flat D.sig) S.ctx x l u ∧ Paid (flat D.sig) S.ctx y r v ∧
    (ReadSub.emit c,ReadSub.emit d) = q

theorem unitWeight (u : Uses) : times linear.weight u = u := by
  funext j
  exact YutaUsage.Rig.om _

theorem extractOK {S : Scope} {body result : Expr} {q : Two} {u tree}
    {x : Expr} (eq : S.at_ body = x) (bd : Boundary D.sig S.ctx x)
    (ty : Types D.sig S.ctx (S.at_ body) (S.at_ result))
    (sp : Spends (flat D.sig) S.ctx (S.at_ body) u)
    (p : Paid (flat D.sig) S.ctx x tree u) (hit : extract bd = some q) :
    Certified D S body result q := by
  cases bd with
  | other => contradiction
  | pair orig c d =>
    cases hit
    cases p with
    | imm imp => cases imp
    | pack j args =>
      rw [flatAct] at j
      obtain ⟨e1,e2,_⟩ := (orig.symm.trans j).sigma
      cases e1
      cases e2
      cases args with
      | skip no => contradiction
      | keep _ pl tail =>
        cases tail with
        | skip no => contradiction
        | keep _ pr endArgs =>
          cases endArgs
          rw [unitWeight,unitWeight,plusZero] at sp
          exact ⟨ty,_,_,_,_,_,_,_,c,d,eq,sp,pl,pr,rfl⟩

theorem certified {S : Scope} {tab : Tabled D} {ctx : Fused.Context target D S} {t a q}
    (f : ReadSub.Funded D S) (hit : compile tab ctx.known ctx.env t a = some q) :
    Certified D S t a q := by
  unfold compile at hit
  split at hit
  · contradiction
  · rename_i o _
    obtain ⟨F,pay,budget⟩ := f
    have T := tab.table.2
    obtain ⟨u,sp,_⟩ := o.checked.admit.pays T.ready rfl ⟨_,o.checked.typed⟩ pay
      (Usage.upperBudget (budget_iff.mpr o.checked.budget))
      (Usage.upperBudget (budget_iff.mpr (budget _ o.checked.budget)))
    obtain ⟨tr,paid⟩ := erasePaid (by simp [flat,T.closed]) sp
    exact extractOK rfl o.term.boundary o.checked.typed sp paid hit


def visit {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (body result : Expr) : List Binder → Option Two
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

def build (d : Surface.Kernel) (params : List Binder) (body result : Expr) : Option Two :=
  if w : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built (List.all_eq_true.mp w)
    visit tab ctx (d.writeAt params.length body) (d.writeAt params.length result)
      (params.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩)
  else none


open ReadSub (under Funded)
theorem visitOK {D S} {tab : Tabled D} {ctx : Fused.Context target D S} {t a q bs}
    (f : Funded D S) (hit : visit tab ctx t a bs = some q) :
    Certified D (under S bs) t a q := by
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
    Certified d.fams (under (scope d.module.items)
      (bs.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩))
      (d.writeAt bs.length t) (d.writeAt bs.length a) q := by
  unfold build at hit
  split at hit
  · obtain ⟨F,bd⟩ := d.module.built.bounds d.log.tabled.table.2
    exact visitOK ⟨F,bd.toPays,bd.budget⟩ hit
  · contradiction

-- The two positions account for exactly the original pair's drop list.
-- In particular no additional owner is inferred just because a slot is linear.
theorem sameCandidates {c : ReadSub.Code D.sig g t} {d : ReadSub.Code D.sig g e}
    (lp : Paid (flat D.sig) g t tr u) (rp : Paid (flat D.sig) g e tr' v) :
    candidates (ReadSub.emit c).rights (ReadSub.emit d).rights xs =
      drops (ReadSub.need (.pair linear linear (.cons tr (.cons tr' .nil))))
        (routes xs) (issued xs) := by
  rw [ReadSub.emitted c lp,ReadSub.emitted d rp]
  unfold candidates drops
  apply List.filter_congr
  intro j _
  have eq : ReadSub.join (ReadSub.need tr) (ReadSub.need tr') =
      ReadSub.need (.pair linear linear (.cons tr (.cons tr' .nil))) := by
    change ReadSub.join _ _ = ReadSub.make
      (ReadSub.join (ReadSub.need tr) (ReadSub.join (ReadSub.need tr') (ReadSub.fixed ReadSub.zero ReadSub.zero)))
    have empty (m : ReadSub.Mask) : ReadSub.both m ReadSub.zero = m := by
      funext j; simp [ReadSub.both,ReadSub.zero]
    simp [ReadSub.make,ReadSub.join,ReadSub.fixed,empty]
  rw [eq]

-- Holding the typed substitution and the two usage vectors fixed cannot
-- decide whether a reuse reader on the right still reaches the left owner.
open StockRoute.Limit in
theorem sharedLimit (u v : Uses) :
    ¬ ∃ choose : Ctx → UK3.Sub → Uses → Uses → Bool, ∀ k,
      SoundBook sig world → Bound sig world reuse value (some (loan k)) →
      Stock sig world ctx sub (rho k) (plus u v) used →
      (choose ctx sub u v = true ↔
        ¬Flow.ReadsAt hist (inputs (fun j => j == 0) (rho k)) 0) := by
  rintro ⟨pick,h⟩
  apply StockRoute.Limit.noExact (plus u v)
  refine ⟨fun σ => !(pick ctx σ u v),?_⟩
  intro k sb bound stock
  have e := h k sb bound stock
  have eq : inputs (fun j => j == 0) (rho k) = [loan k] := rfl
  rw [eq] at e
  rw [Bool.not_eq_true',← Bool.not_eq_true]
  exact (not_congr e).trans (Classical.not_not)

#print axioms sameCandidates
#print axioms sharedLimit
#print axioms buildOK
#print axioms checked
#print axioms privateIff
#print axioms separate
#print axioms released
end ContextRelease
