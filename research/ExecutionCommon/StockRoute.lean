import ReadSub

/-! Derive owner routes from binding events. The generic adapter for an
already materialized environment only uses logical allocation order. -/
namespace StockRoute
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open Arena.OriginDrop ReadSub

variable {a z : History} {s : Param.Sig} {b : Book} {g : Ctx} {σ : UK3.Sub}
  {r : Rho} {u : Uses} {f : Yuta.Memory.ReadsAt} {i : Nat} {x : Expr}
  {m : YutaUsage.Grant} {o : Option Slot}

-- Unlike Stock, this quantifies over all present arguments. It is
-- obtained for free on the selected environment or by Bound.push.
def BelowBook (b : Book) (r : Rho) := Below (r.filterMap id) b.objs.length

theorem selectedLow (st : Stock s b g σ r u f) : BelowBook b (selectEnv f r) := by
  intro j mem
  obtain ⟨y,mem,eq⟩ := List.mem_map.mp mem
  obtain ⟨v,hit,e⟩ := List.mem_filterMap.mp mem
  change v = some y at e
  subst v
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨_,_,_,_,pt,_⟩ := st.captured get
  exact pt.2 j eq

theorem boundLow (arg : Bound s b m x o) (low : BelowBook b r) :
    BelowBook b (o::r) := by
  cases arg with
  | skip => exact low
  | keep _ pt _ =>
    intro j mem
    rcases List.mem_cons.mp mem with e|k
    · exact pt.2 j e.symm
    · exact low _ k

-- All aliases of an older right are transported by the producer's Need.
-- The head slot names a new owner only when it really is a fresh result.
def extend (n : Need) (ρ : ReadSub.Sub) : ReadSub.Sub
  | 0 => [(0,false)]
  | j+1 => pass n (ρ j)

def Origin (a : History) (r : Rho) (ρ : ReadSub.Sub) (j i : Nat) :=
  i < a.length ∧ Covers a r i (ρ j)

theorem born {v : Value} {n ρ} (ord : Ordered z) {prev : Book} (low : BelowBook prev r)
    (arg : Bound s b m x (some ⟨m,v⟩)) (eq : v = .ptr i)
    (fresh : prev.objs.length ≤ i)
    (sz : z.length = b.objs.length) :
    Origin z (some ⟨m,v⟩::r) (extend n ρ) 0 i := by
  cases arg with
  | keep _ pt _ =>
    refine ⟨by rw [sz]; exact pt.2 i eq,?_⟩
    intro k y get seen
    cases k with
    | zero =>
      simp at get
      subst_vars
      exact .inr ⟨.head _,rfl⟩
    | succ k =>
      have hit : r[k]? = some (some y) := get
      have small : Below [⟨linear,y.val⟩] prev.objs.length := by
        intro l mem
        exact low l (List.mem_map.mpr ⟨y,List.mem_filterMap.mpr
          ⟨_,List.mem_iff_getElem?.mpr ⟨_,hit⟩,rfl⟩,by simpa [vals,eq_comm] using mem⟩)
      exact (Nat.not_lt_of_ge fresh (older (d := ⟨z,i⟩) ord small seen)).elim

-- Fallback for an open environment whose producer derivations are unavailable.
-- A lower root cannot reach a newer one. A higher root may contain it.
def atSlot (i j : Nat) (o : Option Slot) : Route :=
  match o.map Slot.val with
  | some (.ptr k) => if k < i then [] else [(j,decide (i < k))]
  | _ => []

def recover (r : Rho) (i : Nat) : Route :=
  r.zipIdx.flatMap fun (y,j) => atSlot i j y

theorem recoverOK (ord : Ordered a) : Covers a r i (recover r i) := by
  intro j y get seen
  have emit : ∀ b, (j,b) ∈ atSlot i j (some y) → (j,b) ∈ recover r i := by
    intro b e
    exact List.mem_flatMap.mpr ⟨(some y,j),List.mem_iff_getElem?.mpr
      ⟨j,by simp [List.getElem?_zipIdx,get]⟩,e⟩
  by_cases hit : ∃ k, y.val = .ptr k
  · obtain ⟨k,e⟩ := hit
    rcases Nat.lt_trichotomy k i with lt|eq|gt
    · exact (before ord (by simp [e,Arena.Below,vals,lt]) seen).elim
    · subst k; exact .inr ⟨emit false (by simp [atSlot,e]),e⟩
    · exact .inl (emit true (by simp [atSlot,e,gt,Nat.not_lt_of_ge (Nat.le_of_lt gt)]))
  · exact (noPtr (d := ⟨a,i⟩) (not_exists.mp hit) seen).elim


-- Static interpretation. Newest producer first, just like the de Bruijn
-- environment. No part of r, Book or the proof arguments enters this fold.
def routes : List Need → ReadSub.Sub
  | [] => fun _ => []
  | n::ns => extend n (routes ns)

variable {ns : List Need} {j : Nat}

theorem project (cov : Origin a r (routes ns) j i) (f) :
    Origin a (selectEnv f r) (routes ns) j i :=
  ⟨cov.1,fun k y h => cov.2 k y (selected h).2⟩

theorem forward {prev : Book} {sh tr v out} {w : Uses}
    {e : Expr} (c : ReadSub.Code s g e) (paid : Paid (Param.flat s) g e tr w)
    {mask : Yuta.Memory.ReadsAt} {cost : Uses}
    (input : Stock s prev g σ r cost mask)
    (ev : Eval sh prev.objs (selectEnv tr.reads (selectEnv mask r)) tr b.objs out v)
    (sz : a.length = prev.objs.length)
    (p : a <+: z) (ord : Ordered a) (sorted : Ordered z)
    {prog : Program} (link : Corresponds sh prog b.objs z)
    (old : Origin a r (routes ns) j i) :
    Origin z (some ⟨m,v⟩::selectEnv mask r) (routes ((emit c).rights::ns)) (j+1) i := by
  rw [emitted c paid]
  have fit : Fits ⟨z,i⟩ b.objs := by
    refine ⟨sorted,?_⟩
    intro k obj hit
    obtain ⟨kind,get,_⟩ := link.find hit
    exact ⟨kind,get⟩
  exact ⟨Nat.lt_of_lt_of_le old.1 p.length_le,passSound ev p ord fit (sz ▸ old.1)
      (by rw [sz]; exact selectedLow input) (project old mask).2 m⟩

-- The result is installed with Bound.push. The old stock was selected
-- before evaluation, so even its unrequested positions satisfy the bound.
theorem bind {prev : Book} {sh tr v out} {M : Expr} {w : Uses}
    {e : Expr} (c : ReadSub.Code s g e) (paid : Paid (Param.flat s) g e tr w)
    {mask : Yuta.Memory.ReadsAt} {cost : Uses}
    (input : Stock s prev g σ r cost mask)
    (ev : Eval sh prev.objs (selectEnv tr.reads (selectEnv mask r)) tr b.objs out v)
    (sz : a.length = prev.objs.length) (endSz : z.length = b.objs.length)
    (p : a <+: z) (ord : Ordered a) (sorted : Ordered z)
    {prog : Program} (link : Corresponds sh prog b.objs z)
    (arg : Bound s b m x (some ⟨m,v⟩))
    (bill : Yuta.Memory.Mask u f) (fits : YutaUsage.Fits m (u 0))
    (caps : Stock s b g σ (selectEnv mask r) (tail u) (fun k => f (k+1)))
    (maps : Param.Maps s σ g []) (typed : Param.Types s [] x (UK3.run σ M)) :
    let next := some ⟨m,v⟩ :: selectEnv mask r
    let ρ := routes ((emit c).rights::ns)
    Stock s b (⟨m,M⟩::g) (Compute.push σ x) next u f ∧
    Param.Maps s (Compute.push σ x) (⟨m,M⟩::g) [] ∧
    (∀ j i, Origin a r (routes ns) j i → Origin z next ρ (j+1) i) ∧
    (∀ i, v = .ptr i → prev.objs.length ≤ i → Origin z next ρ 0 i) := by
  exact ⟨arg.push bill fits caps,mapsPush maps typed,
    fun _ _ old => forward c paid input ev sz p ord sorted link old,
    fun _ eq fresh => born sorted (selectedLow input) arg eq fresh endSz⟩

theorem absent (old : Origin a r (routes ns) j i) :
    Origin a (none::r) (routes (fixed zero zero::ns)) (j+1) i := by
  refine ⟨old.1,?_⟩
  intro k y get seen
  cases k with
  | zero => cases get
  | succ k =>
    have lift : ∀ b, (k,b) ∈ routes ns j →
        (k+1,b) ∈ routes (fixed zero zero::ns) (j+1) := by
      intro b h
      simp only [routes,extend,pass]
      split
      · exact .tail _ (List.mem_map.mpr ⟨_,h,rfl⟩)
      · exact List.mem_map.mpr ⟨_,h,rfl⟩
    exact (old.2 k y get seen).imp (lift _) (fun u => ⟨lift _ u.1,u.2⟩)

-- Erased arguments add a de Bruijn position and no incoming edge.
theorem erased {M : Expr} (arg : Bound s b m x none)
    (bill : Yuta.Memory.Mask u f) (fits : YutaUsage.Fits m (u 0))
    (caps : Stock s b g σ r (tail u) (fun k => f (k+1)))
    (old : Origin a r (routes ns) j i) :
    Stock s b (⟨m,M⟩::g) (Compute.push σ x) (none::r) u f ∧
    Origin a (none::r) (routes (fixed zero zero::ns)) (j+1) i := by
  exact ⟨arg.push bill fits caps,absent old⟩

-- A conservative frame test covers all older caller continuations.
def above (xs : Stack) (i : Nat) : Bool :=
  xs.all fun y => match y.val with
    | .ptr k => decide (k < i)
    | _ => true

theorem aboveOK {xs} (h : above xs i = true) : Arena.Below xs i := by
  intro k mem
  obtain ⟨y,m,e⟩ := List.mem_map.mp mem
  have lt := List.all_eq_true.mp h y m
  simpa [e] using lt

def automatic (q : Output) (r : Rho) (bs : Blocks) (xs : Stack) (owned : List Nat) :=
  plan q r bs xs (recover r) (owned.filter (above xs))

variable {D : Fams} {bs : Blocks} {rest : Stack} {store : Store}
  {H : Owner.Memory} {L : Owner.Tickets} {tree : Tree} {t : Expr}

-- Use the actual program's blocks and quantify over every future continuation.
def Safe (q : Plan) (loc : Nat → Nat) (s : Param.Sig) (term : Expr)
    (store : Store) (rest : Stack) :=
  ∃ b' v w z pre h l N,
    UK3.Star term w ∧ Points b' v w ∧
    Corresponds (shareAt s b'.ty) q.program b'.objs z ∧
    Sound (resumed z v rest []) (ReadSub.execute q.ids loc pre) ∧
    Owner.Tracks (ReadSub.execute q.ids loc pre) (Uniqueness.returnCells (q.ids.map loc) h)
      (Uniqueness.returnRights (q.ids.map loc) l) ∧
    (∀ i ∈ q.ids.map loc, ∀ e, Trace q.program.blocks (resumed z v rest []) e → ¬Visible e i) ∧
    ∀ n ≥ N, q.run loc store n =
      some (Pop.frame (ReadSub.execute q.ids loc pre) (resumed z v rest []))

abbrev program (q : Output) (r : Rho) (bs : Blocks) :=
  (plan q r bs [] ReadSub.identity []).program

-- Factor out the old machine premises. No additional invariant is stored.
structure Ready (c : Code D.sig g t) (u : Uses) (tree : Tree) (σ : UK3.Sub)
    (b : Book) (r : Rho) (a : History) (bs : Blocks) (rest : Stack) (store : Store)
    (H : Owner.Memory) (L : Owner.Tickets) : Prop where
  tab : Tabled D
  paid : Paid (Param.flat D.sig) g t tree u
  stock : Stock D.sig b g σ r u tree.reads
  maps : Param.Maps D.sig σ g []
  book : SoundBook D.sig b
  checked : Checked D (UK3.run σ t)
  sound : Sound (startAt (emit c) a r bs rest) store
  link : Corresponds (shareAt D.sig b.ty) (program (emit c) r bs) b.objs a
  order : Ordered a
  caller : SlotsOK (shareAt D.sig b.ty) rest
  tracks : Owner.Tracks store H L

variable {c : Code D.sig g t}
theorem runPlan (ok : Ready (D := D) c u tree σ b r a bs rest store H L)
    {ρ : ReadSub.Sub} {owners : List Nat} {loc : Nat → Nat}
    (nd : (owners.map loc).Nodup)
    (inputs : ∀ j ∈ owners, Has store (loc j) ∧ ReadSub.Covers a r (loc j) (ρ j) ∧
      ¬Flow.ReadsAt a rest (loc j)) :
    Safe (plan (emit c) r bs rest ρ owners) loc D.sig (UK3.run σ t) store rest := by
  have win : Window (program (emit c) r bs) bs (OriginDrop.code tree r bs).2 := by
    rw [emitted c ok.paid]
    simp only [program,plan,usage]
    exact fun _ _ _ => rfl
  obtain ⟨b',v,w,z,pre,h,l,N,red,pt,corr,_,safe,tracks,future,loop⟩ :=
    ReadSub.checked c ρ owners loc ok.tab ok.paid ok.stock ok.maps ok.book ok.checked
      win ok.sound ok.link ok.order ok.caller ok.tracks nd inputs
  exact ⟨b',v,w,z,pre,h,l,N,red,pt,corr,safe,tracks,future,loop⟩

theorem automaticOK (ok : Ready (D := D) c u tree σ b r a bs rest store H L)
    {owned : List Nat} (nd : owned.Nodup) (alive : ∀ i ∈ owned, Has store i) :
    Safe (automatic (emit c) r bs rest owned) id D.sig (UK3.run σ t) store rest := by
  apply runPlan ok
  · simpa using nd.sublist (List.filter_sublist (p := above rest))
  · intro j mem
    obtain ⟨old,low⟩ := List.mem_filter.mp mem
    exact ⟨alive j old,recoverOK ok.order,before ok.order (aboveOK low)⟩

-- A producer step need only say whether it returned a new owned shell.
-- This is ownership evidence, not a map of its aliases.
inductive Born : History → Rho → List Need → Nat → Nat → Prop where
  | here {a r ns n i v m prev b s x g σ cost mask} :
      Ordered a → Stock s prev g σ r cost mask → Bound s b m x (some ⟨m,v⟩) →
      v = .ptr i → prev.objs.length ≤ i → a.length = b.objs.length →
      Born a (some ⟨m,v⟩::selectEnv mask r) (n::ns) 0 i
  | step {a z r ns j i v m sh tr prev s g σ cost mask out prog e w} {b : Book}
      (c : ReadSub.Code s g e) :
      Born a r ns j i → Paid (Param.flat s) g e tr w →
      Stock s prev g σ r cost mask →
      Eval sh prev.objs (selectEnv tr.reads (selectEnv mask r)) tr b.objs out v →
      a.length = prev.objs.length → a <+: z → Ordered a → Ordered z →
      Corresponds sh prog b.objs z →
      Born z (some ⟨m,v⟩::selectEnv mask r) ((emit c).rights::ns) (j+1) i
  | skip {a r ns j i : _} : Born a r ns j i → Born a (none::r) (fixed zero zero::ns) (j+1) i
  | select {a r ns j i : _} (mask : Yuta.Memory.ReadsAt) : Born a r ns j i → Born a (selectEnv mask r) ns j i

theorem Born.origin (p : Born a r ns j i) : Origin a r (routes ns) j i := by
  induction p with
  | here ord st arg eq fresh sz => exact born ord (selectedLow st) arg eq fresh sz
  | select m _ ih => exact project ih m
  | step c _ paid input ev sz p ord sorted link ih =>
    exact forward c paid input ev sz p ord sorted link ih
  | skip _ ih => exact absent ih

def staticPlan (q : Output) (r : Rho) (bs : Blocks) (rest : Stack)
    (ns : List Need) (owned : List Nat) := plan q r bs rest (routes ns) owned

theorem staticOK (ok : Ready (D := D) c u tree σ b r a bs rest store H L)
    {owned : List Nat} {loc : Nat → Nat} (nd : (owned.map loc).Nodup)
    (live : ∀ j ∈ owned, Has store (loc j) ∧ Born a r ns j (loc j) ∧ Arena.Below rest (loc j)) :
    Safe (staticPlan (emit c) r bs rest ns owned) loc D.sig (UK3.run σ t) store rest :=
  runPlan ok nd fun j mem =>
    let e := live j mem
    ⟨e.1,e.2.1.origin.2,before ok.order e.2.2⟩

-- Two equal, closed, well-typed pairs may have different identities.
-- Even a fully demanded Stock cannot recover their exact aliasing from σ.
namespace Limit
def sig : Param.Sig := {}
def ty := Expr.sigma .index .index (.univ 1) (.univ 1)
def value := Expr.pack ty (.univ 0) (.univ 0)
def obj := Object.pair .index .index []
def world : Book := ⟨[obj,obj],fun _ => value,fun _ => ty⟩
def ctx : Ctx := [⟨reuse,ty⟩,⟨reuse,ty⟩]
def rho (k : Nat) : Rho := [some (loan k),some (loan 0)]
def used : Yuta.Memory.ReadsAt := fun j => decide (j < 2)
def sub : UK3.Sub := fun _ => value
def hist : History := [(.pair,[]),(.pair,[])]

theorem typed : Param.Types sig [] value ty :=
  .pack (.sigma .univ .univ) (.refl _)
    (.cons (by simp [UK2.subst,UK2.mapVars]; exact .univ)
      (.cons (by simp [UK2.subst,UK2.mapVars]; exact .univ) .nil))

theorem sound : SoundBook sig world := by
  intro i o get
  have h := List.mem_of_getElem? get
  simp [world] at h
  subst o
  exact ⟨.pair (.refl _) (.skip rfl (.skip rfl .nil)),typed⟩

theorem ptr (k : Nat) (lt : k < 2) : Points world (.ptr k) value :=
  ⟨Says.address,fun j eq => by cases eq; exact lt⟩
theorem allow (k : Nat) : Allows (shareAt sig world.ty) reuse (.ptr k) := by
  intro _ i _
  exact ⟨ty,.refl,by simp [ty,copies]⟩
theorem bound (k : Nat) (lt : k < 2) : Bound sig world reuse value (some (loan k)) :=
  .keep rfl (ptr k lt) (allow k)

theorem stocked (k : Nat) (lt : k < 2) (u : Uses) : Stock sig world ctx sub (rho k) u used := by
  refine ⟨rfl,?_⟩
  intro j h
  have small : j < 2 := of_decide_eq_true h
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl
  · exact ⟨loan k,⟨reuse,ty⟩,rfl,rfl,rfl,rfl,ptr k lt,allow k,by intro e; cases e⟩
  · exact ⟨loan 0,⟨reuse,ty⟩,rfl,rfl,rfl,rfl,ptr 0 (by decide),allow 0,by intro e; cases e⟩

theorem noExact (u : Uses) :
    ¬∃ decideAlias : UK3.Sub → Bool, ∀ k,
      SoundBook sig world → Bound sig world reuse value (some (loan k)) →
      Stock sig world ctx sub (rho k) u used →
      (decideAlias sub = true ↔ Flow.ReadsAt hist [loan k] 0) := by
  rintro ⟨f,test⟩
  have yes := (test 0 sound (bound 0 (by decide)) (stocked 0 (by decide) u)).mpr
    (.root (by simp [loan,vals]))
  have no := (test 1 sound (bound 1 (by decide)) (stocked 1 (by decide) u)).mp yes
  rcases WalkEmit.Return.outerOrField no with eq|⟨_,_,hit,seen⟩
  · contradiction
  · simp [hist] at hit
    obtain ⟨_,mem,_⟩ := Lifetime.root seen
    simp_all
end Limit
#print axioms bind
#print axioms staticOK
#print axioms automaticOK
#print axioms Limit.noExact
end StockRoute
