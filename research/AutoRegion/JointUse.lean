import JointOwnership
import RuleMemory

/-! Typed support and physical replacement. The graph projection below
is only a logical interpretation of the very same array. -/
namespace AutoRegion.Joint
open UK2 UK3 OneContext Surface.Machine
open IssuedMemory (Fits Mem Permits)
open Research.Ownership (Rights Trace Valid)
open Regions (Ref)

variable {h s : Store} {g : List Value} {ps : List Ptr} {u v w : Uses}
  {i z : Nat} {P S : Scope} {m : Mem} {a f : Rights}

def support (u : Uses) (i : Nat) := (u i).get 1 != 0

def RepOn (h : Store) (g : List Value) (ps : List Ptr) (u : Uses) :=
  ∀ j, used u j → Rep h (g[j]?.getD .absent) (ps[j]?.getD none)

theorem Many.onUses (r : Many h g ps) (u : Uses) : RepOn h g ps u :=
  fun j _ => r.slot j

theorem RepOn.split : RepOn h g ps (plus u v) ↔ RepOn h g ps u ∧ RepOn h g ps v := by
  refine ⟨fun r => ⟨fun j d => r j d.left,fun j d => r j d.right⟩,?_⟩
  rintro ⟨x,y⟩ j d
  by_cases l : (u j).get 1 = 0
  · exact y j fun e => d (by change (u j).get 1 + (v j).get 1 = 0; rw [l,e]; rfl)
  · exact x j l

-- σ acts on addresses, F on source demands. No order, arithmetic or
-- injectivity of σ is needed for value preservation. Ownership remains
-- a separate obligation: this theorem cannot mint a ticket.
theorem RepOn.rename {σ : Nat → Nat} {live : Ptr → Prop}
    (r : RepOn h g ps u) (change : Relocates σ h s live)
    (roots : ∀ j, used u j → live (ps[j]?.getD none)) :
    RepOn s g (ps.map (Option.map σ)) u := by
  intro j d
  have transported := (r j d).rename (σ := σ) (live := live) change (roots j d)
  rw [List.getElem?_map]
  cases e : ps[j]? <;> rw [e] at transported <;> exact transported

theorem RepOn.within (r : RepOn h g ps u) (le : Within v u) : RepOn h g ps v := by
  intro j d
  exact r j fun z => d (((le j 1).2 (by rw [z]; decide)).trans z)

theorem RepOn.substitute {D : Fams} {t out : Expr} {F : Uses → Uses}
    (T : Table D) {A : Expr} {paid : Uses} (issued : TermOK D S t A paid) (bounds : Bounds D S F)
    (steps : Star (S.at_ t) out) (env : RepOn h g ps (F paid)) :
    Param.Types D.sig S.ctx out (S.at_ A) ∧
    ∃ bill, Param.Spends (Param.flat D.sig) S.ctx out bill ∧
      Within bill (F paid) ∧ Param.Budget (Param.frame D.sig S.ctx) bill ∧
      ∀ {s : Store} {σ : Nat → Nat} {live : Ptr → Prop}, Relocates σ h s live →
        (∀ j, used bill j → live (ps[j]?.getD none)) →
        ∀ left right, bill = plus left right →
          RepOn s g (ps.map (Option.map σ)) left ∧ RepOn s g (ps.map (Option.map σ)) right := by
  obtain ⟨ty,bill,sp,le,cap⟩ := IssuedMemory.substituted T issued bounds steps
  refine ⟨ty,bill,sp,le,cap,?_⟩
  intro s σ live change roots left right parts
  have both := (env.within le).rename (σ := σ) (live := live) change roots
  rw [parts] at both
  exact RepOn.split.mp both

theorem RepOn.move {live : Ptr → Prop} (r : RepOn h g ps u) (keep : Preserves h s live)
    (roots : ∀ j, used u j → live (ps[j]?.getD none)) : RepOn s g ps u :=
  fun j d => (r j d).move (live := live) keep (roots j d)
-- The continuation may also shrink a whole suffix over dead slots.
-- Only the live roots need to fit, regardless of their aliases.
theorem RepOn.shrink (r : RepOn h g ps u) {n : Nat} (base : Closed (h.shrink n))
    (bounds : ∀ j, used u j → limit (ps[j]?.getD none) ≤ n) :
    RepOn (h.shrink n) g ps u :=
  fun j d => (r j d).cut base (bounds j d)

private theorem manyOf {g : List Value} {ps : List Ptr}
    (len : g.length = ps.length) (r : ∀ j : Nat, Rep h (g[j]?.getD .absent) (ps[j]?.getD none)) :
    Many h g ps := by
  induction g generalizing ps with
  | nil => cases ps <;> first | exact .nil | contradiction
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps => exact .cons (r 0) (ih (Nat.succ.inj len) fun i => r (i+1))

abbrev ref (i : Nat) : Ref := ⟨0,i⟩
def slots (ps : List Ptr) : IssuedMemory.Env := fun j => (ps[j]?.getD none).map ref
def payload (z : Nat) (b : Box) : Regions.Node :=
  ⟨z,b.children.filterMap (Option.map ref)⟩

def graph (h : Store) : Regions.Heap := fun p =>
  if p.depth = 0 then h[p.slot]?.map (payload p.slot) else none

abbrev Layout (P : Scope) (ps : List Ptr) (u : Uses) (h : Store) (m : Mem) (a f : Rights) :=
  Fits P (slots ps) Ref.slot u (graph h) m a f

private abbrev lin : YutaUsage.Mode := .pass .linear

-- Exclusion of indirect aliases is exactly Fits.fields, including the
-- captured environment of a closure. No new scan of boxes or code.
theorem outside (fit : Layout P ps u h m a f) (l : P.names[i]? = some lin)
    (d : used u i) (atSlot : ps[i]?.getD none = some z)
    (same : ∀ j : Nat, j ≠ z → s[j]? = h[j]?) :
    Preserves h s (fun p => p ≠ some z) ∧
    ∀ j, used u j → j ≠ i → ps[j]?.getD none ≠ some z := by
  have e : slots ps i = some (ref z) := by simp [slots,atSlot]
  constructor
  · intro j b load ne
    refine ⟨(same j (fun eq => ne (congrArg some eq))).trans load,?_⟩
    rintro _ mem rfl
    have atJ : graph h (ref j) = some ⟨j,b.children.filterMap (Option.map ref)⟩ :=
      by simp [graph,load,payload]
    exact fit.fields _ _ atJ (ref z) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
      ⟨i,ref z,l,d,e,rfl⟩
  · intro j r ne hit
    exact ne (fit.privateRoot _ _ l d e j (ref z) r (by simp [slots,hit]) rfl)

-- The old slot itself need not be represented at the continuation.
theorem RepOn.after (r : RepOn h g ps u) (fit : Layout P ps u h m a f)
    (l : P.names[i]? = some lin) (part : u = plus v w) (last : Last u i)
    (paid : used v i) (atSlot : ps[i]?.getD none = some z)
    (same : ∀ j : Nat, j ≠ z → s[j]? = h[j]?) : RepOn s g ps w := by
  have sub (j) (d : used w j) : used u j := part.symm ▸ d.right (u := v)
  obtain ⟨keep,other⟩ := outside fit l (part.symm ▸ paid.left (v := w)) atSlot same
  exact (RepOn.split.mp (part ▸ r)).2.move (live := fun p => p ≠ some z) keep
    fun j d => other j (sub j d) fun eq => by subst j; exact d (last _ _ part paid).2

-- The store is dense again before the continuation starts. The two
-- ownership steps are proof-only. The actual update is one array write.
def replace (h : Store) (z : Nat) (b : Box) := h.setIfInBounds z b

theorem replace_other (h : Store) (z : Nat) (b : Box) :
    ∀ j : Nat, j ≠ z → (replace h z b)[j]? = h[j]? := by
  intro j ne
  simp [replace,Ne.symm ne]

open Research.Ownership (put alloc write)

def renewed (m : Mem) (z : Nat) := write (Research.Ownership.free m z) z z
def renew (m : Mem) (a : Rights) (z : Nat) := put (put a z none) z (some ((m z).gen+1))

private theorem refill (m : Mem) (z : Nat) (a : Rights) : alloc (Research.Ownership.free m z) (put a z none) z z =
      some (renewed m z,renew m a z) := by
  simp [alloc,Research.Ownership.free,Research.Ownership.put,renewed,write,renew]

theorem exchange (fit : Layout P ps u h m a f) (back : Backed h m)
    (l : P.names[i]? = some lin) (paid : used u i) (e : ps[i]?.getD none = some z) (b : Box) :
    z < h.size ∧ (replace h z b)[z]? = some b ∧
    Trace m a (renewed m z) (renew m a z) ∧ Backed (replace h z b) (renewed m z) ∧
    Valid (renewed m z) (renew m a z) f ∧ renew m a z z ≠ a z := by
  have atI : slots ps i = some (ref z) := by simp [slots,e]
  obtain ⟨k,ticket⟩ := (fit.assigned z).mpr
    ⟨i,ref z,l,paid,atI,rfl⟩
  obtain ⟨gen,_,present⟩ := Research.Ownership.current fit.valid ticket
  have lt : z < h.size := by
    rw [back] at present
    split at present <;> first | assumption | contradiction
  have step := refill m z a
  obtain ⟨ok,_,fresh⟩ := Research.Ownership.reuse fit.valid ticket step
  refine ⟨lt,by simp [replace,lt],.more (.dispose ticket) (.more (.issue step) .done),
    ?_,ok,by rw [ticket]; exact fresh⟩
  intro j
  by_cases eq : j = z
  · subst j; simp [replace,renewed,write,Research.Ownership.put,lt]
  · simp [replace,renewed,write,Research.Ownership.free,Research.Ownership.put,eq,back j]

-- Reuse the checker's support. This is a list of static slot choices,
-- not a predicate on addresses. The value projection exists only in proofs.
def plan (n : Nat) (u : Uses) : List (Option Nat) :=
  List.ofFn fun i : Fin n => if support u i then some i.val else none

def project {α : Type} (empty : α) (choices : List (Option Nat)) (xs : List α) :=
  choices.map fun j => (j.bind fun i => xs[i]?).getD empty

local instance (u : Uses) (j : Nat) : Decidable (used u j) := by unfold used; infer_instance

theorem projected {α : Type} (empty : α) (n : Nat) (u : Uses) (xs : List α) (j : Nat) :
    (project empty (plan n u) xs)[j]? =
      if j < n then some (if used u j then xs[j]?.getD empty else empty) else none := by
  have test : support u j = true ↔ used u j := by simp [support,used]
  simp only [project,plan,List.getElem?_map,List.getElem?_ofFn]
  split
  · simp only [Option.map_some,test]
    split <;> rfl
  · rfl

theorem RepOn.project (r : RepOn h g ps u) (n : Nat) :
    Many h (Joint.project .absent (plan n u) g) (Joint.project none (plan n u) ps) := by
  apply manyOf (by simp [Joint.project])
  intro j
  rw [projected,projected]
  split
  · split
    · exact r j (by assumption)
    · exact .absent
  · exact .absent

-- The support projection stores only roots paid for by the same bill.
theorem projectedRoot {n z : Nat}
    (mem : some z ∈ Joint.project none (plan n u) ps) :
    ∃ i, used u i ∧ ps[i]?.getD none = some z := by
  obtain ⟨i,atPos⟩ := List.mem_iff_getElem?.mp mem
  change (Joint.project none (plan n u) ps)[i]? = some (some z) at atPos
  rw [projected] at atPos
  split at atPos <;> try contradiction
  split at atPos
  · rename_i d
    exact ⟨i,d,Option.some.inj atPos⟩
  · cases atPos

variable {D : Fams} {live : List Bool} {t T ty : Expr} {c : Code} {ρ : UK3.Sub}
-- Capture from a reusable lambda already excludes all locally owned
-- roots. In particular the closure can be built in any consumed slot,
-- without proving an address inequality for each captured value.
theorem RepOn.reusable {body : Code} (r : RepOn h g ps u)
    (fit : Layout P ps u h m a f) (perm : Permits P S)
    (part : u = plus v w) (cap : Capture S.frame w) (dest : Nat) :
    let mask := plan S.names.length w
    let box := Box.fn (Joint.project none mask ps) body
    Shell h (.fn (Joint.project .absent mask g) body) box ∧
      ∀ q ∈ (payload dest box).edges, a q.slot = none := by
  refine ⟨.fn ((RepOn.split.mp (part ▸ r)).2.project _),?_⟩
  intro q edge
  obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp edge
  cases p with
  | none => contradiction
  | some z =>
    obtain ⟨i,d,hit⟩ := projectedRoot (n := S.names.length) (u := w) (ps := ps) mem
    have fromSlot : slots ps i = some q := by unfold slots; rw [hit]; exact eq
    apply (fit.external (part.symm ▸ d.right (u := v)) fromSlot ?_).1
    intro l
    exact d (LinearMemory.noCapture cap (b := ⟨lin,.univ 0⟩)
      (by simp [Scope.frame,perm i l]) rfl)


theorem projectFrame (fr : Frame D true live g S ρ (Asked S t u)) :
    Frame D true live (project .absent (plan S.names.length u) g) S ρ (Asked S t u) := by
  refine ⟨?_,fr.typed,?_,?_⟩
  · intro j x e
    rw [projected] at e
    split at e <;> try contradiction
    split at e
    · cases q : g[j]? with
      | some y => rw [q] at e; cases e; exact fr.loose _ _ q
      | none => rw [q] at e; cases e; exact .absent
    · cases e; exact .absent
  · intro j on ask
    exact ⟨(fr.slot j on ask).1,by simpa [project,plan] using ask.2.2⟩
  · intro j x on ask e
    rw [projected,ite_eq_left ask.2.2,ite_eq_left ask.1,
      List.getElem?_eq_getElem (fr.slot j on ask).2] at e
    cases e
    exact fr.full j _ on ask (List.getElem?_eq_getElem (fr.slot j on ask).2)

theorem RepOn.resume (r : RepOn h g ps u) (base : Closed h) (back : Backed h m) (ok : Valid m a f)
    (fr : Frame D true live g S ρ (Asked S t u)) (ad : Admit D S true t u)
    (ready : Param.Ready D.sig) (atT : place (UK3.run ρ ∘ S.sub) t = T)
    {fuel : Nat} (gen : genAt (families D.sig) fuel S.sub live t = .ok c) (typed : Param.Types D.sig [] T ty) :
    let bl := plan S.names.length u
    let args := Joint.project none bl ps
    ∃ x, Holds D true x T ∧ ∃ n, ∀ k ≥ n,
      evalAt k (Joint.project .absent bl g) c = .ok x ∧
      Result h m a f x ((eval k args c).run h) (Joint.run k args c h) :=
  liftRuns ((allAt ready.tidy (Param.rawSN ready .nil typed).below.transGen).1 _ _ _ _ _ _ _ _ _ _ atT gen typed ad (projectFrame fr)) (r.project _) base back ok

-- Closure is already part of the logical layout. In particular, it
-- requires no dynamic check on the order of the addresses.
theorem layoutClosed (fit : Layout P ps u h m a f) : Closed h := by
  intro j b load p mem
  cases p with
  | none => exact Nat.zero_le _
  | some k =>
    have atJ : graph h (ref j) = some (payload j b) := by simp [graph,load]
    obtain ⟨_,node,e⟩ := fit.ok _ _ atJ (ref k) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
    change h[k]?.map (payload k) = some node at e
    obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp e
    exact (Array.getElem?_eq_some_iff.mp read).choose

theorem Shell.closed {x b} (new : Shell h x b) (base : Closed h) (z : Nat) :
    Closed (replace h z b) := by
  intro j box read
  simp only [replace,Array.size_setIfInBounds]
  by_cases eq : j = z
  · subst j
    rw [replace,Array.getElem?_setIfInBounds] at read
    simp only [ite_true] at read
    split at read <;> cases read
    exact new.bound
  · exact base ((replace_other h z b j eq).symm.trans read)

private theorem distinct (fit : Layout P ps u h m a f) (l : P.names[i]? = some lin)
    (read : used u i) (atSlot : ps[i]?.getD none = some z) {b : Box}
    (shared : ∀ q ∈ (payload z b).edges, a q.slot = none) :
    ∀ p ∈ b.children, p ≠ some z := by
  rintro _ child rfl
  have eq := shared (ref z) (List.mem_filterMap.mpr ⟨_,child,rfl⟩)
  obtain ⟨_,owned⟩ := (fit.assigned z).mpr
    ⟨i,ref z,l,read,by simp [slots,atSlot],rfl⟩
  cases eq.symm.trans owned

theorem RepOn.cons {x p d} (r : RepOn h g ps w) (new : Rep h x p) :
    RepOn h (x::g) (p::ps) (UK3.push d w) := by
  rintro (_|j) read
  · exact new
  · exact r j read

-- The new value is supplied as the newest binding. Other slots keep
-- their indices under the binder. In particular a dead old alias may
-- share the new address but will not be captured.
theorem recycle {x : Value} {b : Box} {d : YutaUsage.D}
    (r : RepOn h g ps u) (fit : Layout P ps u h m a f) (back : Backed h m)
    (l : P.names[i]? = some lin) (part : u = plus v w) (last : Last u i)
    (paid : used v i) (atSlot : ps[i]?.getD none = some z)
    (new : Shell h x b) (shared : ∀ q ∈ (payload z b).edges, a q.slot = none) :
    Trace m a (renewed m z) (renew m a z) ∧ renew m a z z ≠ a z ∧
    Valid (renewed m z) (renew m a z) f ∧ Backed (replace h z b) (renewed m z) ∧
    RepOn (replace h z b) (x::g) (some z::ps) (UK3.push d w) := by
  have read : used u i := part.symm ▸ paid.left (v := w)
  obtain ⟨_,load,step,bk,ok,ne⟩ := exchange fit back l read atSlot b
  have keep : Preserves h (replace h z b) (fun p => p ≠ some z) := (outside fit l read atSlot (replace_other h z b)).1
  exact ⟨step,ne,ok,bk,(r.after fit l part last paid atSlot (replace_other _ _ b)).cons
    (new.place (live := fun p => p ≠ some z) load keep (distinct fit l read atSlot shared))⟩

-- The executable boundary takes only the already selected slot and
-- static capture plan. No search for aliases, free cells or references.
def continueAt (i : Nat) (b : Box) (bl : List (Option Nat)) (ps : List Ptr)
    (h : Store) (n : Nat) (c : Code) : E (Ptr × Store) := do
  let some z := ps[i]?.getD none | throw "missing operand"
  Joint.run n (project none bl (some z::ps)) c (replace h z b)

-- Direct app/split/elim. The operand has been read and its fields saved.
-- The next construction has a fresh representation and the continuation
-- is typed under the updated binder with the original residual demand.
theorem issuedContinue {S₀ : Scope} {t₀ : Expr} {x : Value} {b : Box} {d : YutaUsage.D}
    {A : Expr} {paid : Uses} (issued : TermOK D S₀ t₀ A paid) (perm : Permits P S₀) (pick : P.consume t₀ = some i)
    (r : RepOn h g ps paid) (fit : Layout P ps paid h m a f)
    (back : Backed h m) (atSlot : ps[i]?.getD none = some z)
    (new : Shell h x b) (shared : ∀ q ∈ (payload z b).edges, a q.slot = none)
    (fr : Frame D true live (x::g) S ρ (Asked S t (UK3.push d (S₀.remaining t₀ paid))))
    (ad : Admit D S true t (UK3.push d (S₀.remaining t₀ paid))) (ready : Param.Ready D.sig)
    (atT : place (UK3.run ρ ∘ S.sub) t = T)
    {fuel : Nat} (gen : genAt (families D.sig) fuel S.sub live t = .ok c) (typed : Param.Types D.sig [] T ty) :
    let bl := plan S.names.length (UK3.push d (S₀.remaining t₀ paid))
    let args := project none bl (some z::ps)
    Trace m a (renewed m z) (renew m a z) ∧ renew m a z z ≠ a z ∧
    ∃ y, Holds D true y T ∧ ∃ n, ∀ k ≥ n,
      evalAt k (project .absent bl (x::g)) c = .ok y ∧
      Result (replace h z b) (renewed m z) (renew m a z) f y
        ((eval k args c).run (replace h z b)) (continueAt i b bl ps h k c) := by
  have hit : S₀.consume t₀ = some i := perm.pick pick
  have part := issued.partition
  rw [hit] at part
  have read : used (delta i) i := by simp [used,delta]
  obtain ⟨tr,ne,ok,bk,env⟩ := recycle (d := d) r fit back (Scope.consume_iff.mp pick).2
    part (issued.consumption hit).1 read atSlot new shared
  refine ⟨tr,ne,?_⟩
  unfold continueAt
  rw [atSlot]
  exact env.resume (new.closed (layoutClosed fit) z) bk ok fr ad ready atT gen typed

open AutoRegion.Authority (erase)
open IssuedMemory (placed target retire residual)

theorem graph_replace (lt : z < h.size) (b : Box) :
    graph (replace h z b) =
      Regions.add (erase (graph h) (fun p => some z = some p.slot)) (ref z) (payload z b) := by
  funext p
  rcases p with ⟨_|d,j⟩
  · by_cases eq : j = z
    · subst j; simp [graph,replace,ref,Regions.add,lt]
    · simp [graph,ref,Regions.add,erase,eq,Ne.symm eq,replace_other h z b j eq]
  · simp [graph,ref,Regions.add,erase]

-- Children already loaded through any field or capture never demand
-- an exclusive root ticket. This discharges the premise of nextLayout.
theorem fieldShared (fit : Layout P ps u h m a f) {j : Nat} {b : Box}
    (load : h[j]? = some b) {p} (child : p ∈ (payload j b).edges) : a p.slot = none := by
  cases e : a p.slot with
  | none => rfl
  | some k =>
    exact (fit.fields (ref j) (payload j b) (by simp [graph,load]) p child
      ((fit.assigned _).mp ⟨k,e⟩)).elim

-- Recover the physical invariant for another local rule, using the
-- existing discharge and fresh lemmas instead of reproving separation.
theorem nextLayout {x : Value} {S₀ : Scope} {t₀ : Expr} {b : Box} {d : YutaUsage.D}
    {A : Expr} {paid : Uses} (issued : TermOK D S₀ t₀ A paid) (perm : Permits P S₀) (pick : P.consume t₀ = some i)
    (fit : Layout P ps paid h m a f) (atSlot : ps[i]?.getD none = some z)
    (new : Shell h x b) (shared : ∀ q ∈ (payload z b).edges, a q.slot = none)
    (names : S.names = lin :: P.names) (useHead : d.get 1 ≠ 0) :
    Layout S (some z::ps) (UK3.push d (S₀.remaining t₀ paid)) (replace h z b)
      (renewed m z) (renew m a z) f := by
  have paidSlot : used paid i := by
    rw [issued.partition,show S₀.consume t₀ = some i from perm.pick pick]
    exact used.left (by simp [used,delta])
  have inSlot : slots ps i = some (ref z) := by simp [slots,atSlot]
  obtain ⟨q,read⟩ := fit.live i _ paidSlot inSlot
  have lt : z < h.size := by
    change (h[z]?).map (payload z) = some q at read
    obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp read
    exact (Array.getElem?_eq_some_iff.mp e).choose
  have hit : target (P.consume t₀) (placed (slots ps) Ref.slot) = some z := by
    simp [target,pick,placed,inSlot]
  have old := (fit.discharge (t := t₀) perm issued.partition
    (fun _ l => linearLast issued.budget l)).1
  rw [hit] at old
  have env : slots (some z :: ps) = IssuedMemory.push (some (ref z)) (slots ps) := by
    funext j; cases j <;> rfl
  unfold Layout
  rw [env,graph_replace lt]
  apply old.fresh (v := UK3.push d (S₀.remaining t₀ paid)) (n := payload z b) names useHead
  · exact refill m z a
  intro q mem
  have noTicket := shared q mem
  obtain ⟨p,d,eq⟩ := List.mem_filterMap.mp mem
  cases p with
  | none => contradiction
  | some j =>
    cases eq
    have pre : j < h.size := new.bound _ d
    have ne : j ≠ z := fun e => distinct fit (Scope.consume_iff.mp pick).2 paidSlot atSlot
      shared _ d (congrArg some e)
    refine ⟨Nat.le_refl _,⟨payload j h[j],?_⟩,?_⟩
    · simp [erase,graph,Ne.symm ne,Array.getElem?_eq_getElem pre]
    · change put a z none j = none
      simpa [Research.Ownership.put,ne] using noTicket

#print axioms RepOn.substitute
#print axioms RepOn.reusable
#print axioms RepOn.shrink
#print axioms RepOn.after
#print axioms nextLayout
#print axioms RepOn.resume
#print axioms issuedContinue
end AutoRegion.Joint
