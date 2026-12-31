import JointOwnership
import RuleMemory

/-! Typed support and physical replacement. The graph projection below
is only a logical interpretation of the very same array. -/
namespace AutoRegion.Joint
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open IssuedMemory (Fits Mem Permits)
open Research.Ownership (Rights Trace Valid)
open Regions (Ref)

variable {h s : Store} {g : List Value} {ps : List Ptr} {u v w : Uses}
  {i z : Nat} {P S : Scope} {m : Mem} {a f : Rights}

def RepOnFor {B : Type} (valid : B → Prop) (h : Array (BoxOf B))
    (g : List (WithBody B)) (ps : List Ptr) (u : Uses) :=
  ∀ j, used u j → RepFor valid h (g[j]?.getD .absent) (ps[j]?.getD none)

theorem ManyFor.onUses {B : Type} {valid : B → Prop} {h g}
    (r : ManyFor valid h g ps) (u : Uses) : RepOnFor valid h g ps u :=
  fun j _ => r.slot j

def remainingRoots (ps : List Ptr) (cost : Uses) (p : Ptr) :=
  ∃ j, used cost j ∧ ps[j]?.getD none = p

/-- One live use per suspended operand, newest binder first.
The demand is proof data, independent of the pointer values. -/
def waiting (qs : List Ptr) (u : Uses) := qs.foldr (fun _ => Yuta.Metatheory.push 1) u

theorem remainingRoots.waiting_iff {qs : List Ptr} {p : Ptr} :
    remainingRoots (qs ++ ps) (waiting qs u) p ↔ remainingRoots ps u p ∨ p ∈ qs := by
  induction qs with
  | nil => simp [waiting]
  | cons q qs ih =>
    change remainingRoots (q::(qs ++ ps)) (Yuta.Metatheory.push 1 (waiting qs u)) p ↔ _
    rw [List.mem_cons]
    constructor
    · rintro ⟨_|j,d,e⟩
      · exact .inr (.inl (show q = p from e).symm)
      · exact (ih.mp ⟨j,d,e⟩).imp_right Or.inr
    · rintro (d | rfl | d)
      · obtain ⟨j,l,e⟩ := ih.mpr (.inl d)
        exact ⟨j+1,l,e⟩
      · exact ⟨0,by change YutaUsage.Q.once ≠ .none; decide,rfl⟩
      · obtain ⟨j,l,e⟩ := ih.mpr (.inr d)
        exact ⟨j+1,l,e⟩

theorem Retains.right {B : Type} {h s : Array (BoxOf B)}
    (step : Retains (remainingRoots ps (plus u v)) h s) :
    Retains (remainingRoots ps v) h s := by
  apply step.restrict
  rintro _ ⟨j,d,e⟩
  exact ⟨j,d.right,e⟩

theorem Retains.onUses {B : Type} {valid : B → Prop} {h s g} {cost : Uses} (step : Retains (remainingRoots ps cost) h s)
    (env : RepOnFor valid h g ps cost) : RepOnFor valid s g ps cost :=
  fun j d => step.one ⟨j,d,rfl⟩ (env j d)

abbrev RepOn := RepOnFor (fun _ : Code => True)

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
    (T : Table D) (issued : Issued D S t) (bounds : Bounds D S F)
    (steps : Star (S.at_ t) out) (env : RepOn h g ps (F issued.cost.den)) :
    Yuta.Typing.Types D.sig S.ctx out issued.ty ∧
    ∃ bill, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) S.ctx out bill ∧
      Within bill (F issued.cost.den) ∧ Yuta.Typing.Budget (Yuta.Typing.frame D.sig S.ctx) bill ∧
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

abbrev ref (i : Nat) : Ref := ⟨0,i⟩
def slots (ps : List Ptr) : IssuedMemory.Env := fun j => (ps[j]?.getD none).map ref
/- Ownership sees only outgoing pointers, including closure captures. -/
namespace Cells
variable {α : Type}
def payload (edges : α → List Ptr) (z : Nat) (b : α) : Regions.Node :=
  ⟨z,(edges b).filterMap (Option.map ref)⟩

def graph (edges : α → List Ptr) (h : Array α) : Regions.Heap := fun p =>
  if p.depth = 0 then h[p.slot]?.map (payload edges p.slot) else none

abbrev Layout (edges : α → List Ptr) (P : Scope) (ps : List Ptr) (u : Uses)
    (h : Array α) (m : Mem) (a f : Rights) :=
  Fits P (slots ps) Ref.slot u (graph edges h) m a f
end Cells

abbrev payload := Cells.payload (@BoxOf.children Code)
abbrev graph := Cells.graph (@BoxOf.children Code)
abbrev Layout := Cells.Layout (@BoxOf.children Code)

-- Exclusion of indirect aliases is exactly Fits.fields, including the
-- captured environment of a closure. No new scan of boxes or code.
namespace Cells
variable {α : Type} {edges : α → List Ptr} {h s : Array α}
theorem outside (fit : Layout edges P ps u h m a f) (l : P.names[i]? = some lin)
    (d : used u i) (atSlot : ps[i]?.getD none = some z)
    (same : ∀ j : Nat, j ≠ z → s[j]? = h[j]?) :
    (∀ {j : Nat} {b}, h[j]? = some b → some j ≠ some z →
      s[j]? = some b ∧ ∀ p ∈ edges b, p ≠ some z) ∧
    ∀ j, used u j → j ≠ i → ps[j]?.getD none ≠ some z := by
  have e : slots ps i = some (ref z) := by simp [slots,atSlot]
  constructor
  · intro j b load ne
    refine ⟨(same j (fun eq => ne (congrArg some eq))).trans load,?_⟩
    rintro _ mem rfl
    have atJ : graph edges h (ref j) = some ⟨j,(edges b).filterMap (Option.map ref)⟩ :=
      by simp [graph,load,payload]
    exact fit.fields _ _ atJ (ref z) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
      ⟨i,ref z,l,d,e,rfl⟩
  · intro j r ne hit
    exact ne (fit.privateRoot _ _ l d e j (ref z) r (by simp [slots,hit]) rfl)
end Cells

theorem outside (fit : Layout P ps u h m a f) (l : P.names[i]? = some lin)
    (d : used u i) (atSlot : ps[i]?.getD none = some z)
    (same : ∀ j : Nat, j ≠ z → s[j]? = h[j]?) :
    Preserves h s (fun p => p ≠ some z) ∧
    ∀ j, used u j → j ≠ i → ps[j]?.getD none ≠ some z :=
  Cells.outside (edges := BoxOf.children) fit l d atSlot same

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
def replace {α : Type} (h : Array α) (z : Nat) (b : α) := h.setIfInBounds z b

theorem replace_other {α : Type} (h : Array α) (z : Nat) (b : α) :
    ∀ j : Nat, j ≠ z → (replace h z b)[j]? = h[j]? := by
  intro j ne
  simp [replace,Ne.symm ne]

open Research.Ownership (write)
export IssuedMemory (renew)

def renewed (m : Mem) (z : Nat) := write (Research.Ownership.free m z) z z

namespace Cells
variable {α : Type} {edges : α → List Ptr} {h s : Array α}
theorem backed_replace (back : BackedSize h.size m) (lt : z < h.size) (b : α) :
    BackedSize (replace h z b).size (renewed m z) := by
  intro j
  by_cases eq : j = z
  · subst j; simp [replace,renewed,write,Research.Ownership.put,lt]
  · simp [replace,renewed,write,Research.Ownership.free,Research.Ownership.put,eq,back j]

theorem exchange (fit : Layout edges P ps u h m a f) (back : BackedSize h.size m)
    (l : P.names[i]? = some lin) (paid : used u i) (e : ps[i]?.getD none = some z) (b : α) :
    z < h.size ∧ (replace h z b)[z]? = some b ∧
    Trace m a (renewed m z) (renew m a z) ∧ BackedSize (replace h z b).size (renewed m z) ∧
    Valid (renewed m z) (renew m a z) f ∧ renew m a z z ≠ a z := by
  have atI : slots ps i = some (ref z) := by simp [slots,e]
  obtain ⟨k,ticket⟩ := (fit.assigned z).mpr
    ⟨i,ref z,l,paid,atI,rfl⟩
  obtain ⟨gen,_,present⟩ := Research.Ownership.current fit.valid ticket
  have lt : z < h.size := by
    rw [back] at present
    split at present <;> first | assumption | contradiction
  have step := IssuedMemory.refill m a z z
  obtain ⟨ok,_,fresh⟩ := Research.Ownership.reuse fit.valid ticket step
  refine ⟨lt,by simp [replace,lt],.more (.dispose ticket) (.more (.issue step) .done),
    backed_replace back lt b,ok,by rw [ticket]; exact fresh⟩
end Cells

-- Reuse the checker's support. This is a list of static slot choices,
-- not a predicate on addresses. The value projection exists only in proofs.
def plan (n : Nat) (u : Uses) : List (Option Nat) :=
  List.ofFn fun i : Fin n => if Bridge.support u i then some i.val else none

def project {α : Type} (empty : α) (choices : List (Option Nat)) (xs : List α) :=
  choices.map fun j => (j.bind fun i => xs[i]?).getD empty

local instance (u : Uses) (j : Nat) : Decidable (used u j) := by unfold used; infer_instance

theorem projected {α : Type} (empty : α) (n : Nat) (u : Uses) (xs : List α) (j : Nat) :
    (project empty (plan n u) xs)[j]? =
      if j < n then some (if used u j then xs[j]?.getD empty else empty) else none := by
  have test : Bridge.support u j = true ↔ used u j := by simp [Bridge.support,used]
  simp only [project,plan,List.getElem?_map,List.getElem?_ofFn]
  split
  · simp only [Option.map_some,test]
    split <;> rfl
  · rfl

-- A capture plan needs only a pointwise representation of paid names.
-- Both array representations use exactly the same selection proof.
theorem projectFor {B : Type} {g : List (WithBody B)}
    {R : WithBody B → Ptr → Prop} {E : List (WithBody B) → List Ptr → Prop}
    (absent : R .absent none) (nil : E [] [])
    (cons : ∀ {x p xs qs}, R x p → E xs qs → E (x::xs) (p::qs))
    (r : ∀ j, used u j → R (g[j]?.getD .absent) (ps[j]?.getD none)) (n : Nat) :
    E (project .absent (plan n u) g) (project none (plan n u) ps) := by
  have collect {xs : List (WithBody B)} {qs : List Ptr} (len : xs.length = qs.length)
      (atSlot : ∀ j : Nat, R (xs[j]?.getD .absent) (qs[j]?.getD none)) : E xs qs := by
    induction xs generalizing qs with
    | nil => cases qs <;> first | exact nil | contradiction
    | cons x xs ih =>
      cases qs with
      | nil => contradiction
      | cons p qs => exact cons (atSlot 0) (ih (Nat.succ.inj len) fun i => atSlot (i+1))
  apply collect (by simp [project])
  intro j
  rw [projected,projected]
  split
  · split
    · exact r j (by assumption)
    · exact absent
  · exact absent

theorem RepOn.project (r : RepOn h g ps u) (n : Nat) :
    Many h (Joint.project .absent (plan n u) g) (Joint.project none (plan n u) ps) :=
  projectFor (R := Rep h) (E := Many h) .absent .nil .cons r n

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

variable {D : Fams} {live : List Bool} {t T ty : Expr} {c : Code} {ρ : Yuta.Metatheory.Sub}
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
  refine ⟨.fn trivial ((RepOn.split.mp (part ▸ r)).2.project _),?_⟩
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
      (by simp [Scope.frame,perm i l,lin]) rfl)


theorem projectFrame {B : Type} {R : Execution B} {g : List (WithBody B)}
    (fr : FrameFor R D true live g S ρ (Asked S t u)) :
    FrameFor R D true live (project .absent (plan S.names.length u) g) S ρ (Asked S t u) := by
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

theorem emptyFrame {B : Type} {R : Execution B} :
    FrameFor R D true [] [] {} .var (Asked {} t u) := by
  refine ⟨by simp,?_,?_,by simp⟩
  · intro i b e; cases e
  · simp [Asked]

/-- Project exactly the slots charged by the derivation before running any backend. -/
theorem projectedRuns {B : Type} {R : Execution B} {g : List (WithBody B)} {body : B}
    (ready : Yuta.Typing.Ready D.sig) (typed : Yuta.Typing.Types D.sig [] T ty)
    (ad : Admit D S true t u) (fr : FrameFor R D true live g S ρ (Asked S t u))
    (atT : place (Yuta.Metatheory.run ρ ∘ S.sub) t = T)
    (gen : Generates R.ops D.sig S live t body) :
    Runs (fun n => R.eval n (project .absent (plan S.names.length u) g) body)
      (HoldsFor R D true · T) :=
  (allFor (R := R) ready.tidy (Yuta.Typing.rawSN ready .nil typed).below.transGen).1
    true live _ S ρ u t body ty atT gen typed ad (projectFrame fr)

theorem RepOn.resume (r : RepOn h g ps u) (base : Closed h) (back : Backed h m) (ok : Valid m a f)
    (fr : Frame D true live g S ρ (Asked S t u)) (ad : Admit D S true t u)
    (ready : Yuta.Typing.Ready D.sig) (atT : place (Yuta.Metatheory.run ρ ∘ S.sub) t = T)
    (gen : Emits D.sig S live t c) (typed : Yuta.Typing.Types D.sig [] T ty) :
    let bl := plan S.names.length u
    let args := Joint.project none bl ps
    ∃ x, Holds D true x T ∧ ∃ n, ∀ k ≥ n,
      evalAt k (Joint.project .absent bl g) c = .ok x ∧
      Result h m a f x ((eval k args c).run h) (Joint.run k args c h) :=
  liftRuns (projectedRuns (R := reference) ready typed ad fr atT gen) (r.project _) base back ok

-- Closure is already part of the logical layout. In particular, it
-- requires no dynamic check on the order of the addresses.
theorem Cells.closed {α : Type} {edges : α → List Ptr} {h : Array α}
    (fit : Cells.Layout edges P ps u h m a f) :
    ∀ {j : Nat} {b}, h[j]? = some b → Below (edges b) h.size := by
  intro j b load p mem
  cases p with
  | none => exact Nat.zero_le _
  | some k =>
    have atJ : Cells.graph edges h (ref j) = some (Cells.payload edges j b) := by simp [Cells.graph,load]
    obtain ⟨_,node,e⟩ := fit.ok _ _ atJ (ref k) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
    change h[k]?.map (Cells.payload edges k) = some node at e
    obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp e
    exact (Array.getElem?_eq_some_iff.mp read).choose

theorem layoutClosed (fit : Layout P ps u h m a f) : Closed h :=
  Cells.closed (edges := BoxOf.children) fit

theorem Closed.graphOK (base : Closed h) : Regions.OK (graph h) := by
  intro p n read q edge
  unfold graph Cells.graph at read
  split at read <;> try contradiction
  obtain ⟨box,load,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨ptr,child,eq⟩ := List.mem_filterMap.mp edge
  cases ptr with
  | none => contradiction
  | some j =>
    cases eq
    have lt : j < h.size := base load _ child
    exact ⟨Nat.zero_le _,payload j h[j],by simp [graph,Cells.graph,Array.getElem?_eq_getElem lt]⟩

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

namespace Cells
variable {α : Type} {edges : α → List Ptr} {h s : Array α}
theorem distinct (fit : Layout edges P ps u h m a f) (l : P.names[i]? = some lin)
    (read : used u i) (atSlot : ps[i]?.getD none = some z) {b : α}
    (shared : ∀ q ∈ (payload edges z b).edges, a q.slot = none) :
    ∀ p ∈ (edges b), p ≠ some z := by
  rintro _ child rfl
  have eq := shared (ref z) (List.mem_filterMap.mpr ⟨_,child,rfl⟩)
  obtain ⟨_,owned⟩ := (fit.assigned z).mpr
    ⟨i,ref z,l,read,by simp [slots,atSlot],rfl⟩
  cases eq.symm.trans owned
end Cells

theorem RepOnFor.cons {B : Type} {valid : B → Prop} {h g x p d}
    (r : RepOnFor valid h g ps w) (new : RepFor valid h x p) :
    RepOnFor valid h (x::g) (p::ps) (Yuta.Metatheory.push d w) := by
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
    RepOn (replace h z b) (x::g) (some z::ps) (Yuta.Metatheory.push d w) := by
  have read : used u i := part.symm ▸ paid.left (v := w)
  obtain ⟨_,load,step,bk,ok,ne⟩ := Cells.exchange (edges := BoxOf.children) fit back l read atSlot b
  have keep : Preserves h (replace h z b) (fun p => p ≠ some z) := (outside fit l read atSlot (replace_other h z b)).1
  exact ⟨step,ne,ok,bk,(r.after fit l part last paid atSlot (replace_other _ _ b)).cons
    (new.place (live := fun p => p ≠ some z) load keep (Cells.distinct (edges := BoxOf.children) fit l read atSlot shared))⟩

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
    (issued : Issued D S₀ t₀) (perm : Permits P S₀) (pick : P.consume t₀ = some i)
    (r : RepOn h g ps issued.cost.den) (fit : Layout P ps issued.cost.den h m a f)
    (back : Backed h m) (atSlot : ps[i]?.getD none = some z)
    (new : Shell h x b) (shared : ∀ q ∈ (payload z b).edges, a q.slot = none)
    (fr : Frame D true live (x::g) S ρ (Asked S t (Yuta.Metatheory.push d issued.remaining)))
    (ad : Admit D S true t (Yuta.Metatheory.push d issued.remaining)) (ready : Yuta.Typing.Ready D.sig)
    (atT : place (Yuta.Metatheory.run ρ ∘ S.sub) t = T)
    (gen : Emits D.sig S live t c) (typed : Yuta.Typing.Types D.sig [] T ty) :
    let bl := plan S.names.length (Yuta.Metatheory.push d issued.remaining)
    let args := project none bl (some z::ps)
    Trace m a (renewed m z) (renew m a z) ∧ renew m a z z ≠ a z ∧
    ∃ y, Holds D true y T ∧ ∃ n, ∀ k ≥ n,
      evalAt k (project .absent bl (x::g)) c = .ok y ∧
      Result (replace h z b) (renewed m z) (renew m a z) f y
        ((eval k args c).run (replace h z b)) (continueAt i b bl ps h k c) := by
  have hit : issued.consume = some i := perm.pick pick
  have part := issued.partition
  rw [hit] at part
  have read : used (delta i) i := by simp [used,delta]
  obtain ⟨tr,ne,ok,bk,env⟩ := recycle (d := d) r fit back (Scope.consume_iff.mp pick).2
    part (issued.consumption hit).2.1 read atSlot new shared
  refine ⟨tr,ne,?_⟩
  unfold continueAt
  rw [atSlot]
  exact env.resume (new.closed (layoutClosed fit) z) bk ok fr ad ready atT gen typed

open AutoRegion.Authority (erase)
open IssuedMemory (placed target retire residual)

namespace Cells
variable {α : Type} {edges : α → List Ptr} {h s : Array α}
theorem graph_replace (edges : α → List Ptr) (lt : z < h.size) (b : α) :
    graph edges (replace h z b) =
      Regions.add (erase (graph edges h) (fun p => some z = some p.slot)) (ref z) (payload edges z b) := by
  funext p
  rcases p with ⟨_|d,j⟩
  · by_cases eq : j = z
    · subst j; simp [graph,replace,ref,Regions.add,lt]
    · simp [graph,ref,Regions.add,erase,eq,Ne.symm eq,replace_other h z b j eq]
  · simp [graph,ref,Regions.add,erase]

-- Children already loaded through any field or capture never demand
-- an exclusive root ticket. This discharges the premise of Cells.nextLayoutOf.
theorem fieldShared (fit : Layout edges P ps u h m a f) {j : Nat} {b : α}
    (load : h[j]? = some b) {p} (child : p ∈ (payload edges j b).edges) : a p.slot = none := by
  cases e : a p.slot with
  | none => rfl
  | some k =>
    exact (fit.fields (ref j) (payload edges j b) (by simp [graph,load]) p child
      ((fit.assigned _).mp ⟨k,e⟩)).elim
end Cells

theorem graph_replace (lt : z < h.size) (b : Box) :
    graph (replace h z b) =
      Regions.add (erase (graph h) (fun p => some z = some p.slot)) (ref z) (payload z b) :=
  Cells.graph_replace BoxOf.children lt b

theorem fieldShared (fit : Layout P ps u h m a f) {j : Nat} {b : Box}
    (load : h[j]? = some b) {p} (child : p ∈ (payload j b).edges) : a p.slot = none :=
  Cells.fieldShared (edges := BoxOf.children) fit load child

-- Recover the physical invariant for another local rule, using the
-- existing discharge and fresh lemmas instead of reproving separation.
namespace Cells
variable {α : Type} {edges : α → List Ptr} {h s : Array α}
theorem nextLayoutOf {t₀ : Expr} {b : α} {d : YutaUsage.D}
    (pick : P.consume t₀ = some i) (part : u = plus (delta i) w)
    (last : ∀ j, P.names[j]? = some lin → Last u j)
    (fit : Layout edges P ps u h m a f) (atSlot : ps[i]?.getD none = some z)
    (new : Below (edges b) h.size) (shared : ∀ q ∈ (payload edges z b).edges, a q.slot = none)
    (names : S.names = lin :: P.names) (useHead : d.get 1 ≠ 0) :
    Layout edges S (some z::ps) (Yuta.Metatheory.push d w) (replace h z b)
      (renewed m z) (renew m a z) f := by
  have paid : used u i := by
    rw [part]
    exact used.left (by simp [used,delta])
  have inSlot : slots ps i = some (ref z) := by simp [slots,atSlot]
  obtain ⟨q,read⟩ := fit.live i _ paid inSlot
  have lt : z < h.size := by
    change (h[z]?).map (payload edges z) = some q at read
    obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp read
    exact (Array.getElem?_eq_some_iff.mp e).choose
  have env : slots (some z :: ps) = IssuedMemory.push (some (ref z)) (slots ps) := by
    funext j; cases j <;> rfl
  unfold Layout
  rw [env,graph_replace edges lt]
  refine (fit.reissue (T := S) (p := ref z) (n := payload edges z b)
    pick inSlot part last names useHead ?_).2
  intro q mem
  have noTicket := shared q mem
  obtain ⟨p,d,eq⟩ := List.mem_filterMap.mp mem
  cases p with
  | none => contradiction
  | some j =>
    cases eq
    have pre : j < h.size := new _ d
    exact ⟨Nat.le_refl _,⟨payload edges j h[j],by simp [graph,Array.getElem?_eq_getElem pre]⟩,noTicket⟩
end Cells

#print axioms RepOn.substitute
#print axioms RepOn.reusable
#print axioms RepOn.shrink
#print axioms RepOn.after
#print axioms Cells.nextLayoutOf
#print axioms RepOn.resume
#print axioms issuedContinue
end AutoRegion.Joint
