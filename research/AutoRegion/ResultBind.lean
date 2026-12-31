import ReturnConstruction
open AutoRegion.ReturnConstruction

/-! Sequential substitution. A returned pointer may be loaned freely, but
moving it must respect both the frozen caller frame and real heap edges. -/
namespace AutoRegion.ResultBind
open Yuta.Term Yuta.Admission Surface.Machine HeapRelation Owned ResourceMap
open Research.Ownership (Valid active noneHeld)
open Joint.Closure (Result old)
variable {D : Fams} {S T U : Scope} {x y : Expr} {σ τ : Yuta.Metatheory.Sub}
  {vs : List Value} {v : Value} {r : Result} {w : World vs} {u : Uses}

/-- The physical result and the exact post-state before handing it off. -/
structure Post (w : World vs) (v : Value) (r : Result) (a : World [v]) : Prop where
  ptr : a.ps = [r.1]
  heap : a.actual = r.2
  frame : a.frame = w.frame
  step : Joint.Transition w.logical w.mem w.rights a.logical a.mem a.rights
  keep : ∀ i k, w.frame i = some k → a.mem i = w.mem i ∧ a.logical[i]? = w.logical[i]?

theorem post (h : Represents w v r) : ∃ a, Post w v r a := by
  obtain ⟨_,s,m,b,eq,rep,tr,ok,_,keep⟩ := h.memory
  exact ⟨⟨s,r.2,[r.1],m,b,w.frame,.cons rep .nil,tr.closed,tr.backed,ok,eq⟩,
    rfl,rfl,rfl,tr,keep⟩

section Routing
variable {us : List Value} {a : World us}
def Need (S : Scope) (u : Uses) (a : World us) :=
  ∀ i, Own S u a i → a.frame i = none ∧
    ∀ (j : Nat) c, a.actual[j]? = some c → some i ∉ c.children

def Handoff (S : Scope) (u : Uses) (a : World us) (e : Runtime S u us) :=
  e.world.ps = a.ps ∧ e.world.actual = a.actual ∧ e.world.logical = a.logical ∧
  e.world.mem = a.mem ∧ ∀ i k, a.frame i = some k → e.world.frame i = some k


def claim (S : Scope) (u : Uses) (a : World us) (i : Nat) : Prop :=
  ∃ j : Fin S.names.length, S.names[j.val]? = some (.pass .linear) ∧
    used u j.val ∧ pos a j.val = some i

instance (i : Nat) : Decidable (claim S u a i) := by unfold claim used; infer_instance

theorem claimed (i : Nat) : claim S u a i ↔ Own S u a i := by
  constructor
  · rintro ⟨j,h⟩; exact ⟨j,h⟩
  · rintro ⟨j,h,g⟩; exact ⟨⟨j,(List.getElem?_eq_some_iff.mp h).choose⟩,h,g⟩

def split (S : Scope) (u : Uses) (a : World us) : World us :=
  { a with
    rights := fun i => if claim S u a i then active a.mem i else none
    frame := fun i => if claim S u a i then none else active a.mem i
    valid := by
      intro i
      by_cases c : claim S u a i
      · exact .inr ⟨ite_eq_left c,ite_eq_left c⟩
      · exact .inl ⟨ite_eq_right c,ite_eq_right c⟩ }

theorem account : Account S u (split S u a) := by
  intro i
  change (∃ k, (if claim S u a i then active a.mem i else none) = some k) ↔ Own S u a i
  split
  · next c =>
      have own := (claimed _).mp c
      refine ⟨fun _ => own,fun _ => ?_⟩
      obtain ⟨j,_,_,hit⟩ := own
      have lt := (a.values.slot j).bound
      unfold pos at hit
      rw [hit] at lt
      exact ⟨(a.mem i).gen,by simp [active,a.backed i,show i < a.logical.size from lt]⟩
  · next c => simp [← claimed,c]

theorem exactHandoff :
    (∃ e, Handoff S u a e) ↔ Unique S u a ∧ Need S u a := by
  constructor
  · rintro ⟨e,ps,heap,_,_,keep⟩
    obtain ⟨ac,un,ne⟩ := exactFull.mp e.safe
    simp only [Account,Unique,NoEdge,Own,pos,ps,heap] at ac un ne
    refine ⟨un,fun i own => ⟨?_,fun j c h mem => ne j c i h mem own⟩⟩
    obtain ⟨g,h⟩ := (ac i).mpr own
    cases k : a.frame i with
    | none => rfl
    | some n => exact False.elim (Research.Ownership.noDouble e.world.valid h (keep i n k))
  · rintro ⟨un,need⟩
    have ok : Safe S u (split S u a) :=
      exactFull.mpr ⟨account,un,fun j c i h mem own => (need i own).2 j c h mem⟩
    refine ⟨wrap _ ok,rfl,rfl,rfl,rfl,fun i k h => ?_⟩
    change (if claim S u a i then none else active a.mem i) = some k
    rw [ite_eq_right (show ¬claim S u a i from fun c => by
      have z := (need i ((claimed _).mp c)).1
      rw [h] at z; contradiction)]
    exact (a.valid.comm.exclusive h).2

def Free (S : Scope) (u : Uses) (a : World us) :=
  ∀ i : Fin a.actual.size, claim S u a i → a.frame i = none

instance : Decidable (Free S u a) := by unfold Free; infer_instance

def hand? (S : Scope) (u : Uses) (a : World us) :=
  if Free S u a then Owned.build? S u (split S u a) else none

theorem hand_iff : (hand? S u a).isSome = true ↔ ∃ e, Handoff S u a e := by
  rw [exactHandoff]
  unfold hand?
  split
  · next free =>
    rw [Owned.build_iff, exactFull]
    constructor
    · rintro ⟨_,un,ne⟩
      refine ⟨un,fun i own => ⟨?_,fun j c h mem => ne j c i h mem own⟩⟩
      obtain ⟨k,_,_,hit⟩ := id own
      have lt := (a.values.slot k).bound
      unfold pos at hit
      rw [hit] at lt
      exact free ⟨i,by rw [Owned.size]; exact lt⟩ ((claimed i).mpr own)
    · rintro ⟨un,need⟩
      exact ⟨account,un,fun j c i h mem own => (need i own).2 j c h mem⟩
  · next bad =>
    exact ⟨by simp,fun h => False.elim (bad (fun i c => (h.2 i ((claimed _).mp c)).1))⟩

theorem loan (no : ∀ i, ¬Own S u a i) : ∃ e, Handoff S u a e :=
  exactHandoff.mpr ⟨fun i _ x l d h => False.elim (no x ⟨i,l,d,h⟩),
    fun i o => False.elim (no i o)⟩

end Routing


/-- The closing map for the continuation assigns its only slot the
meaning of the producer. No value-level environment is assumed. -/
structure Link (D : Fams) (T : Scope) (τ : Yuta.Metatheory.Sub) (term : Expr) : Prop where
  maps : Yuta.Typing.Maps D.sig τ T.ctx []
  one : T.names.length = 1
  image : Yuta.Metatheory.run τ (T.sub 0) = term

variable {term : Expr}

theorem Link.env (l : Link D T τ term) (q : Issued D T y)
    (hv : Holds D true v term) : Environment q τ [v] := by
  refine environment q l.maps (by simp [l.one]) ?_ ?_
  · intro i z h
    cases i with
    | zero => simp at h; subst z; rw [l.image]; exact hv.loose
    | succ i => simp at h
  · intro i z _ h
    cases i with
    | zero => simp at h; subst z; rwa [l.image]
    | succ i => simp at h

def Enabled (w : World vs) (r : Result) (term : Expr) (q : Issued D T y) :=
  ∃ v a, Holds D true v term ∧ Post w v r a ∧ ∃ e, Handoff T q.cost.den a e

theorem enabled_iff (q : Issued D T y) :
    Enabled w r term q ↔ ∃ v a, Holds D true v term ∧ Post w v r a ∧
      Unique T q.cost.den a ∧ Need T q.cost.den a := by
  simp only [Enabled,exactHandoff]

variable (ready : Yuta.Typing.Ready D.sig) (p : Issued D S x) (fr : Environment p σ vs)
  (input : Runtime S p.cost.den vs) (q : Issued D T y)

theorem shared (free : ∀ i, T.names[i]? = some (.pass .linear) → ¬used q.cost.den i) :
    Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q := by
  obtain ⟨z,h,go⟩ := uniform ready p fr
  obtain ⟨a,g⟩ := post (go input.world)
  refine ⟨z,a,h,g,loan ?_⟩
  rintro i ⟨j,l,d,_⟩
  exact free j l d

def Total (q : Issued D T y) (r : Result) :=
  ∃ i, Yuta.Decision.Direct.Succeeds (old i (.term [r.1] (CompactCapture.compileDirect q) r.2))

include ready in
theorem total (l : Link D T τ term) (ok : Enabled w r term q) : Total q r := by
  obtain ⟨z,a,h,g,e,k⟩ := ok
  have t := terminatesOpen ready q (l.env q h) e.world
  unfold request at t
  rwa [k.1,k.2.1,g.ptr,g.heap] at t

/-- No runtime search for a logical value, store or ownership witness. -/
def continueWith (q : Issued D T y) (r : Result) (t : Total q r) : Result :=
  Joint.Closure.executeIn [r.1] (CompactCapture.compileDirect q) r.2 t

def bind (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x)))
    (ok : Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q) :
    Result :=
  continueWith q (executeOpen ready p fr input.world) (total ready q l ok)


theorem resume_eq (w : World [v]) (f : Environment q τ [v])
    (ps : w.ps = [r.1]) (heap : w.actual = r.2) (t : Total q r) :
    continueWith q r t = executeOpen ready q f w := by
  have aux : ∀ ps' h' (s : ∃ i, Yuta.Decision.Direct.Succeeds
      (old i (.term ps' (CompactCapture.compileDirect q) h'))),
      w.ps = ps' → w.actual = h' →
      Joint.Closure.executeIn ps' (CompactCapture.compileDirect q) h' s = executeOpen ready q f w := by
    rintro _ _ _ rfl rfl
    rfl
  exact aux _ _ t ps heap

/-- We keep both transitions. Repartitioning rights between them is
not a heap update, and the outer frame must survive the whole sequence. -/
def Chain (w : World vs) (r : Result) (term : Expr) (q : Issued D T y)
    (z : Value) (out : Result) :=
  ∃ v a e, Holds D true v term ∧ Post w v r a ∧ Handoff T q.cost.den a e ∧
    Represents e.world z out ∧ ∃ b, Post e.world z out b ∧
      ∀ i k, w.frame i = some k → b.frame i = some k ∧
        b.mem i = w.mem i ∧ b.logical[i]? = w.logical[i]?

theorem correct (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x)))
    (ok : Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q) :
    ∃ z, Holds D true z (Yuta.Metatheory.run τ (T.at_ y)) ∧
      Chain input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q z
        (bind ready p fr input q l ok) := by
  unfold bind
  obtain ⟨v,a,h,g,e,k⟩ := ok
  rw [resume_eq ready q e.world (l.env q h) (k.1.trans g.ptr) (k.2.1.trans g.heap)]
  obtain ⟨z,hz,go⟩ := uniform ready q (l.env q h)
  obtain ⟨b,after⟩ := post (go e.world)
  refine ⟨z,hz,v,a,e,h,g,k,go _,b,after,fun i n hit => ?_⟩
  have saved := k.2.2.2.2 i n (g.frame.symm ▸ hit)
  have keep := after.keep i n saved
  rw [k.2.2.2.1,k.2.2.1] at keep
  exact ⟨after.frame.symm ▸ saved,keep.1.trans (g.keep i n hit).1,
    keep.2.trans (g.keep i n hit).2⟩

theorem inline (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x)))
    (ok : Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q)
    (direct : Issued D {} (inlineTerm T τ y)) :
    ∃ z u, Observes D z u ∧
      Chain input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q z
        (bind ready p fr input q l ok) ∧
      Denotes D (({} : Scope).at_ (inlineTerm T τ y)) u
        (HeapRelation.executeCompact ready direct) := by
  obtain ⟨z,hz,chain⟩ := correct ready p fr input q l ok
  obtain ⟨u,hu,den⟩ := HeapRelation.preservation ready direct
  obtain ⟨v,hv,_⟩ := uniform ready p fr
  exact ⟨z,u,hz.sameView hu.1 (Yuta.Typing.rawSN ready .nil
    (fundamental ready q (l.env q hv)).1) (inlineJoin T τ y),chain,den⟩

def Permit (T : Scope) (u : Uses) (f : Research.Ownership.Rights) (r : Result) :=
  T.names[0]? = some (.pass .linear) → used u 0 →
  match r.1 with
  | none => True
  | some i => f i = none ∧ ∀ j : Fin r.2.size, some i ∉ r.2[j].children


theorem permit_iff {a : World [v]} (g : Post w v r a) (one : T.names.length = 1) :
    Permit T u w.frame r ↔ ∃ e, Handoff T u a e := by
  rw [exactHandoff]
  have zero {j : Nat} (hit : T.names[j]? = some (.pass .linear)) : j = 0 := by
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    omega
  have slot : pos a 0 = r.1 := by simp [pos,g.ptr]
  constructor
  · intro ok
    refine ⟨fun i j _ h _ _ lt _ _ => by have := zero h; omega,?_⟩
    rintro i ⟨j,h,d,pj⟩
    have := zero h
    subst j
    have e := ok h d
    rw [slot] at pj
    rw [pj] at e
    refine ⟨g.frame.symm ▸ e.1,?_⟩
    intro k c hit
    rw [g.heap] at hit
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
    exact e.2 ⟨k,lt⟩
  · rintro ⟨_,need⟩ h d
    cases eq : r.1 with
    | none => trivial
    | some i =>
      have e := need i ⟨0,h,d,slot.trans eq⟩
      exact ⟨g.frame ▸ e.1,fun k => e.2 k r.2[k] (by rw [g.heap]; exact Array.getElem?_eq_getElem k.isLt)⟩

theorem automatic (one : T.names.length = 1) :
    let r := executeOpen ready p fr input.world
    Permit T q.cost.den input.world.frame r ↔
      Enabled input.world r (Yuta.Metatheory.run σ (S.at_ x)) q := by
  dsimp only
  constructor
  · intro ok
    obtain ⟨z,h,go⟩ := uniform ready p fr
    obtain ⟨a,g⟩ := post (go input.world)
    exact ⟨z,a,h,g,(permit_iff g one).mp ok⟩
  · rintro ⟨_,_,_,g,k⟩
    exact (permit_iff g one).mpr k

/-- Only a frame lookup remains. No traversal of the heap or capture lists. -/
def Grant (T : Scope) (u : Uses) (f : Research.Ownership.Rights) (p : Joint.Ptr) :=
  T.names[0]? = some (.pass .linear) → used u 0 →
  match p with
  | none => True
  | some i => f i = none

instance {f p} : Decidable (Grant T u f p) := by
  unfold Grant used
  cases p <;> infer_instance

theorem grant_iff (one : T.names.length = 1) :
    let r := executeOpen ready p fr input.world
    Grant T q.cost.den input.world.frame r.1 ↔
      Enabled input.world r (Yuta.Metatheory.run σ (S.at_ x)) q := by
  apply Iff.trans _ (automatic ready p fr input q one)
  have grow := (generated ready p fr input.world).1
  constructor
  · intro grant lin d
    have access := grant lin d
    cases hit : (executeOpen ready p fr input.world).1 with
    | none => trivial
    | some i =>
      have own := fromFrame (p := (executeOpen ready p fr input.world).1) input.safe (by
        rintro j eq
        rw [hit] at eq access
        cases eq
        exact access)
      exact separate input.safe grow own hit
  · intro ok lin d
    have access := ok lin d
    cases hit : (executeOpen ready p fr input.world).1 with
    | none => trivial
    | some i => rw [hit] at access; exact access.1

/-- The existing root analysis proves the entire handoff at compile time. -/
theorem staticEnabled (one : T.names.length = 1)
    (route : ∀ i, T.names[0]? = some (.pass .linear) → used q.cost.den 0 →
      (executeOpen ready p fr input.world).1 = some i →
      Owner S p.cost.den input.world (some i)) :
    Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q := by
  apply (automatic ready p fr input q one).mp
  intro lin d
  cases hit : (executeOpen ready p fr input.world).1 with
  | none => trivial
  | some i =>
    exact separate input.safe (generated ready p fr input.world).1
      (hit.symm ▸ route i lin d hit) hit

def Static (S T : Scope) (u v : Uses) (x : Expr) (f : Research.Ownership.Rights) :=
  T.names[0]? = some (.pass .linear) → used v 0 →
    Paid S u (Root.of x) ∨ ∀ i, f i = none

theorem staticOK (one : T.names.length = 1)
    (ok : Static S T p.cost.den q.cost.den x input.world.frame) :
    Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q := by
  apply staticEnabled ready p fr input q one
  intro i lin d hit
  rcases ok lin d with paid | noFrame
  · have h := fromCode paid (generated ready p fr input.world).2
    rwa [hit] at h
  · exact fromFrame input.safe (fun j _ => noFrame j)

def bindStatic (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x)))
    (ok : Static S T p.cost.den q.cost.den x input.world.frame) : Result :=
  bind ready p fr input q l (staticOK ready p fr input q l.one ok)

def tryBind (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x))) : Option Result :=
  let r := executeOpen ready p fr input.world
  if h : Grant T q.cost.den input.world.frame r.1 then
    some (continueWith q r (total ready q l ((grant_iff ready p fr input q l.one).mp h)))
  else none

theorem tryBind_iff (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x))) :
    (tryBind ready p fr input q l).isSome = true ↔
      Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q := by
  apply Iff.trans _ (grant_iff ready p fr input q l.one)
  unfold tryBind
  dsimp only
  split <;> simp_all

theorem static_agrees (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x)))
    (ok : Static S T p.cost.den q.cost.den x input.world.frame) :
    tryBind ready p fr input q l = some (bindStatic ready p fr input q l ok) := by
  have grant := (grant_iff ready p fr input q l.one).mpr (staticOK ready p fr input q l.one ok)
  unfold tryBind
  dsimp only
  rw [dite_eq_left grant]
  rfl

theorem accepted (l : Link D T τ (Yuta.Metatheory.run σ (S.at_ x)))
    (hit : tryBind ready p fr input q l = some r)
    (direct : Issued D {} (inlineTerm T τ y)) :
    ∃ z u, Observes D z u ∧
      Chain input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q z r ∧
      Denotes D (({} : Scope).at_ (inlineTerm T τ y)) u
        (HeapRelation.executeCompact ready direct) := by
  unfold tryBind at hit
  dsimp only at hit
  split at hit
  · next ok =>
    cases hit
    exact inline ready p fr input q l ((grant_iff ready p fr input q l.one).mp ok) direct
  · contradiction

/-- A fresh isolated result has no old owner. No frame lookup is
required when the allocator and compiler establish these two facts. -/
theorem fresh (one : T.names.length = 1)
    (newRoot : ∀ i, (executeOpen ready p fr input.world).1 = some i →
      input.world.actual.size ≤ i)
    (isolated : ∀ i, (executeOpen ready p fr input.world).1 = some i →
      ∀ j : Fin (executeOpen ready p fr input.world).2.size,
        some i ∉ (executeOpen ready p fr input.world).2[j].children) :
    Enabled input.world (executeOpen ready p fr input.world) (Yuta.Metatheory.run σ (S.at_ x)) q := by
  apply (automatic ready p fr input q one).mp
  intro _ _
  cases hit : (executeOpen ready p fr input.world).1 with
  | none => trivial
  | some i =>
    refine ⟨?_,isolated i hit⟩
    have ge := newRoot i hit
    rw [Owned.size] at ge
    cases e : input.world.frame i with
    | none => rfl
    | some k =>
      have activeAt := (input.world.valid.comm.exclusive e).2
      simp [active,input.world.backed i,Nat.not_lt.mpr ge] at activeAt

/-- A composed typed resource map and two successive changes of environment
run the original code with identical pointers. Both inputs are certified. -/
theorem composed (f : ResourceMap.Map D S T) (g : ResourceMap.Map D T U)
    (known : Known D U)
    (dst : Issued D U (Yuta.Metatheory.run (f.then g ready).ren.sub x))
    (env : Environment dst τ vs) (e : Runtime U dst.cost.den vs) :
    let w := e.world
    let once := restrictWorld S (f.then g ready).ren w
    let twice := restrictWorld S f.ren (restrictWorld T g.ren w)
    let fn := CompactCapture.compileDirect p
    Safe S p.cost.den once ∧ Safe S p.cost.den twice ∧
    ∃ t : Joint.Closure.Worker.Ready (.term once.ps fn w.actual),
    ∃ s : Joint.Closure.Worker.Ready (.term twice.ps fn w.actual),
    Joint.Closure.executeIn once.ps fn w.actual t =
      Joint.Closure.executeIn twice.ps fn w.actual s ∧
    ∃ z b, Observes D z b ∧
      Represents once z (Joint.Closure.executeIn once.ps fn w.actual t) ∧
      Represents w b (executeOpen ready dst env w) := by
  obtain ⟨tr,safe,t,obs⟩ := linked (f.then g ready) ready known p dst env e
  have cost : dst.cost.den = g.ren.pull (f.ren.pull p.cost.den) :=
    tr.2.1.trans (Ren.pull_then _ _ _)
  have h : Safe U (g.ren.pull (f.ren.pull p.cost.den)) e.world := cost ▸ e.safe
  have safe₂ := (Owned.pull f (Owned.pull g (wrap _ h))).safe
  have aux : ∀ ps, gather S (f.then g ready).ren e.world.ps none = ps →
      ∃ s : Joint.Closure.Worker.Ready (.term ps (CompactCapture.compileDirect p) e.world.actual),
      Joint.Closure.executeIn (gather S (f.then g ready).ren e.world.ps none)
        (CompactCapture.compileDirect p) e.world.actual t =
      Joint.Closure.executeIn ps (CompactCapture.compileDirect p) e.world.actual s := by
    rintro _ rfl
    exact ⟨t,rfl⟩
  obtain ⟨s,eq⟩ := aux _ (gather_then f g ready e.world.ps none)
  exact ⟨safe,safe₂,t,s,eq,obs⟩


namespace Tests
open Owned.Tests
private def atom := Value.node "B" 0 []
private def out : Result := (some 0,(one false).actual)
private def reuseScope : Scope := { names := [.pass .reuse] }

/-- Identical result, heap, logical value and valid execution evidence.
Only the partition of rights changes. No allocation or mutation is needed. -/
theorem unchanged (localOwn : Bool) : Represents (one localOwn) atom out := by
  let a := one localOwn
  exact ⟨a.logical,a.mem,a.rights,a.matchHeap,Joint.RepFor.node (ps := []) rfl .nil,
    Joint.Transition.refl a.backed a.closed⟩

theorem obstruction :
    Represents (one true) atom out ∧ Represents (one false) atom out ∧
    Permit sc demand (one true).frame out ∧ ¬Permit sc demand (one false).frame out := by
  refine ⟨unchanged _,unchanged _,?_⟩
  constructor
  · intro _ _
    refine ⟨rfl,?_⟩
    intro j
    have e : j = ⟨0,by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    decide
  · intro bad
    have e := (bad rfl (by unfold used; decide)).1
    contradiction

theorem hidden :
    ¬Permit sc demand child.frame (some 0,child.actual) ∧
    Permit reuseScope demand child.frame (some 0,child.actual) := by
  constructor
  · intro h
    exact (h rfl (by unfold used; decide)).2 ⟨1,by decide⟩ (by decide)
  · intro h
    contradiction

/-- The cheaper test must never be applied to arbitrary heaps. -/
theorem untrusted :
    Grant sc demand child.frame (some 0) ∧
    ¬Permit sc demand child.frame (some 0,child.actual) := ⟨by decide,hidden.1⟩

#guard (hand? sc demand moved.world).isSome
#guard (hand? sc demand child).isNone
#guard (hand? reuseScope demand child).isSome
#guard decide (Grant sc demand (one true).frame out.1)
#guard !decide (Grant sc demand (one false).frame out.1)
#guard decide (Grant sc demand child.frame none)
end Tests

#print axioms exactHandoff
#print axioms hand_iff
#print axioms automatic
#print axioms correct
#print axioms inline
#print axioms grant_iff
#print axioms staticOK
#print axioms static_agrees
#print axioms Tests.untrusted
#print axioms tryBind_iff
#print axioms shared
#print axioms fresh
#print axioms accepted
#print axioms composed
#print axioms Tests.obstruction
#print axioms Tests.hidden
end AutoRegion.ResultBind
