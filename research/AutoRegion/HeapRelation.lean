import BindSeq
import CompactCapture

/-! Simulation of compact closures by the existing full-frame machine.
The two heaps may have different payloads. The public logical relation
below also permits different addresses and different allocation counts. -/
namespace AutoRegion.HeapRelation
open Yuta.Term Surface.Machine AutoRegion.Joint Joint.Closure CompactCapture
open Emission.Closure (Fn Layer)
open Yuta.Decision.Direct (Succeeds)

def Smaller (g h : Frame) := ∀ n, Below g n → Below h n
variable {n : Nat}

theorem Smaller.cons {g h : Frame} (e : Smaller g h) (p : Ptr) : Smaller (p::g) (p::h) := by
  intro n b q hq
  rcases List.mem_cons.mp hq with rfl|m
  · exact b _ (by simp)
  · exact e n (fun i a => b i (List.mem_cons_of_mem _ a)) _ m

inductive Cells : Option Cell → Option Cell → Prop where
  | missing : Cells none none
  | pair : Cells (some (.pair l r a b)) (some (.pair l r a b))
  | node : Cells (some (.node k j ps)) (some (.node k j ps))
  | fn {a b : Fn} (size : Smaller g h)
      (go : ∀ p : Ptr, SimLayer (p::g) (p::h) (a.apply (p::g)) (b.apply (p::h))) :
      Cells (some (.fn g a)) (some (.fn h b))

theorem Cells.isSome {a b} (e : Cells a b) : a.isSome = b.isSome := by cases e <;> rfl

/-- Missing cells must match too, so the domain is determined by the relation. -/
def Heaps (s t : Heap) := ∀ i : Nat, Cells s[i]? t[i]?

variable {s t : Heap}
theorem Heaps.size (self : Heaps s t) : s.size = t.size := by
  apply Nat.le_antisymm <;> apply Nat.le_of_not_gt <;> intro lt
  · have e := (self t.size).isSome
    rw [Array.getElem?_eq_getElem lt,getElem?_neg t t.size (Nat.lt_irrefl _)] at e
    contradiction
  · have e := (self s.size).isSome
    rw [getElem?_neg s s.size (Nat.lt_irrefl _),Array.getElem?_eq_getElem lt] at e
    contradiction

theorem Heaps.empty : Heaps #[] #[] := fun _ => .missing

theorem Heaps.push (r : Heaps s t) {a b} (e : Cells (some a) (some b)) :
    Heaps (s.push a) (t.push b) := by
  intro i
  rw [Array.getElem?_push,Array.getElem?_push,r.size]
  split <;> first | exact e | exact r i

/-- Compacting a closure preserves every bound on its outgoing pointers. -/
theorem Heaps.below (r : Heaps s t) {i : Nat} {b : Cell} (hit : t[i]? = some b)
    (bound : ∀ a, s[i]? = some a → Below a.children n) : Below b.children n := by
  have e := r i
  rw [hit] at e
  generalize eq : s[i]? = x at e
  cases e with
  | fn le _ => exact le _ (bound _ eq)
  | _ => exact bound _ eq

theorem Heaps.closed (r : Heaps s t) (c : ClosedHeap s) : ClosedHeap t := by
  intro i b hit
  rw [← r.size]
  exact r.below hit fun _ e => c e

def Prefix (base out : Heap) := ∀ i : Nat, i < base.size → out[i]? = base[i]?

theorem Prefix.trans {a b c} (h : Prefix a b) (k : Prefix b c) : Prefix a c := by
  intro i lt
  have e := (h i lt).trans (Array.getElem?_eq_getElem lt)
  exact (k i (Array.getElem?_eq_some_iff.mp e).choose).trans (h i lt)

inductive Outcome {α : Type} (base : Heap) : E (α × Heap) → E (α × Heap) → Prop where
  | error : Outcome base (.error msg) (.error msg)
  | ok {left right : Heap} (rel : Heaps left right) (kept : Prefix base right) : Outcome base (.ok (x,left)) (.ok (x,right))

def Sync (n : Nat) (a b : Action α) :=
  ∀ s t, Heaps s t → Outcome t (test n (a s)) (test n (b t))

theorem Sync.pure (x : α) : Sync n (pure x) (pure x) := fun _ _ r => .ok r (fun _ _ => rfl)
theorem Sync.bind {a b : Action α} {f k : α → Action β}
    (p : Sync n a b) (q : ∀ x, Sync n (f x) (k x)) : Sync n (a >>= f) (b >>= k) := by
  intro s t r
  change Outcome t (test n (a s >>= fun z => f z.1 z.2)) (test n (b t >>= fun z => k z.1 z.2))
  rw [testBind,testBind]
  generalize ea : test n (a s) = x
  generalize eb : test n (b t) = y
  have e := p s t r
  rw [ea,eb] at e
  cases e with
  | error => exact .error
  | ok h pre =>
    have extend : ∀ {m : Heap} {l r : E (β × Heap)}, Prefix t m → Outcome m l r → Outcome t l r := by
      intro m l r before after
      cases after with
      | error => exact .error
      | ok rel kept => exact .ok rel (before.trans kept)
    exact extend pre (q _ _ _ h)



theorem store {a b} (e : Cells (some a) (some b)) : Sync n (saveCell a) (saveCell b) := by
  intro s t r
  change Outcome t (.ok (some s.size,s.push a)) (.ok (some t.size,t.push b))
  rw [r.size]; exact .ok (r.push e) (fun i lt => by rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)])

theorem readPair (p : Ptr) {f k : Option Cell → Action Ptr}
    (go : ∀ {x y}, Cells x y → Sync n (f x) (k y)) :
    Sync n (readCell p >>= f) (readCell p >>= k) := by
  intro s t r
  cases p with
  | none => exact go .missing s t r
  | some i =>
    change Outcome t (test n (readCell (some i) s >>= fun z => f z.1 z.2))
      (test n (readCell (some i) t >>= fun z => k z.1 z.2))
    have e := r i
    simp only [readCell,Driver.readCell]
    generalize s[i]? = a at e ⊢
    generalize t[i]? = b at e ⊢
    cases a <;> cases b
    · exact .error
    · cases e
    · cases e
    · exact go e s t r

def TermsAt (i : Nat) := ∀ {g h : Frame} {a b : Fn}, Smaller g h →
  SimLayer g h (a.apply g) (b.apply h) → Sync i (term g a) (term h b)
def ArmsAt (i : Nat) := ∀ {g h : Frame} {as bs}, Smaller g h → SimList g h as bs →
  ∀ rs p, Sync i (arm g rs as p) (arm h rs bs p)

theorem enterSync (ev : TermsAt n) (p x : Ptr) : Sync n (enter p x) (enter p x) := by
  unfold Closure.enter Driver.enter applyWith
  refine readPair p ?_
  intro a b e
  cases e with
  | fn le go => exact ev (le.cons x) (go x)
  | _ => exact .pure _


theorem feedSync (ev : TermsAt n) (ar : ArmsAt n) {as bs} (le : Smaller g h)
    (arms : SimList g h as bs) (rs f xs) :
    Sync n (feed Closure.enter (arm g rs as) f xs) (feed Closure.enter (arm h rs bs) f xs) := by
  induction xs generalizing f with
  | nil => exact .pure _
  | cons a xs ih =>
    obtain ⟨x,b⟩ := a
    rw [feed,feed]
    refine (enterSync ev f x).bind fun u => ?_
    cases b
    · exact ih _
    · exact (ar le arms rs x).bind fun r => (enterSync ev u r).bind ih

theorem argsSync (ev : TermsAt n) {as bs} (le : Smaller g h) (e : SimList g h as bs) :
    Sync n (as.mapM (term g)) (bs.mapM (term h)) := by
  unfold List.mapM
  generalize ([] : List Ptr) = ys
  induction as generalizing bs ys with
  | nil => cases e; exact .pure _
  | cons a as ih =>
    cases e with
    | cons head tail =>
      simp only [List.mapM.loop]
      exact (ev le head).bind fun _ => ih tail _

theorem layerSync (ev : TermsAt n) (ar : ArmsAt n) {a b : Fn}
    (le : Smaller g h) (e : SimLayer g h (a.apply g) (b.apply h)) :
    Sync n (layer g a) (layer h b) := by
  unfold layer
  generalize a.apply g = x at e ⊢
  generalize b.apply h = y at e ⊢
  cases e with
  | ret => exact .pure _
  | close safe go => exact store (.fn (fun i p => safe i (le i p)) go)
  | node fs => exact (argsSync ev le fs).bind fun _ => store .node
  | pair l r => exact (ev le l).bind fun _ => (ev le r).bind fun _ => store .pair
  | call f x => exact (ev le f).bind fun p => (ev le x).bind fun q => enterSync ev p q
  | elim arms x => exact (ev le x).bind (ar le arms _)
  | split x b =>
    refine (ev le x).bind fun p => readPair p ?_
    intro i j eq
    cases eq with
    | pair => exact ev ((le.cons _).cons _) (b _ _)
    | _ => exact .pure _


theorem selectSync (ev : TermsAt n) (ar : ArmsAt n) {as bs} (le : Smaller g h)
    (e : SimList g h as bs) (rs : List (List Bool)) (j : Nat) (xs : List Ptr) :
    Sync n (Eval.select rs as j (fun _ => pure none) fun bits b =>
      term g b >>= fun f => feed Closure.enter (arm g rs as) f (xs.zip bits))
      (Eval.select rs bs j (fun _ => pure none) fun bits b =>
      term h b >>= fun f => feed Closure.enter (arm h rs bs) f (xs.zip bits)) := by
  have atJ : (as[j]? = none ∧ bs[j]? = none) ∨
      ∃ a b, as[j]? = some a ∧ bs[j]? = some b ∧ SimLayer g h (a.apply g) (b.apply h) := by
    induction as generalizing j bs with
    | nil => cases e; simp
    | cons a as ih =>
      cases e with
      | cons head tail =>
        cases j with
        | zero => exact .inr ⟨_,_,rfl,rfl,head⟩
        | succ j => exact ih tail j
  unfold Eval.select
  rcases atJ with ⟨l,r⟩ | ⟨a,b,l,r,sim⟩
  · rw [l,r]; cases rs[j]? <;> exact .pure _
  · rw [l,r]; cases rs[j]? with
    | none => exact .pure _
    | some _ => exact (ev le sim).bind fun f => feedSync ev ar le e rs f _

theorem simulation (i : Nat) : TermsAt i ∧ ArmsAt i := by
  induction i with
  | zero => exact ⟨fun _ _ _ _ _ => .error,fun _ _ _ _ _ _ _ => .error⟩
  | succ n ih =>
    obtain ⟨ev,ar⟩ := ih
    have unit : ∀ z : E Result, (z >>= fun a => Except.ok a) = z := fun z => by cases z <;> rfl
    constructor
    · intro g h a b le e s t r
      change Outcome t (old (n+1) (.term g a s) >>= fun z => Except.ok z)
        (old (n+1) (.term h b t) >>= fun z => Except.ok z)
      rw [unit,unit]
      exact layerSync ev ar le e s t r
    · intro g h as bs le e rs p s t r
      change Outcome t (old (n+1) (.arm g rs as p s) >>= fun z => Except.ok z)
        (old (n+1) (.arm h rs bs p t) >>= fun z => Except.ok z)
      rw [unit,unit,unfoldOld,unfoldOld,body,body]
      refine readPair p ?_ s t r
      intro x y eq
      cases eq with
      | node => exact selectSync ev ar le e rs _ _
      | _ => exact .pure _




theorem Heaps.shrink (e : Heaps s t) (k : Nat) : Heaps (s.shrink k) (t.shrink k) := by
  intro i
  simp only [Array.shrink_eq_take,Array.take_eq_extract,Array.getElem?_extract,
    Nat.zero_add,e.size]
  split
  · exact e i
  · exact .missing

variable {D : Yuta.Admission.Fams} {x : Expr}
theorem entries (q : Yuta.Admission.Issued D {} x) (i : Nat) :
    Outcome #[] (old i (entry (emit q))) (old i (entry (compileDirect q))) := by
  have ev : TermsAt i := (simulation i).1
  have e := ev (g := []) (h := []) (a := emit q) (b := compileDirect q)
    (fun _ z => z) (correct q []).2 #[] #[] .empty
  have unit : ∀ z : E Result, (z >>= fun a => Except.ok a) = z := fun z => by cases z <;> rfl
  change Outcome #[] (old i (entry (emit q)) >>= fun z => Except.ok z)
    (old i (entry (compileDirect q)) >>= fun z => Except.ok z) at e
  rwa [unit,unit] at e

theorem transfer {a b : E Result} {base : Heap} (e : Outcome base a b) (ok : Succeeds a) :
    ∃ p s t, a = .ok (p,s) ∧ b = .ok (p,t) ∧ Heaps s t ∧ Prefix base t := by
  cases e with
  | error => obtain ⟨_,z⟩ := ok; contradiction
  | ok r k => exact ⟨_,_,_,rfl,rfl,r,k⟩

theorem live (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D {} x) :
    ∃ i, Succeeds (old i (entry (compileDirect q))) := by
  obtain ⟨i,u⟩ := live_emit ready q
  obtain ⟨_,_,_,_,e,_⟩ := transfer (entries q i) u
  exact ⟨i,_,e⟩

def executeCompact (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D {} x) :=
  Closure.run (compileDirect q) (live ready q)

theorem agrees (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D {} x) :
    (execute ready q).1 = (executeCompact ready q).1 ∧
    Heaps (execute ready q).2 (executeCompact ready q).2 := by
  obtain ⟨i,u⟩ := live_emit ready q
  obtain ⟨p,s,t,eq,eq',r,_⟩ := transfer (entries q i) u
  have l := Except.ok.inj (((Worker.direct [] (emit q) #[] (live_emit ready q)).property i u).symm.trans eq)
  have k := Except.ok.inj (((Worker.direct [] (compileDirect q) #[] (live ready q)).property i ⟨_,eq'⟩).symm.trans eq')
  unfold Closure.execute executeCompact Closure.run
  rw [l,k]
  exact ⟨rfl,r.shrink (limit p)⟩


open Research.Ownership (noneHeld Valid)
def Denotes (D : Yuta.Admission.Fams) (x : Expr) (v : Value) (r : Result) : Prop :=
  Holds D true v x ∧
  ∃ w, (r.2 = w.map pack ∨ Heaps (w.map pack) r.2) ∧ Depth.Memory w v r.1

theorem Denotes.closed {v : Value} {out : Result} (d : Denotes D x v out) : ClosedHeap out.2 := by
  obtain ⟨_,w,e,mem⟩ := d
  have h : ClosedHeap (w.map pack) := Closure.closed mem.closed
  rcases e with eq | rel
  · rw [eq]
    intro i b hit; exact h hit
  · intro i b hit
    exact rel.closed h hit

/-- Compact frames preserve the array length, hence the same physical backing. -/
theorem Denotes.memory {v : Value} {out : Result} (d : Denotes D x v out) :
    ∃ w, Depth.Memory w v out.1 ∧ ∀ m, Backed w m → BackedSize out.2.size m := by
  obtain ⟨_,w,e,mem⟩ := d
  refine ⟨w,mem,?_⟩
  rcases e with eq | rel
  · rw [eq,Array.size_map]; exact fun _ b => b
  · rw [← rel.size,Array.size_map]; exact fun _ b => b

def Related (D : Yuta.Admission.Fams) (x : Expr) (a b : Result) :=
  ∃ v, Denotes D x v a ∧ Denotes D x v b


theorem preservation (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D {} x) :
    Related D (({} : Yuta.Admission.Scope).at_ x) (Closure.execute ready q) (executeCompact ready q) := by
  obtain ⟨eq,r⟩ := agrees ready q
  have safe := Closure.preservation ready q
  obtain ⟨w,v,map,hv,_,mem,_⟩ := safe.memory
  exact ⟨v,⟨hv,w,.inl map,mem⟩,
    hv,w,.inr (map ▸ r),eq ▸ mem⟩

variable {S : Yuta.Admission.Scope} {σ : Yuta.Metatheory.Sub} {vs : List Value}
def mask (S : Yuta.Admission.Scope) := S.names.map (·.live)
def source (q : Yuta.Admission.Issued D S x) := q.output.code (mask S)
abbrev Environment (q : Yuta.Admission.Issued D S x) (σ : Yuta.Metatheory.Sub) (vs : List Value) :=
  Surface.Machine.Frame D true (mask S) vs S σ (Asked S x q.cost.den)

/-- Any typed closing substitution, realized on the requested slots. -/
theorem fundamental (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) :
    Yuta.Typing.Types D.sig [] (Yuta.Metatheory.run σ (S.at_ x)) (Yuta.Metatheory.run σ q.ty) ∧
    Runs (fun n => evalAt n vs (source q)) (fun v => Holds D true v (Yuta.Metatheory.run σ (S.at_ x))) := by
  have ty := Yuta.Typing.substitution ready.tidy q.typed fr.typed
  have sn := Yuta.Typing.rawSN ready .nil ty
  exact ⟨ty,(allAt ready.tidy sn.below.transGen).1 true (mask S) vs S σ q.cost.den x
    (source q) _ (Yuta.Admission.runPlace σ S.sub x).symm (q.output.emits _) ty q.admit fr⟩

theorem openStep (q : Yuta.Admission.Issued D S x) (ps : List Ptr) (i : Nat) {w : Store}
    (rel : Heaps (w.map pack) t) :
    Outcome t ((eval i ps (source q) w).map liftResult)
      (old i (.term ps (compileDirect q) t)) := by
  rw [← term_eq]
  have e := (correct q ps).2
  unfold MinimalSlots.atRen MinimalSlots.emitFn at e
  rw [q.output.correct,Code.rename_same] at e
  have ev : TermsAt i := (simulation i).1
  have a := ev (g := ps) (h := ps) (a := compile (source q)) (b := compileDirect q)
    (fun _ z => z) e _ _ rel
  have unit : ∀ z : E Result, (z >>= fun a => Except.ok a) = z := fun z => by cases z <;> rfl
  change Outcome t (old i (.term ps (compile (source q)) (w.map pack)) >>= fun z => Except.ok z)
    (old i (.term ps (compileDirect q) t) >>= fun z => Except.ok z) at a
  rwa [unit,unit] at a


/-- Each side has its own address space, region size and ownership split. -/
structure World (vs : List Value) where
  logical : Store
  actual : Heap
  ps : List Ptr
  mem : Research.Ownership.Heap
  rights : Research.Ownership.Rights
  frame : Research.Ownership.Rights
  values : Many logical vs ps
  closed : Closed logical
  backed : Backed logical mem
  valid : Valid mem rights frame
  matchHeap : Heaps (logical.map pack) actual

theorem World.size (w : World vs) : w.actual.size = w.logical.size := by
  simpa using w.matchHeap.size.symm

def request (q : Yuta.Admission.Issued D S x) (w : World vs) :=
  Driver.Query.term w.ps (compileDirect q) w.actual

theorem terminatesOpen (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) (w : World vs) :
    ∃ i, Succeeds (old i (request q w)) := by
  obtain ⟨v,_,n,ev⟩ := (fundamental ready q fr).2
  obtain ⟨p,all,_,_,_,_,_,raw,_⟩ := realize w.values w.closed w.backed w.valid (ev n (Nat.le_refl _))
  have step := openStep q w.ps n w.matchHeap
  unfold StateT.run at raw
  rw [raw] at step
  obtain ⟨_,_,_,_,eq,_⟩ := transfer step ⟨_,rfl⟩
  exact ⟨n,_,eq⟩

def executeOpen (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) (w : World vs) : Result :=
  executeIn w.ps (compileDirect q) w.actual (terminatesOpen ready q fr w)

def Represents (w : World vs) (v : Value) (r : Result) : Prop :=
  ∃ out m b, Heaps (out.map pack) r.2 ∧ Rep out v r.1 ∧
    Transition w.logical w.mem w.rights out m b

/-- Frame preservation and backing follow from the same transition. -/
theorem Represents.memory {w : World vs} {v : Value} {r : Result} (h : Represents w v r) :
    ClosedHeap r.2 ∧ ∃ out m b, Heaps (out.map pack) r.2 ∧ Rep out v r.1 ∧
    Transition w.logical w.mem w.rights out m b ∧ Valid m b w.frame ∧
    BackedSize r.2.size m ∧
    ∀ i k, w.frame i = some k → m i = w.mem i ∧ out[i]? = w.logical[i]? := by
  obtain ⟨out,m,b,rel,rep,tr⟩ := h
  obtain ⟨valid,keep⟩ := tr.frame w.backed w.valid
  refine ⟨rel.closed (Closure.closed tr.closed),out,m,b,rel,rep,tr,valid,?_,
    fun i k e => ⟨(keep i k e).1,(keep i k e).2.1⟩⟩
  rw [← rel.size,Array.size_map]
  exact tr.backed

/-- Retain the allocation derivation and the cut at the returned pointer.
These are proof data, including for compacted closure environments. -/
def Growth (w : World vs) (r : Result) : Prop :=
  ∃ s, Grows w.logical s ∧ Heaps (s.map pack) r.2 ∧
    s.size ≤ max w.logical.size (limit r.1) ∧ Prefix w.actual r.2

theorem realizeGrowth (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) (w : World vs) {v}
    (ev : evalAt n vs (source q) = .ok v) :
    Represents w v (executeOpen ready q fr w) ∧ Growth w (executeOpen ready q fr w) ∧
      Tracks w.logical w.ps (Root.of x) (executeOpen ready q fr w).1 := by
  obtain ⟨res,j,saved,done,prod,_⟩ := realizeOn (A := fun _ => True)
    w.values w.closed w.backed w.valid ev (fun _ _ _ _ => trivial)
    ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  have tracked := prod.2 (.inr (q.output.emits (mask S)))
  obtain ⟨p,out,m,b,eq,rep,tr,grow,_⟩ := res.transition w.closed
  rw [eq] at done
  have same := (Prod.mk.inj (Except.ok.inj done)).1
  rw [← same] at tracked
  obtain ⟨a,all,_,_,_,_,_,raw,_⟩ := res
  unfold Joint.run at eq
  rw [raw] at eq
  change Except.ok (a,trim w.logical a all) = Except.ok (p,out) at eq
  cases eq
  let a := p
  have step := openStep q w.ps n w.matchHeap
  unfold StateT.run at raw
  rw [raw] at step
  obtain ⟨i,s,t,left,right,r,pre⟩ := transfer step ⟨_,rfl⟩
  change Except.ok (a,all.map pack) = Except.ok (i,s) at left
  cases left
  have sol := Except.ok.inj (((Worker.direct w.ps (compileDirect q) w.actual (terminatesOpen ready q fr w)).property n ⟨_,right⟩).symm.trans right)
  have rel : Heaps ((trim w.logical a all).map pack)
      (t.shrink (max w.actual.size (limit a))) := by
    rw [w.size,trim,show ∀ k, (all.shrink k).map pack = (all.map pack).shrink k from
      fun k => by apply Array.toList_inj.mp; simp]
    exact r.shrink _
  unfold executeOpen executeIn
  rw [sol]
  refine ⟨?_,⟨_,grow,rel,?_,?_⟩,tracked⟩
  case refine_3 =>
    intro i lt
    have bound : i < (t.shrink (max w.actual.size (limit a))).size := by
      rw [Array.size_shrink]
      have ht := (Array.getElem?_eq_some_iff.mp ((pre i lt).trans (Array.getElem?_eq_getElem lt))).choose
      omega
    rw [Array.getElem?_eq_getElem bound,Array.getElem_shrink,← Array.getElem?_eq_getElem]
    exact pre i lt
  case refine_2 =>
    unfold trim
    rw [Array.size_shrink]
    exact Nat.min_le_left _ _
  exact ⟨_,_,_,rel,rep,tr⟩

theorem realizeCompact (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) (w : World vs) {v}
    (ev : evalAt n vs (source q) = .ok v) :
    Represents w v (executeOpen ready q fr w) :=
  (realizeGrowth ready q fr w ev).1

def Observes (D : Yuta.Admission.Fams) (v u : Value) : Prop :=
  ∀ l b, viewAt (families D.sig) l v = .ok b ↔ viewAt (families D.sig) l u = .ok b

/-- One logical value independent of all physical choices. -/
theorem uniform (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) :
    ∃ v, Holds D true v (Yuta.Metatheory.run σ (S.at_ x)) ∧
      ∀ w : World vs, Represents w v (executeOpen ready q fr w) := by
  obtain ⟨v,hv,i,ev⟩ := (fundamental ready q fr).2
  exact ⟨v,hv,fun w => realizeCompact ready q fr w (ev i (Nat.le_refl _))⟩

/-- The two representations need not even have the same closure code,
number of cells, intermediate source terms or environment values. -/
theorem compareOpen {T : Yuta.Admission.Scope} {y : Expr} {τ : Yuta.Metatheory.Sub} {us : List Value}
    (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x) (fr : Environment q σ vs)
    (q' : Yuta.Admission.Issued D T y) (fr' : Environment q' τ us)
    (eq : Yuta.Metatheory.Join (Yuta.Metatheory.run σ (S.at_ x)) (Yuta.Metatheory.run τ (T.at_ y))) :
    ∃ v u, Observes D v u ∧
      (∀ w : World vs, Represents w v (executeOpen ready q fr w)) ∧
      (∀ w : World us, Represents w u (executeOpen ready q' fr' w)) := by
  obtain ⟨v,hv,l⟩ := uniform ready q fr
  obtain ⟨u,hu,r⟩ := uniform ready q' fr'
  exact ⟨v,u,hv.sameView hu (Yuta.Typing.rawSN ready .nil (fundamental ready q fr).1) eq,l,r⟩

def inlineTerm (S : Yuta.Admission.Scope) (σ : Yuta.Metatheory.Sub) (x : Expr) :=
  Yuta.Metatheory.run (Yuta.Metatheory.run σ ∘ S.sub) x

theorem inlineJoin (S : Yuta.Admission.Scope) (σ : Yuta.Metatheory.Sub) (x : Expr) :
    Yuta.Metatheory.Join (Yuta.Metatheory.run σ (S.at_ x)) (({} : Yuta.Admission.Scope).at_ (inlineTerm S σ x)) := by
  unfold Yuta.Admission.Scope.at_
  rw [Yuta.Admission.runPlace]
  have l := joinPlace (Yuta.Metatheory.run σ ∘ S.sub) x (Yuta.Metatheory.run σ ∘ S.sub) (fun _ _ => Yuta.Metatheory.Join.refl _)
  have r := joinPlace Expr.var (inlineTerm S σ x) Expr.var (fun _ _ => Yuta.Metatheory.Join.refl _)
  rw [Yuta.Metatheory.idRun] at r
  exact l.symm.trans r

/-- Compare a shared environment to a separately checked, syntactically
inlined program. No equation about their allocation traces is assumed. -/
theorem substitution (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) (inlineQ : Yuta.Admission.Issued D {} (inlineTerm S σ x)) :
    ∃ v u, Observes D v u ∧
      (∀ w : World vs, Represents w v (executeOpen ready q fr w)) ∧
      Denotes D (({} : Yuta.Admission.Scope).at_ (inlineTerm S σ x)) u (Closure.execute ready inlineQ) ∧
      Denotes D (({} : Yuta.Admission.Scope).at_ (inlineTerm S σ x)) u (executeCompact ready inlineQ) := by
  obtain ⟨v,hv,l⟩ := uniform ready q fr
  obtain ⟨u,a,b⟩ := preservation ready inlineQ
  exact ⟨v,u,hv.sameView a.1 (Yuta.Typing.rawSN ready .nil (fundamental ready q fr).1)
    (inlineJoin S σ x),l,a,b⟩


/-- No issuance of the inlined source is needed to compare against its
normal form. The free variables supplied here are the visible names. -/
theorem normalForm (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (fr : Environment q σ vs) :
    ∃ v nf, Yuta.Metatheory.Star (inlineTerm S σ x) nf ∧ Yuta.Metatheory.Compute.settled nf = true ∧
      (∀ l b, viewAt (families D.sig) l v = .ok b ↔
        Yuta.Observation.payload (families D.sig) l nf = .ok b) ∧
      ∀ w : World vs, Represents w v (executeOpen ready q fr w) := by
  obtain ⟨v,hv,go⟩ := uniform ready q fr
  obtain ⟨nf,path,settled,views,_⟩ := hv.normal (Yuta.Typing.rawSN ready .nil (fundamental ready q fr).1)
  have j : Yuta.Metatheory.Join (inlineTerm S σ x) (Yuta.Metatheory.run σ (S.at_ x)) := by
    unfold Yuta.Admission.Scope.at_
    rw [Yuta.Admission.runPlace]
    exact joinPlace _ x _ (fun _ _ => Yuta.Metatheory.Join.refl _)
  exact ⟨v,nf,Yuta.Typing.starOf (j.trans path.join) settled,settled,views,go⟩

theorem composeMaps {Γ Δ Θ : Ctx} {τ : Yuta.Metatheory.Sub} (ready : Yuta.Typing.Ready D.sig)
    (a : Yuta.Typing.Maps D.sig σ Γ Δ) (b : Yuta.Typing.Maps D.sig τ Δ Θ) :
    Yuta.Typing.Maps D.sig (Yuta.Metatheory.run τ ∘ σ) Γ Θ := by
  intro i c atI
  have ty := Yuta.Typing.substitution ready.tidy (a i c atI) b
  rw [Yuta.Metatheory.runRun] at ty
  exact ty

/-- Derive liveness from the actual budget. Unrequested slots can be
represented by absent values. -/
theorem environment (q : Yuta.Admission.Issued D S x) (maps : Yuta.Typing.Maps D.sig σ S.ctx [])
    (size : S.names.length ≤ vs.length)
    (loose : ∀ i v, vs[i]? = some v → Holds D false v (Yuta.Metatheory.run σ (S.sub i)))
    (full : ∀ i v, Asked S x q.cost.den i → vs[i]? = some v → Holds D true v (Yuta.Metatheory.run σ (S.sub i))) :
    Environment q σ vs := by
  refine ⟨loose,maps,?_,fun i v _ => full i v⟩
  intro i _ h
  obtain ⟨u,_,lt⟩ := h
  have hit := List.getElem?_eq_getElem lt
  have live : S.names[i].live = true := fitsLive (u := fun _ => q.cost.den i)
    (q.budget i ⟨S.names[i],.univ 0⟩ (by simp [Yuta.Admission.Scope.frame,hit])) u
  exact ⟨by simp [mask,hit,live],Nat.lt_of_lt_of_le lt size⟩

namespace Tests
def lin : Binder := ⟨.linear,.univ 0⟩
def dup : Yuta.Metatheory.Sub := fun _ => .var 0

/-- The ordinary type map does not check the two uses of one linear input. -/
theorem contraction (d : Yuta.Typing.Sig) :
    Yuta.Typing.Maps d dup [lin,lin] [lin] ∧
    Yuta.Typing.Budget [lin,lin] (fun _ => 1) ∧
    ¬ Yuta.Typing.Budget [lin] (fun _ => 1 + 1) := by
  refine ⟨?_,?_,?_⟩
  · intro i b hit
    have var := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := d) (g := [lin]) (b := lin) (i := 0) rfl
    cases i with
    | zero => cases hit; simpa [lin,dup,lift,mapVars] using var
    | succ i => cases i with
      | zero => cases hit; simpa [lin,dup,lift,mapVars] using var
      | succ i => simp at hit
  · intro i b hit
    have e : b ∈ [lin,lin] := List.mem_of_getElem? hit
    simp at e
    subst b; exact (by decide : YutaUsage.Fits lin.mode 1)
  · intro cap
    exact (by decide : ¬ YutaUsage.Fits lin.mode (1+1)) (cap 0 lin rfl)
end Tests


/-- Open substitution followed by any realizing closing environment. -/
theorem openSubstitution {Δ : Ctx} {τ : Yuta.Metatheory.Sub}
    (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D S x)
    (a : Yuta.Typing.Maps D.sig σ S.ctx Δ) (b : Yuta.Typing.Maps D.sig τ Δ [])
    (fr : Environment q (Yuta.Metatheory.run τ ∘ σ) vs) :
    Yuta.Typing.Types D.sig Δ (Yuta.Metatheory.run σ (S.at_ x)) (Yuta.Metatheory.run σ q.ty) ∧
    Yuta.Typing.Types D.sig [] (Yuta.Metatheory.run τ (Yuta.Metatheory.run σ (S.at_ x))) (Yuta.Metatheory.run τ (Yuta.Metatheory.run σ q.ty)) ∧
    ∃ v, Holds D true v (Yuta.Metatheory.run τ (Yuta.Metatheory.run σ (S.at_ x))) ∧
      ∀ w : World vs, Represents w v (executeOpen ready q fr w) := by
  have ty := Yuta.Typing.substitution ready.tidy q.typed a
  refine ⟨ty,Yuta.Typing.substitution ready.tidy ty b,?_⟩
  rw [Yuta.Metatheory.runRun]
  exact uniform ready q fr


/-- The checker returns the executable together with a proof referring to
the existing machine. All reference execution is in Prop. -/
structure Program (D : Yuta.Admission.Fams) (x : Expr) where
  fn : Fn
  total : ∃ i, Succeeds (old i (entry fn))
  certificate : ∃ (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D {} x),
    Related D (({} : Yuta.Admission.Scope).at_ x) (Closure.execute ready q) (Closure.run fn total)

def program (ready : Yuta.Typing.Ready D.sig) (q : Yuta.Admission.Issued D {} x) : Program D x :=
  ⟨compileDirect q,live ready q,ready,q,preservation ready q⟩

def checkCompact (d : Surface.Kernel) (x : Expr) : E (Program d.fams x) :=
  let ready := d.log.tabled.table.2.ready
  CheckedEmission.checkWith ready x (program ready)

def runCompact (d : Surface.Kernel) (x : Expr) : E Result := do
  let p ← checkCompact d x
  return Closure.run p.fn p.total

namespace Tests
private def many := YutaUsage.Grant.reuse
private def bit := Expr.fam "B" []
private def valB (j : Nat) := Expr.intro "B" j []
private def capture (i : Nat) := Expr.app (.app
  (.lam .once many bit (.lam .once many bit (.lam .once many bit (.var i))))
    (valB 1)) (valB 0)
private def compare (x : Expr) : Option (Result × Result) := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let t := d.entry x
  return (← (Closure.checkRun d t).toOption,← (runCompact d t).toOption)
private def root (r : Result) : Option Cell := do
  let i ← r.1
  r.2[i]?
private def widths (i : Nat) : Option (Nat × Nat) := do
  let (a,b) ← compare (capture i)
  let .fn g _ ← root a | none
  let .fn h _ ← root b | none
  return (g.length,h.length)

#guard widths 0 == some (2,0)
#guard widths 1 == some (2,1)
#guard widths 2 == some (2,1)
#guard (widths 3).isNone

private def tags (x : Expr) : Option (Nat × Nat) := do
  let (a,b) ← compare x
  let .node _ i _ ← root a | none
  let .node _ j _ ← root b | none
  return (i,j)

#guard tags (.app (capture 2) (valB 0)) == some (1,1)
#guard tags (.app (capture 1) (valB 1)) == some (0,0)
#guard tags (.split (.pack (.sigma many many bit bit) (valB 1) (valB 0)) bit (.var 1)) == some (1,1)

private def recurse : Option Nat := do
  let d ← (default : Surface.Kernel).push
    (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none)
  let ty := Expr.fam "N" []
  let z := Expr.intro "N" 0 []
  let step := Expr.lam .once many ty (.lam .once many ty (.var 0))
  let t := Expr.elim "N" [[],[true]] (.lam .many .index ty ty)
    [z,step] (.intro "N" 1 [.intro "N" 1 [z]])
  let .node _ i _ ← root (← (runCompact d (d.entry t)).toOption) | none
  return i
#guard recurse == some 0
end Tests


/-- Shared declarations and an independently issued program may disagree
on allocation count and on the captured bodies; compare their observations. -/
def Equivalent (D : Yuta.Admission.Fams) (x y : Expr) (l r : Result) :=
  ∃ v u, Denotes D x v l ∧ Denotes D y u r ∧ Observes D v u

theorem sequence {r : List Bool} {y : Expr} (T : Yuta.Admission.Table D)
    (c : BindSeq D [] r y) (q : Yuta.Admission.Issued D {} x)
    (eq : Yuta.Metatheory.Join (({} : Yuta.Admission.Scope).at_ x) y) :
    ∃ n, ∀ k ≥ n, ∃ p s, c.exec k [] #[] = .ok (p,s) ∧
      Equivalent D (({} : Yuta.Admission.Scope).at_ x) y
        (executeCompact T.ready q) (p,s.map pack) := by
  obtain ⟨v,_,left⟩ := preservation T.ready q
  obtain ⟨u,hu,n,steps⟩ := start T c
  refine ⟨n,fun k hk => ?_⟩
  obtain ⟨p,s,z,b,done,rep,_,tr,_⟩ := steps k hk
  have sn := Yuta.Typing.rawSN T.ready .nil q.typed
  refine ⟨p,s,done,v,u,left,?_,left.1.sameView hu sn eq⟩
  exact ⟨hu,s,.inl rfl,rep,z,b,tr⟩

namespace Tests
def atom : Value := .node "B" 1 []
def pairValue : Value := .pair true true atom atom

/-- The address of the result, not just the heap size, can differ. -/
theorem differentRoots :
    ∃ s t, sharedC = .ok (some 1,s) ∧ inlineC = .ok (some 2,t) ∧
      Rep s pairValue (some 1) ∧ Rep t pairValue (some 2) ∧ s.size ≠ t.size := by
  let a : Box := .node "B" 1 []
  refine ⟨#[a,.pair true true (some 0) (some 0)],
    #[a,a,.pair true true (some 0) (some 1)],rfl,rfl,?_,?_,by decide⟩
  · exact .pair (p := some 0) (q := some 0) rfl (.node (ps := []) rfl .nil) (.node (ps := []) rfl .nil)
  · exact .pair (p := some 0) (q := some 1) rfl (.node (ps := []) rfl .nil) (.node (ps := []) rfl .nil)
end Tests

#print axioms simulation
#print axioms preservation
#print axioms uniform
#print axioms compareOpen
#print axioms normalForm
#print axioms substitution
#print axioms openSubstitution
#print axioms sequence
#print axioms Tests.contraction
#print axioms Tests.differentRoots
end AutoRegion.HeapRelation

