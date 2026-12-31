import JointPreservation

/-! Evaluate one checked subterm and bind the result for its continuation.
The split is on demand, not on allocation order. All sets of addresses,
ownership transfers and heap invariants below live in Prop. -/

namespace AutoRegion.Joint

section
open Research.Ownership

variable {m m' : Heap} {a b c f frame total : Rights}

private theorem putJoin {p : Addr} (j : Join a c total) (free : c p = none) (v : Option Gen) :
    Join (put a p v) c (put total p v) := by
  intro i
  by_cases eq : i = p
  · subst i; exact .inr ⟨free,by simp [put]⟩
  · simpa [put,eq] using j i

/-- The same physical steps run with the continuation's tickets alongside
the evaluator's own tickets. None of the extra tickets is consumed. -/
theorem liftTrace (tr : Trace m a m' b) (ok : Valid m a frame)
    (jc : Join c f frame) (ja : Join a c total) :
    ∃ out, Trace m total m' out ∧ Join b c out := by
  induction tr generalizing total with
  | done => exact ⟨total,.done,ja⟩
  | @more h a s r _ _ step _ ih =>
    have valid := (preserves step ok).1
    suffices ∃ u, Step h total s u ∧ Join r c u by
      obtain ⟨u,next,j⟩ := this
      obtain ⟨out,tail,keep⟩ := ih valid j
      exact ⟨out,.more next tail,keep⟩
    cases step with
    | store tk => exact ⟨total,.store (ja.exclusive tk).2,ja⟩
    | swap tk other ne => exact ⟨total,.swap (ja.exclusive tk).2 (ja.exclusive other).2 ne,ja⟩
    | dispose tk => exact ⟨_,.dispose (ja.exclusive tk).2,putJoin ja (ja.exclusive tk).1 none⟩
    | @issue _ _ p v _ _ allocates =>
      have empty := (valid.exclusive (allocValid ok allocates).2.1).1
      have free : c p = none := by
        rcases jc p with ⟨e,_⟩|⟨_,e⟩
        · exact e
        · exact e.trans empty
      unfold alloc at allocates
      split at allocates
      · contradiction
      · rename_i vacant
        cases allocates
        exact ⟨_,.issue (p := p) (v := v) (by simp [alloc,vacant]),
          putJoin ja free (some (h p).gen)⟩

end

section
open Yuta.Term (Uses)
open Yuta.Admission (Scope)
open Surface.Machine (used Value)
open Research.Ownership (Heap Rights Join Valid put transfer)

/-- Move the two disjoint parts of a frame to either side of the same heap. -/
theorem regroup {a b f c total : Rights} (v : Join a b total) (j : Join c f b) :
    ∃ e, Join a f e ∧ Join c e total := by
  refine ⟨fun i => if a i = none then f i else a i,?_,?_⟩
  all_goals
    intro i
    rcases v i with ⟨x,y⟩|⟨x,y⟩ <;> rcases j i with ⟨z,t⟩|⟨z,t⟩ <;> grind

variable {s : Store} {m : Heap} {a f : Rights} {x : Value} {z : Nat}

/-- A frame ticket can be transferred to a new exclusive binding when
no demanded old name or field aliases its address. The store is unchanged. -/
theorem takeRoot {P S : Scope} {ps : List Ptr} {v : Uses} {gen : Nat} {d : YutaUsage.D}
    (fit : Layout P ps v s m a f) (ticket : f z = some gen)
    (away : ∀ j, used v j → ps[j]?.getD none ≠ some z)
    (rep : Rep s x (some z))
    (noEdge : ∀ {i : Nat} {box : Box}, s[i]? = some box → ∀ p ∈ box.children, p ≠ some z)
    (names : S.names = .pass .linear :: P.names) (head : d.get 1 ≠ 0) :
    Layout S (some z::ps) (Yuta.Metatheory.push d v) s m (put a z (some gen)) (put f z none) := by
  have diff {j q} (read : used v j) (atJ : slots ps j = some q) : q.slot ≠ z := by
    obtain ⟨p,e,rfl⟩ := Option.map_eq_some_iff.mp atJ
    exact fun eq => away j read (eq ▸ e)
  refine ⟨(transfer fit.valid.comm ticket).comm,?_,fit.ok,fit.stored,?_,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨k,tk⟩
      by_cases e : i = z
      · subst i; exact ⟨0,ref z,by simp [names],head,rfl,rfl⟩
      · obtain ⟨j,q,l,u,atJ,eq⟩ := (fit.assigned i).mp ⟨k,by simpa [put,e] using tk⟩
        exact ⟨j+1,q,by simp [names,l],u,atJ,eq⟩
    · rintro ⟨(_|j),q,l,u,atJ,rfl⟩
      · change some (ref z) = some q at atJ
        cases atJ
        exact ⟨gen,by simp [put]⟩
      · obtain ⟨k,tk⟩ := (fit.assigned q.slot).mpr
          ⟨j,q,by simpa [names] using l,u,atJ,rfl⟩
        exact ⟨k,by simp [put,diff (j := j) u atJ,tk]⟩
  · rintro (_|j) q u atJ
    · change some (ref z) = some q at atJ
      cases atJ
      have lt : z < s.size := rep.bound
      exact ⟨payload z s[z],by simp [Cells.graph,lt]⟩
    · exact fit.live j q u atJ
  · rintro (_|j) q l u atJ (_|k) p w atK eq
    · rfl
    · change some (ref z) = some q at atJ
      cases atJ
      exact (diff (j := k) w atK eq).elim
    · change some (ref z) = some p at atK
      cases atK
      exact (diff (j := j) u atJ eq.symm).elim
    · exact congrArg Nat.succ (fit.privateRoot j q (by simpa [names] using l) u atJ k p w atK eq)
  · rintro p n load q mem ⟨(_|j),r,l,u,atJ,eq⟩
    · change some (ref z) = some r at atJ
      cases atJ
      unfold Cells.graph at load
      split at load <;> try contradiction
      obtain ⟨box,read,rfl⟩ := Option.map_eq_some_iff.mp load
      obtain ⟨(_|i),child,e⟩ := List.mem_filterMap.mp mem
      · contradiction
      · cases e
        exact noEdge read _ child (congrArg some eq.symm)
    · exact fit.fields _ _ load _ mem ⟨j,r,by simpa [names] using l,u,atJ,eq⟩
end

section
open Yuta.Term (Uses)
open Surface.Machine (Value used)
open Research.Ownership (Heap Rights Valid active)

variable {h s : Store} {m m' : Heap} {a b f : Rights} {g : List Value}
  {ps : List Ptr} {v : Uses}

/-- Demanded roots outside the local fragment are held by the frame.
Their representations survive the entire transition. -/
theorem frameRoots (back : Backed h m) (ok : Valid m a f) (env : RepOn h g ps v)
    (away : ∀ j, used v j → Allowed (fun z => a z = none) (ps[j]?.getD none))
    (tr : Transition h m a s m' b) :
    RepOn s g ps v ∧ ∀ j, used v j → ∀ z, ps[j]?.getD none = some z → ∃ k, f z = some k := by
  have held (j) (d : used v j) (i) (eq : ps[j]?.getD none = some i) : ∃ k, f i = some k := by
    have bound := (env j d).bound
    rw [eq] at bound
    have lt : i < h.size := bound
    have live : active m i = some (m i).gen := by simp [active,back i,lt]
    rcases ok i with ⟨_,e⟩ | ⟨_,e⟩
    · exact ⟨_,e.trans live⟩
    · rw [away j d i eq,live] at e
      contradiction
  refine ⟨?_,held⟩
  intro j d
  have r := env j d
  cases eq : ps[j]?.getD none with
  | none =>
    rw [eq] at r
    generalize g[j]?.getD .absent = x at r ⊢
    cases r; exact .absent
  | some i =>
    obtain ⟨gen,ticket⟩ := held j d i eq
    rw [eq] at r
    exact ((tr.frame back ok).2 i gen ticket).2.2 _ r

end

section
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open IssuedMemory (Mem)
open Research.Ownership (Rights)
variable {P : Scope} {ps : List Ptr} {u v : Uses} {h : Store} {m : Mem}
  {a f b f' : Rights}

theorem outsideRoots (fit : Layout P ps (plus u v) h m a f)
    (right : Layout P ps v h m b f')
    (last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus u v) i) :
    ∀ j, used u j → Allowed (fun z => b z = none) (ps[j]?.getD none) := by
  intro j read z atJ
  cases e : b z with
  | none => rfl
  | some k =>
    obtain ⟨i,p,lin,paid,slot,loc⟩ := (right.assigned z).mp ⟨k,e⟩
    have root : slots ps j = some (ref z) := by simp [slots,atJ]
    have eq := fit.privateRoot i p lin paid.right slot j (ref z) read.left root loc.symm
    subst j
    exact (paid (last i lin u v rfl read).2).elim

theorem Layout.available (fit : Layout P ps u h m a f) (back : Backed h m) :
    Available (fun z => a z = none) h := by
  constructor
  · intro i beyond
    cases e : a i with
    | none => rfl
    | some k =>
      obtain ⟨_,_,present⟩ := Research.Ownership.current fit.valid e
      rw [back,ite_eq_right (Nat.not_lt.mpr beyond)] at present
      contradiction
  · rintro i box load _ child j rfl
    exact fieldShared fit load (p := ref j) (List.mem_filterMap.mpr ⟨_,child,rfl⟩)
end

section
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open IssuedMemory (Fits Mem)
open Research.Ownership (Rights Valid)
open Regions (Ref Present)

variable {P T : Scope} {ps : List Ptr} {g : List Value} {v : Uses}
  {h s : Store} {m m' : Mem} {c f₀ f' : Rights} {x : Value} {p : Ptr}

private theorem representedRoot (rep : Rep s x p) {q : Ref}
    (atSlot : p.map ref = some q) : Present (graph s) q := by
  obtain ⟨j,rfl,rfl⟩ := Option.map_eq_some_iff.mp atSlot
  have lt : j < s.size := rep.bound
  exact ⟨payload j s[j],by simp [graph,Cells.graph,Array.getElem?_eq_getElem lt]⟩

theorem restoreLayout (fit : Layout P ps v h m c f₀)
    (ok : Valid m' c f') (closed : Closed s) (bk : Backed s m')
    (env : RepOn s g ps v)
    (edges : ∀ {i : Nat} {b : Box}, s[i]? = some b → ∀ p ∈ b.children,
      ∀ j, p = some j → c j = none) :
    Layout P ps v s m' c f' := by
  refine ⟨ok, fit.assigned, closed.graphOK, ?_, ?_, fit.privateRoot, ?_⟩
  · intro q n read
    unfold Cells.graph at read
    split at read <;> try contradiction
    obtain ⟨b,load,rfl⟩ := Option.map_eq_some_iff.mp read
    rw [bk,ite_eq_left (Array.getElem?_eq_some_iff.mp load).choose]
    rfl
  · intro i q paid hit
    exact representedRoot (env i paid) hit
  · intro q n read r mem held
    unfold Cells.graph at read
    split at read <;> try contradiction
    obtain ⟨b,load,rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨p,child,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨j,rfl,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨_,owns⟩ := (fit.assigned _).mpr held
    cases (edges load _ child j rfl).symm.trans owns

/-- A result not owned by the continuation can be bound without a new ticket. -/
theorem shareResult {b : YutaUsage.Mode} {d : YutaUsage.D}
    (fit : Layout P ps v s m' c f') (names : T.names = b :: P.names)
    (nonlin : ∀ z, p = some z → b ≠ .pass .linear) (rep : Rep s x p)
    (away : ∀ j, p = some j → c j = none) :
    Layout T (p::ps) (Yuta.Metatheory.push d v) s m' c f' := by
  have env : slots (p::ps) = IssuedMemory.push (p.map ref) (slots ps) := by
    funext j; cases j <;> rfl
  unfold Layout Cells.Layout
  rw [env]
  apply Fits.share (v := Yuta.Metatheory.push d v) fit names
  intro q hit _
  obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨nonlin j e,representedRoot rep hit,away j e⟩
end

open Yuta.Term Yuta.Metatheory Surface.Machine
open Yuta.Admission
open YutaUsage (Mode)

variable {D : Fams} {S : Scope} {t A : Expr} {u v : Uses}
  {live : List Bool} {g : List Value} {ρ : Sub} {x : Value}

/-- The original substitution is extended by the denotation of the result.
Only the continuation's own demand is needed for old slots. -/
theorem frameNext (sig : Yuta.Typing.Tidy D.sig)
    (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ t) A)
    (fr : Frame D true live g S ρ (fun j => Asked S t u j ∨ used v j))
    (hv : Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)))
    {mode : Mode} {d : YutaUsage.D} (head : YutaUsage.Fits mode d) :
    Frame D true (mode.live::live) (x::g) (S.bind ⟨mode,A⟩)
      (Yuta.Metatheory.Sub.put ρ (Yuta.Metatheory.run ρ (S.at_ t))) (used (Yuta.Metatheory.push d v)) :=
  fr.push hv.less (Yuta.Typing.substitution sig ty fr.typed)
    (fun _ h => .inr h) (fun _ => fitsLive (u := Yuta.Metatheory.push d v) head) id

open IssuedMemory (Mem Permits)
open Research.Ownership (Rights put)

variable {P : Scope} {h s : Store} {ps : List Ptr} {m m' : Mem}
  {a b f pool held total : Rights} {mode : Mode} {d : YutaUsage.D} {c : Code} {p : Ptr}

open IssuedMemory (inheritMode inherit_linear allows)
variable {src : Root}

/-- Binding a returned value uses exactly the same restriction as
binding a variable by substitution in IssuedMemory.view. -/
def receive (P : Scope) (pick : Option Nat) (c : Code) (r : Root) (b : Binder) :=
  P.bind ⟨inheritMode P b.mode (delivered pick c r),b.ty⟩

theorem resultPermits (perm : Permits P S) :
    Permits (P.bind ⟨inheritMode P mode src,A⟩) (S.bind ⟨mode,A⟩) := by
  rintro (_|j) l
  · change some (inheritMode P mode src) = some (.pass .linear) at l
    simp only [Option.some.injEq,inherit_linear] at l
    exact congrArg some l.1
  · exact perm j l

private theorem moveJoin {z k : Nat} (j : Research.Ownership.Join b held total)
    (tk : b z = some k) :
    Research.Ownership.Join (put held z (some k)) (put b z none) total := by
  intro i
  by_cases e : i = z
  · subst i; exact .inr ⟨by simp [put],by simp [put,(j.exclusive tk).2]⟩
  · simpa [put,e] using j.comm i

-- The frame grows by exactly the part of the evaluated fragment that
-- was not transferred to the new binder. No live ticket is discarded.
private theorem bindResult (fit : Layout P ps v s m' held pool)
    (region : Research.Ownership.Join b f pool) (all : Research.Ownership.Join b held total)
    (rep : Rep s x p) (away : Allowed (fun z => held z = none) p)
    (sep : ∀ z, p = some z → (∃ k, b z = some k) → ∀ j, used v j → ps[j]?.getD none ≠ some z)
    (grant : allows P src → Private s b p) (head : YutaUsage.Fits mode d) (ty : Expr) :
    ∃ owned rest frame, Research.Ownership.Join owned rest total ∧
      Research.Ownership.Join rest f frame ∧
      Layout (P.bind ⟨inheritMode P mode src,ty⟩) (p::ps) (Yuta.Metatheory.push d v) s m' owned frame := by
  by_cases has : ∃ z, p = some z ∧ inheritMode P mode src = .pass .linear
  · obtain ⟨z,rfl,lin⟩ := has
    rw [lin]
    rw [inherit_linear] at lin
    obtain ⟨⟨k,tk⟩,noEdge⟩ := grant lin.2 z rfl
    have read : d.get 1 ≠ 0 := by
      rw [lin.1] at head
      rw [head.exact rfl]
      decide
    exact ⟨_,_,_,moveJoin all tk,putJoin region (region.exclusive tk).1 none,
      takeRoot fit (region.exclusive tk).2 (sep z rfl ⟨k,tk⟩) rep noEdge rfl read⟩
  · exact ⟨held,b,pool,all.comm,region,
      shareResult fit rfl (fun z eq l => has ⟨z,eq,l⟩) rep away⟩

/-- The whole trace still has the original external frame. Its final
rights split into the active names and the retained region. Together
with that external frame the region is the next layout's frame. -/
def Returned (P : Scope) (ps : List Ptr) (g : List Value) (v : Uses)
    (h : Store) (m : Mem) (a f : Rights) (d : YutaUsage.D)
    (x : Value) (answer : E (Ptr × Store)) : Prop :=
  ∃ p s m' total owned rest frame,
    answer = .ok (p,s) ∧ Rep s x p ∧ RepOn s (x::g) (p::ps) (Yuta.Metatheory.push d v) ∧
    Transition h m a s m' total ∧ Research.Ownership.Join owned rest total ∧
    Research.Ownership.Join rest f frame ∧
    Layout P (p::ps) (Yuta.Metatheory.push d v) s m' owned frame

/-- The proof uses the enclosing split once. In particular the remainder
is the demand of the continuation, not the uses internal to a redex. -/
theorem layoutFrom {n : Nat} (ad : Admit D S true t u)
    (origin : Origin n h (project none (plan S.names.length u) ps) c src) (perm : Permits P S)
    (last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus u v) i)
    (env : RepOn h g ps (plus u v)) (fit : Layout P ps (plus u v) h m a f)
    (back : Backed h m) (head : YutaUsage.Fits mode d) (ty : Expr)
    (ev : evalAt n (project .absent (plan S.names.length u) g) c = .ok x) :
    Returned (receive P (P.consume t) c src ⟨mode,ty⟩) ps g v h m a f d x
      (execute (P.consume t) c (plan S.names.length u) ps n h) := by
  obtain ⟨mine,kept,fl,fr,j,jl,_,left,right⟩ := fit.separate (u := u) (v := v) rfl last
  obtain ⟨now,later⟩ := RepOn.split.mp env
  have roots := outsideRoots fit right last
  have other := outsideRoots (u := v) (v := u) (by rw [plusComm]; exact fit) left
    (by rw [plusComm]; exact last)
  obtain ⟨p,s,final,b,step,rep,tr,ok,away,world,grant,_⟩ :=
    simulateOn ad perm (IssuedMemory.partLast last rfl) now left back roots
      (Layout.available right back) ev origin
  obtain ⟨old,held⟩ := frameRoots back left.valid later other tr
  obtain ⟨pool,region,valid⟩ := regroup ok jl
  have cont := restoreLayout right valid tr.closed tr.backed old world.edges
  obtain ⟨total,trace,all⟩ := liftTrace tr.trace left.valid jl j
  obtain ⟨owned,rest,frame,split,external,next⟩ :=
    bindResult (src := delivered (P.consume t) c src) cont region all rep away (fun z _ ⟨_,tk⟩ i read eq => by
      obtain ⟨_,ticket⟩ := held i read z eq
      exact Research.Ownership.noDouble ok tk ticket) grant head ty
  exact ⟨p,s,final,total,owned,rest,frame,step,rep,old.cons rep,
    ⟨trace,tr.backed,tr.closed,tr.keep⟩,split,external,next⟩

theorem layoutStep {n : Nat} (ad : Admit D S true t u)
    (emits : Emits D.sig S live t c) (perm : Permits P S)
    (last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus u v) i)
    (env : RepOn h g ps (plus u v)) (fit : Layout P ps (plus u v) h m a f)
    (back : Backed h m) (head : YutaUsage.Fits mode d) (ty : Expr)
    (ev : evalAt n (project .absent (plan S.names.length u) g) c = .ok x) :
    Returned (receive P (P.consume t) c (Root.of t) ⟨mode,ty⟩) ps g v h m a f d x
      (execute (P.consume t) c (plan S.names.length u) ps n h) :=
  layoutFrom ad (fun _ prod => prod.2 (.inr emits)) perm last env fit back head ty ev

theorem lastNext (last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus u v) i)
    (head : YutaUsage.Fits mode d) :
    ∀ j, (P.bind ⟨inheritMode P mode src,A⟩).names[j]? = some (.pass .linear) →
      Last (Yuta.Metatheory.push d v) j := by
  rintro (_|i) l
  · change some (inheritMode P mode src) = some (.pass .linear) at l
    simp only [Option.some.injEq,inherit_linear] at l
    rw [l.1] at head
    apply lastOfOnce
    rw [head.exact rfl]
    rfl
  · have tailLast := IssuedMemory.partLast last (plusComm u v) i l
    intro before after eq paid
    exact tailLast (tail before) (tail after) (congrArg tail eq) paid

/-- A single result for both an open subderivation and a full checked
term. Only the next binder's declared mode and its use in the continuation
are needed. No result address or post-evaluation invariant is assumed. -/
def EvaluationWith (D : Fams) (S P : Scope) (t A : Expr) (c : Code)
    (live : List Bool) (g : List Value) (ρ : Sub) (u v : Uses)
    (post : Scope → Value → Nat → Prop) (mode : Mode) (d : YutaUsage.D) : Prop :=
  let T := Yuta.Metatheory.run ρ (S.at_ t)
  let next := receive P (P.consume t) c (Root.of t) ⟨mode,A⟩
  let bill := Yuta.Metatheory.push d v
  ∃ w x, Star T w ∧ Compute.settled w = true ∧ Yuta.Typing.Types D.sig [] w (Yuta.Metatheory.run ρ A) ∧
    Holds D true x T ∧
    (∀ l y, viewAt (families D.sig) l x = .ok y ↔ Yuta.Observation.payload (families D.sig) l w = .ok y) ∧
    Frame D true (mode.live::live) (x::g) (S.bind ⟨mode,A⟩) (Yuta.Metatheory.Sub.put ρ T) (used bill) ∧
    Frame D true (mode.live::live) (x::g) (S.put mode (S.at_ t)) ρ (used bill) ∧
    Permits next (S.bind ⟨mode,A⟩) ∧
    (∀ i, next.names[i]? = some (.pass .linear) → Last bill i) ∧
    ∃ n, ∀ k ≥ n, computeAt k T = .ok w ∧
      evalAt k (project .absent (plan S.names.length u) g) c = .ok x ∧
      ShortCircuit.evalAt k (project .absent (plan S.names.length u) g) c = .ok x ∧
      post next x k

def Evaluation (D : Fams) (S P : Scope) (t A : Expr) (c : Code)
    (live : List Bool) (g : List Value) (ρ : Sub) (u v : Uses)
    (ps : List Ptr) (h : Store) (m : Mem) (a f : Rights) (mode : Mode) (d : YutaUsage.D) : Prop :=
  EvaluationWith D S P t A c live g ρ u v (fun next x k =>
    Returned next ps g v h m a f d x
      (execute (P.consume t) c (plan S.names.length u) ps k h)) mode d

/-- All rules admitted by the checker, including calls, splits and
recursive eliminations. The outer use split may itself be a sub-bill. -/
theorem preserveAll (ready : Yuta.Typing.Ready D.sig)
    (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ t) A) (ad : Admit D S true t u)
    (emits : Emits D.sig S live t c)
    (fr : Frame D true live g S ρ (fun j => Asked S t u j ∨ used v j))
    (perm : Permits P S)
    (last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus u v) i)
    (head : YutaUsage.Fits mode d) :
    EvaluationWith D S P t A c live g ρ u v (fun next x k =>
      ∀ {ps h m a f}, RepOn h g ps (plus u v) → Layout P ps (plus u v) h m a f →
        Backed h m → Returned next ps g v h m a f d x
          (execute (P.consume t) c (plan S.names.length u) ps k h)) mode d := by
  obtain ⟨w,x,steps,normal,typed,hv,view,n,ev⟩ :=
    typedEvaluation ready ty ad (fr.use id (fun _ _ h => .inl h)) emits
  refine ⟨w,x,steps,normal,typed,hv,view,frameNext ready.tidy ty fr hv head,
    fr.given hv.less (fun _ h => .inr h)
      (fun _ e => ⟨fitsLive (u := Yuta.Metatheory.push d v) head e,hv⟩),
    resultPermits (src := delivered (P.consume t) c (Root.of t)) perm,
    lastNext (src := delivered (P.consume t) c (Root.of t)) last head,n,?_⟩
  intro k ge
  obtain ⟨done,value,fast⟩ := ev k ge
  exact ⟨done,value,fast,fun env fit back => layoutStep ad emits perm last env fit back head A value⟩

theorem preserveLayout (ready : Yuta.Typing.Ready D.sig)
    (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ t) A) (ad : Admit D S true t u)
    (emits : Emits D.sig S live t c)
    (fr : Frame D true live g S ρ (fun j => Asked S t u j ∨ used v j))
    (perm : Permits P S)
    (last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus u v) i)
    (env : RepOn h g ps (plus u v)) (fit : Layout P ps (plus u v) h m a f)
    (back : Backed h m) (head : YutaUsage.Fits mode d) :
    Evaluation D S P t A c live g ρ u v ps h m a f mode d := by
  obtain ⟨w,x,steps,norm,typed,hv,view,bound,given,per,once,n,ev⟩ :=
    preserveAll ready ty ad emits fr perm last head
  refine ⟨w,x,steps,norm,typed,hv,view,bound,given,per,once,n,?_⟩
  intro k ge
  obtain ⟨done,value,fast,run⟩ := ev k ge
  exact ⟨done,value,fast,run env fit back⟩

/-- Specialize the same derivation to an enclosing checked budget.
Within preserves exact use at exclusive slots, including through weights. -/
theorem issuedPart {whole : Expr} (ready : Yuta.Typing.Ready D.sig) (q : Issued D S whole)
    (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ t) A) (ad : Admit D S true t u)
    (emits : Emits D.sig S live t c) (le : Within (plus u v) q.cost.den)
    (fr : Frame D true live g S ρ (fun j => Asked S t u j ∨ used v j))
    (perm : Permits P S) (env : RepOn h g ps q.cost.den)
    (fit : Layout P ps q.cost.den h m a f) (back : Backed h m)
    (head : YutaUsage.Fits mode d) :
    Evaluation D S P t A c live g ρ u v ps h m a f mode d := by
  have cap : Yuta.Typing.Budget S.frame (plus u v) :=
    fun i b e => Usage.fits le i (q.budget i b e)
  exact preserveLayout ready ty ad emits fr perm (fun _ l => linearLast cap (perm _ l))
    (env.within le) (fit.within (fun _ l => linearLast q.budget (perm _ l)) le) back head

/-- At the checker boundary the continuation has no other demands.
The existing usage proof supplies Last for every exclusive grant. -/
theorem issuedLayout (ready : Yuta.Typing.Ready D.sig) (q : Issued D S t)
    (fr : Frame D true live g S ρ (Asked S t q.cost.den))
    (perm : Permits P S) (env : RepOn h g ps q.cost.den)
    (fit : Layout P ps q.cost.den h m a f) (back : Backed h m)
    (head : YutaUsage.Fits mode d) :
    Evaluation D S P t q.ty (q.output.code live) live g ρ q.cost.den zero ps h m a f mode d := by
  refine issuedPart ready q q.typed q.admit (q.output.emits live)
    (by rw [plusZero]; exact Usage.self _) (fr.use id ?_) perm env fit back head
  rintro _ _ (read|read)
  · exact read
  · exact (read rfl).elim

/-- Use the new layout immediately under a visible substitution. No
physical premises are required of the second open derivation. -/
theorem Evaluation.follow {t' A' : Expr} {c' : Code} {u' v' : Uses}
    {mode' : Mode} {d' : YutaUsage.D}
    (ev : Evaluation D S P t A c live g ρ u v ps h m a f mode d)
    (ready : Yuta.Typing.Ready D.sig)
    (ty : Yuta.Typing.Types D.sig (S.put mode (S.at_ t)).ctx ((S.put mode (S.at_ t)).at_ t') A')
    (ad : Admit D (S.put mode (S.at_ t)) true t' u')
    (code : Emits D.sig (S.put mode (S.at_ t)) (mode.live::live) t' c')
    (split : Yuta.Metatheory.push d v = plus u' v') (head : YutaUsage.Fits mode' d') :
    let next := receive P (P.consume t) c (Root.of t) ⟨mode,A⟩
    ∃ x, Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧ ∃ n, ∀ k ≥ n, ∃ p s m' total owned rest frame,
      execute (P.consume t) c (plan S.names.length u) ps k h = .ok (p,s) ∧
      Transition h m a s m' total ∧ Research.Ownership.Join owned rest total ∧
      Research.Ownership.Join rest f frame ∧
      Evaluation D (S.put mode (S.at_ t)) next t' A' c' (mode.live::live) (x::g)
        ρ u' v' (p::ps) s m' owned frame mode' d' := by
  obtain ⟨_,x,_,_,_,hv,_,_,fr,perm,last,n,steps⟩ := ev
  refine ⟨x,hv,n,?_⟩
  intro k ge
  obtain ⟨_,_,_,p,s,m',total,owned,rest,frame,step,_,env,tr,j,r,fit⟩ := steps k ge
  rw [split] at fr last env fit
  refine ⟨p,s,m',total,owned,rest,frame,step,tr,j,r,
    preserveLayout ready ty ad code (fr.use id ?_) perm last env fit tr.backed head⟩
  rintro _ _ (ask|read)
  · exact ask.1.left
  · exact read.right

/-- The cached surface call runs the very same program with its
stored support. No second compilation is used to restore the layout. -/
theorem callLayout {kernel : Surface.Kernel} (call : kernel.Call t)
    (fr : Frame kernel.fams true (kernel.module.scope.names.map (·.live)) g kernel.module.scope ρ
      (Asked kernel.module.scope call.body call.issued.cost.den))
    (perm : Permits P kernel.module.scope) (env : RepOn h g ps call.issued.cost.den)
    (fit : Layout P ps call.issued.cost.den h m a f) (back : Backed h m)
    (head : YutaUsage.Fits mode d) :
    ∃ x, Holds kernel.fams true x (Yuta.Metatheory.run ρ (kernel.module.scope.at_ call.body)) ∧
      ∃ n, ∀ k ≥ n, Returned
        (receive P (P.consume call.body) call.program call.issued.output.root ⟨mode,call.issued.ty⟩)
        ps g zero h m a f d x (runCall P call ps k h) := by
  obtain ⟨_,x,_,_,_,hv,_,_,_,_,_,n,ev⟩ :=
    issuedLayout kernel.log.tabled.table.2.ready call.issued fr perm env fit back head
  rw [call_eq,call.issued.output.root_eq]
  exact ⟨x,hv,n,fun k ge => (ev k ge).2.2.2⟩

/-- In a visible application the original checker supplies the two
derivations and the actual parameter demand. An argument passed with
reuse is evaluated once. The body sees it through Scope.put. This
describes two successive invocations of execute, with a cut in between. -/
theorem issuedRedex {k : YutaUsage.Calls} {body : Expr} {out : Mode}
    (ready : Yuta.Typing.Ready D.sig) (q : Issued D S (.app (.lam k mode A body) t))
    (on : mode.live = true) (read : Reads body 0)
    (fr : Frame D true live g S ρ (used q.cost.den))
    (perm : Permits P S) (env : RepOn h g ps q.cost.den)
    (fit : Layout P ps q.cost.den h m a f) (back : Backed h m)
    (result : YutaUsage.Fits out d) :
    ∃ arg code u v, q.output.code live = .call (.fn code) arg ∧
      ∃ x, Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧ ∃ n, ∀ l ≥ n, ∃ p s m' total owned rest frame,
        execute (P.consume t) arg (plan S.names.length u) ps l h = .ok (p,s) ∧
        Transition h m a s m' total ∧ Research.Ownership.Join owned rest total ∧
        Research.Ownership.Join rest f frame ∧
        Evaluation D (S.put mode (S.at_ t)) (receive P (P.consume t) arg (Root.of t) ⟨mode,S.at_ A⟩)
          body q.ty code (mode.live::live) (x::g) ρ v zero (p::ps) s m' owned frame out d := by
  obtain ⟨u,v,part,ty,arg,bodyAd,head⟩ : ∃ u v,
      q.cost.den = plus (times mode.weight u) (tail v) ∧
      Yuta.Typing.Types D.sig S.ctx (S.at_ t) (S.at_ A) ∧ Admit D S true t u ∧
      Admit D (S.put mode (S.at_ t)) true body v ∧ YutaUsage.Fits mode (v 0) := by
    have ad := q.admit
    generalize q.cost.den = w at ad ⊢
    cases ad with
    | useApp no => cases no
    | useRedex _ _ ty _ _ x e head =>
      rw [Demand.input,live_consumes on] at x
      exact ⟨_,_,rfl,ty,x,e,head rfl⟩
  obtain ⟨y,z,issued,ey,ez⟩ : ∃ y z, q.output.code live = .call (.fn z) y ∧
      Emits D.sig S live t y ∧
      Emits D.sig (S.put mode (S.at_ t)) (mode.live::live) body z := by
    have e := q.output.emits live
    generalize q.output.code live = ins at e ⊢
    cases e with
    | app no => cases no
    | redex be ae =>
      unfold Surface.Machine.Reads at read
      have use : betaDemand mode body = true := by rw [betaDemand,on,Bool.true_and,headAt]; exact read
      rw [ite_eq_left use]
      exact ⟨_,_,rfl,ae,be⟩
  have one : YutaUsage.Fits mode 1 := by
    cases mode with
    | pass b => cases b <;> first | decide | contradiction
    | _ => contradiction
  have le : Within (plus u (tail v)) q.cost.den := by
    rw [part]
    have bound := Usage.weight one u
    rw [show times 1 u = u from funext fun _ => YutaUsage.Rig.om _] at bound
    exact Usage.add bound (Usage.self _)
  have argFrame : Frame D true live g S ρ (fun i => Asked S t u i ∨ used (tail v) i) := by
    refine fr.use id ?_
    rw [part]
    rintro _ _ (ask|later)
    · exact (ask.1.scale on).left
    · exact later.right
  have first := issuedPart ready q ty arg ey le argFrame perm env fit back head
  have bodyTy : Yuta.Typing.Types D.sig S.ctx ((S.put mode (S.at_ t)).at_ body) q.ty := by
    simpa only [Scope.at_,place,Scope.put] using q.typed
  exact ⟨y,z,u,v,issued,first.follow ready bodyTy bodyAd ez
    (by rw [plusZero]; funext i; cases i <;> rfl) result⟩

/-- A grant survives destination selection. A recycled cell is
already backed by the grant for the selected operand. -/
theorem receiveOwned (grant : allows P src) :
    receive P (P.consume t) c src ⟨.pass .linear,A⟩ = P.bind ⟨.pass .linear,A⟩ := by
  have permitted : allows P (delivered (P.consume t) c src) := by
    unfold delivered
    cases hit : destination (P.consume t) c with
    | none => exact grant
    | some i =>
      have l := (Scope.consume_iff.mp (selected hit).1).2
      simp [Option.elim,allows,l]
  unfold receive
  rw [inherit_linear.mpr ⟨rfl,permitted⟩]

/-- Exact transfer to a live result. An old continuation slot cannot
hold the result's ticket instead, even if the new name is borrowed. -/
theorem Layout.resultTicket {r : Root} {z : Nat} {own frame : Rights}
    (fit : Layout (P.bind ⟨inheritMode P mode r,A⟩) (some z :: ps) (Yuta.Metatheory.push 1 v) s m own frame) :
    (∃ k, own z = some k) ↔ mode = .pass .linear ∧ allows P r := by
  have paid : used (Yuta.Metatheory.push 1 v) 0 := by change YutaUsage.Q.once ≠ 0; decide
  rw [fit.assigned,← inherit_linear]
  constructor
  · rintro ⟨i,q,l,d,e,hit⟩
    have zero := fit.privateRoot i q l d e 0 (ref z) paid rfl hit.symm
    subst i
    exact Option.some.inj l
  · intro lin
    exact ⟨0,ref z,congrArg some lin,paid,rfl,rfl⟩

/-- At a linear return the caller obtains the only ticket. A retained
region and an external frame both lack it. The assertion is conditional
on a real pointer because erased values have no cell to hand over. -/
theorem Returned.ticket {answer : E (Ptr × Store)}
    (done : Returned (P.bind ⟨.pass .linear,A⟩) ps g v h m a f 1 x answer) :
    ∃ p s m' total owned rest frame, answer = .ok (p,s) ∧ Rep s x p ∧
      Transition h m a s m' total ∧ Layout (P.bind ⟨.pass .linear,A⟩)
        (p::ps) (Yuta.Metatheory.push 1 v) s m' owned frame ∧
      Research.Ownership.Join owned rest total ∧ Research.Ownership.Join rest f frame ∧
      Private s owned p ∧ ∀ z, p = some z → ∃ k, owned z = some k ∧ total z = some k ∧
        rest z = none ∧ frame z = none ∧ f z = none := by
  obtain ⟨p,s,m',all,own,keep,fr,step,rep,_,tr,j,r,fit⟩ := done
  refine ⟨p,s,m',all,own,keep,fr,step,rep,tr,fit,j,r,?_⟩
  cases p with
  | none => simp [Private]
  | some z =>
    obtain ⟨k,tk⟩ := (fit.assigned z).mpr
      ⟨0,ref z,rfl,by change YutaUsage.Q.once ≠ 0; decide,rfl,rfl⟩
    have one := j.exclusive tk
    have empty := (fit.valid.exclusive tk).1
    have ext : f z = none := by
      rcases r z with ⟨_,e⟩|⟨e,_⟩
      · exact e.trans empty
      · exact e
    refine ⟨privateOf fit ⟨k,tk⟩,?_⟩
    intro i eq; cases eq
    exact ⟨k,tk,one.2,one.1,empty,ext⟩

/-- The executable root field comes from the checker's existing output.
This applies to a whole, unsplit call and does not evaluate its argument
or its body separately. -/
theorem issuedTransfer (ready : Yuta.Typing.Ready D.sig) (q : Issued D S t)
    (fr : Frame D true live g S ρ (Asked S t q.cost.den))
    (perm : Permits P S) (env : RepOn h g ps q.cost.den)
    (fit : Layout P ps q.cost.den h m a f) (back : Backed h m)
    (grant : allows P q.output.root) :
    ∃ x, Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧ ∃ n, ∀ k ≥ n,
      Returned (P.bind ⟨.pass .linear,q.ty⟩) ps g zero h m a f 1 x (runIssued P q live ps k h) := by
  obtain ⟨_,x,_,_,_,hv,_,_,_,_,_,n,ev⟩ :=
    issuedLayout (mode := .pass .linear) (d := 1) ready q fr perm env fit back (by decide)
  rw [q.output.root_eq] at grant
  refine ⟨x,hv,n,?_⟩
  intro k ge
  have done := (ev k ge).2.2.2
  rw [receiveOwned grant] at done
  exact done

#print axioms Layout.resultTicket
#print axioms Returned.ticket
#print axioms issuedTransfer
#print axioms issuedPart
#print axioms issuedRedex
#print axioms Evaluation.follow
#print axioms callLayout
#print axioms layoutStep
#print axioms preserveLayout
#print axioms issuedLayout
end AutoRegion.Joint

namespace AutoRegion.Joint
open Research.Ownership

private theorem joinAssoc {a b c ab bc total : Rights}
    (x : Join a b ab) (y : Join b c bc) (z : Join ab c total) : Join a bc total := by
  intro i
  rcases x i with ⟨_,_⟩|⟨_,_⟩ <;> rcases y i with ⟨_,_⟩|⟨_,_⟩ <;> rcases z i with ⟨_,_⟩|⟨_,_⟩ <;> grind

/-- The callee may keep a region of its own. The caller's frame remains
untouched, and the retained regions are combined without losing a ticket. -/
theorem Transition.composeReturn {h s out : Store} {m m' m'' : Heap}
    {a f total owned rest frame total₂ owned₂ rest₂ frame₂ : Rights}
    (first : Transition h m a s m' total) (ok : Valid m a f)
    (j : Join owned rest total) (r : Join rest f frame)
    (second : Transition s m' owned out m'' total₂)
    (j₂ : Join owned₂ rest₂ total₂) (r₂ : Join rest₂ frame frame₂) :
    ∃ final keep, Transition h m a out m'' final ∧
      Join owned₂ keep final ∧ Join keep f frame₂ := by
  have valid : Valid m' owned frame := joinAssoc j r (traceValid first.trace ok).1
  obtain ⟨final,tr,z⟩ := liftTrace second.trace valid r j
  obtain ⟨keep,k,back⟩ := regroup r₂ r.comm
  exact ⟨final,keep,first.trans ⟨tr,second.backed,second.closed,second.keep⟩ ok,
    joinAssoc j₂ k z,back.comm⟩

open Yuta.Term (Binder Uses)
open Yuta.Admission (Scope)

-- A visible application introduces one private slot. Once the body
-- has returned, projecting that unused slot out preserves the layout.
private def skipArg : Nat → Nat
  | 0 => 0
  | i+1 => i+2

theorem Layout.dropArg {P : Scope} {arg result : Binder} {d : YutaUsage.D} {v : Uses}
    {p q : Ptr} {ps : List Ptr} {s : Store} {m : Heap} {a f : Rights}
    (fit : Layout ((P.bind arg).bind result) (p::q::ps)
      (Yuta.Metatheory.push d (Yuta.Metatheory.push 0 v)) s m a f) :
    Layout (P.bind result) (p::ps) (Yuta.Metatheory.push d v) s m a f := by
  have eq : slots (p::ps) = slots (p::q::ps) ∘ skipArg := by
    funext j; cases j <;> rfl
  unfold Layout Cells.Layout
  rw [eq]
  apply fit.pull skipArg
  · rintro (_|j) read <;> exact read
  · rintro (_|j) _ <;> exact Iff.rfl
  · rintro (_|j) _ _ (_|k) _ e <;> cases e <;> rfl
  · rintro (_|_|j) read _
    · exact ⟨0,read,rfl⟩
    · exact (read rfl).elim
    · exact ⟨j+1,read,rfl⟩

/-- Return to the parent scope. Both segments keep the same external
frame, with the retained regions collected by composeReturn. -/
theorem Transition.closeReturn {h s : Store} {m m' : Heap}
    {a f total owned rest frame : Rights} {P : Scope} {arg result : Binder}
    {d : YutaUsage.D} {x y : Surface.Machine.Value} {g : List Surface.Machine.Value}
    {q : Ptr} {ps : List Ptr} {answer : Yuta.Term.E (Ptr × Store)}
    (first : Transition h m a s m' total) (ok : Valid m a f)
    (j : Join owned rest total) (r : Join rest f frame)
    (body : Returned ((P.bind arg).bind result) (q::ps) (x::g) Yuta.Metatheory.zero
      s m' owned frame d y answer) :
    Returned (P.bind result) ps g Yuta.Metatheory.zero h m a f d y answer := by
  obtain ⟨p,out,m'',_,a₂,_,f₂,step,rep,_,second,j₂,r₂,fit⟩ := body
  obtain ⟨final,keep,tr,j',r'⟩ := first.composeReturn ok j r second j₂ r₂
  have zz : Yuta.Metatheory.push d Yuta.Metatheory.zero = Yuta.Metatheory.push d (Yuta.Metatheory.push 0 Yuta.Metatheory.zero) := by
    funext i; rcases i with _|_|i <;> rfl
  rw [zz] at fit
  have roots : RepOn out g ps Yuta.Metatheory.zero := fun _ paid => (paid rfl).elim
  exact ⟨p,out,m'',final,a₂,keep,f₂,step,rep,roots.cons rep,tr,j',r',Layout.dropArg fit⟩

#print axioms Transition.closeReturn
end AutoRegion.Joint
