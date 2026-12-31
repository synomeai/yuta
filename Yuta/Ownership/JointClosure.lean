import Yuta.Ownership.JointDepth
import Yuta.Ownership.DirectWork
import Yuta.Ownership.CheckedEmission

/-! A closure produces one layer for the shared worker. The bounded
evaluation and its request tree only specify the worker in proofs. -/
namespace AutoRegion.Joint.Closure
open Yuta.Term Surface.Machine Yuta.Admission
open Yuta.Decision.Direct (Answer)

open Emission.Closure (Fn Layer)

def ops : Emission.Ops Fn where
  empty := .mk fun _ => .ret none
  var i := .mk fun g => .ret (g[i]?.getD none)
  fn b := .mk fun g => .close g b
  node k i fs := .mk fun _ => .node k i fs
  pair l r a b := .mk fun _ => .pair l r a b
  call f x := .mk fun _ => .call f x
  beta b x := .mk fun _ => .call (.mk fun g => .close g b) x
  split a b := .mk fun _ => .split a b
  elim rs fs a := .mk fun _ => .elim rs fs a

/- Observe the very same function with slots as abstract addresses.
Only the environment lookup knows the slot numbering. -/
namespace Logical

abbrev V := WithBody Fn

def slots (g : List V) := (List.range g.length).map some

def lookup (g : List V) : Option Nat → V
  | none => .absent
  | some i => g[i]?.getD .absent

theorem lookup_slot (g : List V) (i : Nat) :
    lookup g ((slots g)[i]?.getD none) = g[i]?.getD .absent := by
  by_cases h : i < g.length
  · simp [slots,h,lookup]
  · have e : (List.range g.length)[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)
    simp [slots,e,List.getElem?_eq_none (Nat.le_of_not_lt h),lookup]

mutual
noncomputable def eval : Nat → List V → Fn → E V
  | 0,_,_ => throw tooDeep
  | n+1,g,f =>
    match f.apply (slots g) with
    | .ret p => pure (lookup g p)
    | .close _ b => pure (.fn g b)
    | .node k i xs => do return .node k i (← xs.mapM (eval n g))
    | .pair l r x y => Eval.binary (eval n g) (fun a b => pure (.pair l r a b)) x y
    | .call x y => Eval.binary (eval n g) (Surface.Machine.enter (eval n)) x y
    | .split x b => Eval.split (eval n) g x b fun v next => match v with
      | .pair _ _ a b => next a b
      | _ => pure .absent
    | .elim p bs x => eval n g x >>= branch n g p bs

noncomputable def branch : Nat → List V → Yuta.Metatheory.Routes → List Fn → V → E V
  | 0,_,_,_,_ => throw tooDeep
  | n+1,g,p,bs,.node _ j xs =>
    Eval.select p bs j (fun _ => pure .absent) fun bits arm =>
      Eval.applyArm (eval n g) (Val.strictFields (Surface.Machine.enter (eval n)) (branch n g p bs)) arm xs bits
  | _+1,_,_,_,_ => pure .absent
end

noncomputable abbrev semantics : Execution Fn where
  ops := ops
  eval := eval
  branch := branch
  empty := by intros; rw [eval]; rfl
  slot := by intros; rw [eval]; exact congrArg Except.ok (lookup_slot _ _)
  close := by intros; rw [eval]; rfl
  beta := by intros; rfl
  call := by intros; rw [eval]; rfl
  pair := by intros; rw [eval]; rfl
  split := by
    intros; simp only [eval,ops,Fn.apply]
    apply congrArg; funext v k; cases v <;> rfl
  node := by intros; rw [eval]; rfl
  elim := by intros; rw [eval]; rfl
  skip := by intros; simp only [branch]; rfl
  select := by intros; rw [branch]

end Logical

-- Canonical representation used by the proof, never the executable emitter.
noncomputable abbrev compile := Emission.model ops

private theorem compile_call (x y : Code) :
    compile (.call x y) = ops.call (compile x) (compile y) := by
  cases x <;> simp only [compile,Emission.model] <;> rfl

abbrev Cell := BoxOf Fn
@[match_pattern] abbrev Cell.node := @BoxOf.node Fn
@[match_pattern] abbrev Cell.pair := @BoxOf.pair Fn
@[match_pattern] abbrev Cell.fn := @BoxOf.fn Fn
abbrev Heap := Array Cell
noncomputable def pack : Box → Cell
  | .fn g b => .fn g (compile b)
  | .node k j xs => .node k j xs
  | .pair l r a b => .pair l r a b

abbrev Result := Driver.Result Fn
variable {α β : Type}

open Driver (term arm saveCell readCell Act seq ret ev ar args call)

/-- The index of each worker determines its plan. Quantifying over the
recursive evaluator lets us define the plan before tying the knot. -/
noncomputable def rule (g : List Ptr) (l : Layer Fn) :
    Σ a : Driver.Action Fn Ptr, ∀ {o : Driver.EvalAt Fn}, [Driver.AtZero o] → Act o a :=
  match l with
  | .ret p => ⟨_, fun {_} [_] => ret p⟩
  | .close env b => ⟨_, fun {_} [_] => Driver.save (.fn env b)⟩
  | .node k i xs => ⟨_, fun {_} [_] => seq (args g xs []) fun vs => Driver.save (.node k i vs)⟩
  | .pair l r x y => ⟨_, fun {_} [_] =>
      seq (ev g x) fun a => seq (ev g y) fun b => Driver.save (.pair l r a b)⟩
  | .call x y => ⟨_, fun {_} [_] =>
      seq (ev g x) fun a => seq (ev g y) fun b => call a b⟩
  | .elim rs bs x => ⟨_, fun {_} [_] => seq (ev g x) (ar g rs bs)⟩
  | .split x b => ⟨_, fun {_} [_] => seq (ev g x) fun p =>
      seq (k := fun
        | some (.pair _ _ u v) => term (v::u::g) b
        | _ => pure none) (Driver.read p) (by
        rintro (_|(_|_|_)) <;> first | exact ret _ | exact ev _ _)⟩

noncomputable def layer (g : List Ptr) (f : Fn) := (rule g (f.apply g)).1

variable (n : Nat)

namespace Worker
open Emission.Closure
private abbrev spec : Driver.EvalAt Fn := Erased.mk (Driver.bounded layer)
local instance : Driver.AtZero spec := ⟨by
  unfold spec
  rw [Erased.out_mk]
  rintro q ⟨_,hit⟩
  contradiction⟩

-- Unifying with the constructor by rfl extracts w at elaboration time.
-- Projecting .2 at runtime would allocate a closure for each layer.
@[inline] private def project {g l} {a : Driver.Action Fn Ptr}
    (w : ∀ {o : Driver.EvalAt Fn}, [Driver.AtZero o] → Act o a)
    (h : rule g l = ⟨a,@w⟩) : Act spec (rule g l).1 := by
  rw [h]
  exact w

@[inline] private def step (g : List Ptr) (l : Layer Fn) : Act spec (rule g l).1 := by
  cases l <;> exact project _ rfl

theorem step_eq (g : List Ptr) (l : Layer Fn) :
    step g l = (rule g l).2 (o := spec) := by
  cases l <;> rfl

def stepTerm (g : List Ptr) (f : Fn) : Act spec (layer g f) :=
  step g (f.apply g)

def direct (g f h) (ok : Driver.Ready (Driver.bounded layer) (.term g f h)) :
    Answer (Driver.bounded layer) (.term g f h) := by
  have eq : spec.out = Driver.bounded layer := Erased.out_mk _
  rw [← eq] at ok ⊢
  exact Driver.direct (layer := .mk layer) (o := spec) (by rw [Erased.out_mk]; exact stepTerm)
    (by rw [eq,Erased.out_mk]; exact fun _ _ _ i => rfl)
    (by rw [eq]; exact fun _ _ _ _ _ i => rfl) g f h ok

#print axioms direct
end Worker

/-- The capture frame and heap can come from any earlier execution.
Keep the entire incoming prefix, even when the returned pointer is older. -/
@[inline] def executeIn (g : List Ptr) (f : Fn) (s : Heap)
    (ready : Driver.Ready (Driver.bounded layer) (.term g f s)) : Result :=
  let v := (Worker.direct g f s ready).val
  (v.1,v.2.shrink (max s.size (limit v.1)))

noncomputable def liftResult {α : Type} (x : α × Store) := (x.1,x.2.map pack)
def Sim (i : Nat) (a : Driver.Action Fn α) (r : Run α) :=
  ∀ h, Driver.foldPlan (Driver.bounded layer i) (a (h.map pack)) = (r h).map liftResult

variable {n}
theorem Sim.pure (x : α) : Sim n (pure x) (pure x) := fun _ => rfl

theorem Sim.bind {x : Driver.Action Fn α} {y : Run α} {f : α → Driver.Action Fn β} {g : α → Run β}
    (h : Sim n x y) (k : ∀ a, Sim n (f a) (g a)) : Sim n (x >>= f) (y >>= g) := by
  intro s
  change Driver.foldPlan (Driver.bounded layer n) (x _ >>= fun z => f z.1 z.2) =
    (y s >>= fun z => g z.1 z.2).map liftResult
  rw [Driver.foldBind,h s]
  cases y s with
  | error => rfl
  | ok z => exact k z.1 z.2

theorem stored (b : Box) : Sim n (saveCell (pack b)) (save b) := by
  intro h
  change Except.ok (some (h.map pack).size,(h.map pack).push (pack b)) =
    (Except.ok (some h.size,h.push b) : E _).map liftResult
  simp [Except.map,liftResult]

theorem read {x : Option Cell → Driver.Action Fn Ptr} {y : Option Box → Run Ptr} (p : Ptr)
    (k : ∀ b, Sim n (x (b.map pack)) (y b)) :
    Sim n (readCell p >>= x) (load p >>= y) := by
  intro h
  cases p with
  | none => exact k none h
  | some i =>
    change Driver.foldPlan (Driver.bounded layer n) (readCell _ _ >>= fun z => x z.1 z.2) =
      (load (some i) h >>= fun z => y z.1 z.2).map liftResult
    simp only [Driver.readCell,load,Array.getElem?_map]
    cases h[i]? with
    | none => rfl
    | some b => exact k (some b) h

def Terms (i : Nat) := ∀ g c, Sim i (term g (compile c)) (eval i g c)
def Arms (i : Nat) := ∀ g rs bs p, Sim i (arm g rs (bs.map compile) p) (dispatch i g rs bs p)

theorem enter_ok (ev : Terms n) (p x : Ptr) : Sim n (Driver.enter p x) (applyFn (eval n) p x) := by
  unfold Driver.enter applyFn
  refine read p ?_
  rintro (_|(_|_|⟨g,b⟩)) <;> first | exact .pure none | exact ev (x::g) b

theorem args_ok (ev : Terms n) (g : List Ptr) (xs : List Code) :
    Sim n ((xs.map compile).mapM (term g)) (xs.mapM (eval n g)) := by
  unfold List.mapM
  generalize ([] : List Ptr) = ys
  induction xs generalizing ys with
  | nil => exact .pure _
  | cons x xs ih =>
    simp only [List.map_cons,List.mapM.loop]
    exact (ev g x).bind fun _ => ih _

theorem fields_ok (ev : Terms n) (ar : Arms n) (g rs bs f xs) :
    Sim n (feed Driver.enter (arm g rs (bs.map compile)) f xs)
      (feed (applyFn (eval n)) (dispatch n g rs bs) f xs) := by
  induction xs generalizing f with
  | nil => exact .pure _
  | cons a xs ih =>
    obtain ⟨x,b⟩ := a
    rw [feed,feed]
    refine (enter_ok ev f x).bind fun u => ?_
    cases b
    · exact ih _
    · exact (ar g rs bs x).bind fun r => (enter_ok ev u r).bind ih

theorem simulation (i : Nat) : Terms i ∧ Arms i := by
  induction i with
  | zero => exact ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ev,ar⟩ := ih
    constructor
    · intro g c h
      rw [Driver.term,Driver.foldAsk]
      suffices a : Sim n (layer g (compile c)) (eval (n+1) g c) from a h
      rw [eval,layer]
      cases c <;> try rw [compile_call]
      all_goals simp only [compile,Emission.model,ops,Fn.apply,Code.layer,Eval.binary,Eval.split,rule]
      case call f x => exact (ev g f).bind fun p => (ev g x).bind fun q => enter_ok ev p q
      case pair l r x y => exact (ev g x).bind fun a => (ev g y).bind fun b => stored (.pair l r a b)
      case node k j xs => exact (args_ok ev g xs).bind fun a => stored (.node k j a)
      case elim rs bs x => exact (ev g x).bind (ar g rs bs)
      case fn b => exact stored (.fn g b)
      case split x b =>
        refine (ev g x).bind fun p => read p ?_
        rintro (_|(_|⟨_,_,a,b'⟩|_)) <;> first | exact .pure _ | exact ev (b'::a::g) b
      all_goals exact .pure _
    · intro g rs bs p h
      rw [Driver.arm,Driver.foldAsk]
      suffices a : Sim n (Driver.selectArm g rs (bs.map compile) p) (dispatch (n+1) g rs bs p) from a h
      rw [Driver.selectArm,dispatch]
      refine read p ?_
      rintro (_|(⟨_,j,xs⟩|_|_)) <;> try exact .pure _
      simp only [withArm,Eval.select,Option.map_some,pack,List.getElem?_map]
      cases rs[j]? <;> cases bs[j]? <;> try exact .pure _
      exact (ev g _).bind fun f => fields_ok ev ar g rs bs f _

theorem term_eq (i : Nat) (g c h) :
    Driver.bounded layer i (.term g (compile c) (h.map pack)) = (eval i g c h).map liftResult := by
  have e := (simulation i).1 g c h
  rwa [Driver.term,Driver.foldAsk] at e

variable {D : Fams} {t : Expr}

def entry (f : Fn) := Driver.Query.term [] f #[]

private theorem entry_ok (q : Issued D {} t) {i r} (hit : Depth.reference q i = .ok r) :
    ∃ a, Driver.bounded layer i (entry (compile (q.output.code []))) = .ok a ∧ trimResult a = liftResult r := by
  rw [Depth.reference_eq] at hit
  have eq := term_eq i [] (q.output.code []) #[]
  rw [Array.map_empty] at eq
  cases e : eval i [] (q.output.code []) #[] with
  | error => rw [e] at hit; contradiction
  | ok a =>
    rw [e] at eq hit
    cases hit
    exact ⟨_,eq,trimResult_map pack a⟩

theorem terminates (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    Driver.Ready (Driver.bounded layer) (entry (compile (q.output.code []))) := by
  obtain ⟨i,_,_,hit,_⟩ := Depth.witness ok q
  obtain ⟨a,e,_⟩ := entry_ok q hit
  exact ⟨i,a,e⟩

def run (f : Fn) (live : Driver.Ready (Driver.bounded layer) (entry f)) :=
  trimResult (Worker.direct [] f #[] live).val

@[inline] def emit (q : Issued D {} t) : Fn := q.output.build [] .same (k := .closure) ops

theorem generated (q : Issued D {} t) :
    Generates ops D.sig ({} : Scope) [] t (emit q) :=
  q.output.generated [] (z := .closure) ops

theorem emit_eq (q : Issued D {} t) : emit q = compile (q.output.code []) := by
  unfold emit
  rw [q.output.correct [] .same (z := .closure) ops,Code.rename_same]

theorem live_emit (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    Driver.Ready (Driver.bounded layer) (entry (emit q)) := by
  rw [emit_eq]
  exact terminates ok q

def execute (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :=
  run (emit q) (live_emit ok q)

theorem run_eq {f g : Fn} (e : f = g) (a b) : run f a = run g b := by
  subst g; rfl

/-- Every successful reference bound fixes the entire closure heap. -/
theorem exact_heap (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) {i r}
    (hit : Depth.reference q i = .ok r) : execute ok q = liftResult r := by
  obtain ⟨a,e,h⟩ := entry_ok q hit
  unfold execute
  rw [run_eq (emit_eq q) _ (terminates ok q)]
  unfold run
  rw [(Worker.direct [] _ #[] (terminates ok q)).agrees i e]
  exact h

/-- Below the least successful depth the reference times out. From
that depth onwards every result agrees with the same unbounded run. -/
theorem cutoff (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    ∃ n > 0, ∀ i, (Depth.reference q i).map liftResult =
      if i < n then .error tooDeep else .ok (execute ok q) := by
  obtain ⟨n,pos,r,all⟩ := Depth.cutoff ok q
  have hit : Depth.reference q n = .ok r := by simpa using all n
  refine ⟨n,pos,fun i => ?_⟩
  rw [all,exact_heap ok q hit]
  split <;> rfl

#print axioms cutoff

abbrev ClosedHeap := @ClosedFor Fn

theorem edges (b : Box) : (pack b).children = b.children := by cases b <;> rfl

theorem closed {s : Store} (u : Closed s) : ClosedHeap (s.map pack) := by
  intro i c hit
  rw [Array.getElem?_map] at hit
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [edges,Array.size_map]
  exact u h

def Safe (q : Issued D {} t) (r : Result) : Prop :=
  ∃ s x, r.2 = s.map pack ∧ Holds D true x (({} : Scope).at_ t) ∧
    Depth.Safe q x (.ok (r.1,s))

theorem Safe.closed {q : Issued D {} t} {r : Result} (ok : Safe q r) : ClosedHeap r.2 := by
  obtain ⟨s,x,eq,_,safe⟩ := ok
  rw [eq]
  exact Closure.closed safe.memory.closed

/-- Packing changes the representation of cells, never their addresses. -/
theorem Safe.memory {q : Issued D {} t} {r : Result} (ok : Safe q r) :
    ∃ s x, r.2 = s.map pack ∧ Holds D true x (({} : Scope).at_ t) ∧
      Depth.Safe q x (.ok (r.1,s)) ∧ Depth.Memory s x r.1 ∧
      ∀ m, Backed s m → BackedSize r.2.size m := by
  obtain ⟨s,x,eq,h,safe⟩ := ok
  exact ⟨s,x,eq,h,safe,safe.memory,by rw [eq,Array.size_map]; exact fun _ b => b⟩

theorem preservation (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    Safe q (execute ok q) := by
  obtain ⟨i,p,s,hit,x,h,safe⟩ := Depth.witness ok q
  rw [exact_heap ok q hit]
  exact ⟨s,x,rfl,h,safe⟩

structure Program (D : Fams) (t : Expr) where
  entryFn : Fn
  live : Driver.Ready (Driver.bounded layer) (entry entryFn)
  safe : ∃ q : Issued D {} t, Safe q (run entryFn live)

def Program.execute (p : Program D t) := run p.entryFn p.live

@[inline] def build (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) : Program D t :=
  ⟨emit q,live_emit ok q,⟨q,preservation ok q⟩⟩

def check (d : Surface.Kernel) (t : Expr) : E (Program d.fams t) :=
  let ok := d.log.tabled.table.2.ready
  CheckedEmission.checkWith ok t (build ok)

theorem check_eq (d : Surface.Kernel) (t : Expr) :
    check d t = (Depth.check d t).map (build d.log.tabled.table.2.ready) :=
  CheckedEmission.checkWith_eq _ _ _

/-- Successful checking fixes the derivation, executable and ownership proof. -/
theorem success (d : Surface.Kernel) (p : Program d.fams t) :
    let ok := d.log.tabled.table.2.ready
    check d t = .ok p ↔ ∃ q : Issued d.fams {} t, Depth.check d t = .ok q ∧
      p = build ok q ∧ p.execute = execute ok q ∧ Safe q p.execute := by
  dsimp only
  rw [check_eq]
  constructor
  · intro hit
    cases eq : Depth.check d t with
    | error => rw [eq] at hit; contradiction
    | ok q =>
      rw [eq] at hit
      cases hit
      exact ⟨q,rfl,rfl,rfl,preservation d.log.tabled.table.2.ready q⟩
  · rintro ⟨q,eq,rfl,_⟩
    rw [eq]; rfl

def checkRun (d : Surface.Kernel) (t : Expr) : E Result := do
  return (← check d t).execute

theorem checkRun_ok (d : Surface.Kernel) (q : Issued d.fams {} t)
    (hit : Depth.check d t = .ok q) :
    checkRun d t = .ok (execute d.log.tabled.table.2.ready q) ∧
    Safe q (execute d.log.tabled.table.2.ready q) := by
  have ok := d.log.tabled.table.2.ready
  have safe := preservation ok q
  have eq := (success d (build ok q)).mpr ⟨q,hit,rfl,rfl,safe⟩
  exact ⟨by unfold checkRun; rw [eq]; rfl,safe⟩

/-- The live bill characterizes the exact result of physical execution. -/
theorem certifiedRun (d : Surface.Kernel) (w : Walk d.fams {} t) {u} :
    w.bill true = some u ↔ ∃ q : Issued d.fams {} t,
      Depth.check d t = .ok q ∧ q.cost.den = u ∧
      checkRun d t = .ok (execute d.log.tabled.table.2.ready q) ∧
      Safe q (execute d.log.tabled.table.2.ready q) := by
  constructor
  · intro bill
    have ok := d.log.tabled.table.2.ready
    obtain ⟨q,hit,cost⟩ := (CheckedEmission.issueBill ok w).mp bill
    exact ⟨q,hit,cost,checkRun_ok d q hit⟩
  · rintro ⟨q,_,rfl,_⟩
    exact w.bill_iff.mpr ⟨⟨_,q.typed⟩,q.admit⟩

#print axioms certifiedRun

/-- A single closed derivation, observed through the normalizer, the
slot machine and its physical realization. No equality of function values
or assumption about an input heap is needed. -/
theorem projections (d : Surface.Kernel) (q : Issued d.fams {} t)
    (hit : Depth.check d t = .ok q) :
    let tab := d.log.tabled.table.2
    let x := ({} : Scope).at_ t
    ∃ r, ∃ s : Store, ∃ y v w, checkRun d t = .ok r ∧ Safe q r ∧
      r.2 = s.map pack ∧ Rep s y r.1 ∧
      Yuta.Typing.Types d.fams.sig [] w q.ty ∧
      (∃ u, Yuta.Typing.Spends (Yuta.Typing.flat d.fams.sig) [] w u ∧
        Yuta.Typing.Budget (Yuta.Typing.frame d.fams.sig []) u) ∧
      (∀ l b, viewAt (families d.fams.sig) l y = .ok b ↔
        viewAt (families d.fams.sig) l v = .ok b) ∧
      (∀ l b, viewAt (families d.fams.sig) l v = .ok b ↔
        Yuta.Observation.payload (families d.fams.sig) l w = .ok b) ∧
      ∃ n, ∀ k ≥ n, Direct.run tab.ready .empty (by simp [Whole,Yuta.Admission.Module.empty]) k q = .ok v ∧
        computeAt k x = .ok w := by
  obtain ⟨runOk,safe⟩ := checkRun_ok d q hit
  obtain ⟨s,y,heap,holds,_,⟨rep,_⟩,_⟩ := safe.memory
  obtain ⟨v,w,_,p,settled,view,ty,_,budget,both⟩ :=
    Direct.projections d.log.tabled.table.2 .empty (by simp [Whole,Yuta.Admission.Module.empty]) q
  exact ⟨_,s,y,v,w,runOk,safe,heap,rep,ty,budget,
    fun l b => (shows l holds p settled).trans (view l b).symm,view,both⟩

#print axioms projections

-- A closed store alone does not imply termination.
private noncomputable def omega := Code.call (.slot 0) (.slot 0)
private noncomputable def store := (#[Box.fn [] omega] : Store)

private theorem selfClosed : Closed store := by
  intro i b hit
  cases i with
  | zero =>
    have e : some (Box.fn [] omega) = some b := hit
    cases e
    simp [BoxOf.children,Below]
  | succ i => simp [store] at hit

private theorem selfFails (i : Nat) : eval i [some 0] omega store = .error tooDeep := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ n =>
      change eval (n+2) [some 0] omega store = _
      unfold omega
      rw [eval]
      simp only [Code.layer,Eval.binary,eval.eq_2]
      exact ih

theorem notTotal : ¬ ∀ (g : List Ptr) (f : Fn) (h : Heap), ClosedHeap h → Below g h.size →
    Driver.Ready (Driver.bounded layer) (.term g f h) := by
  intro all
  obtain ⟨i,x,e⟩ := all [some 0] (compile omega) (store.map pack)
    (closed selfClosed) (by simp [Below,store,limit])
  rw [term_eq,selfFails] at e
  contradiction

-- A procedure which reads the outer binding distinguishes these frames.
-- This also rules out a representation retaining the procedure alone.
theorem capture_matters :
    ∃ f : Fn, f.apply [none,some 0] ≠ f.apply [none,some 1] := by
  exact ⟨ops.var 1,by simp [ops,Fn.apply]⟩

/-- A total heap observer cannot represent every total predicate on
its own heap by a cell. This does not rule out a typed, restricted family. -/
theorem missing_observer (observe : Fn → Heap → Bool) :
    ∃ p : Heap → Bool, ∀ f, observe f ≠ p := by
  let diagonal : Heap → Bool := fun (h : Heap) => match (h[0]? : Option Cell) with
    | some (.fn _ f) => !(observe f h)
    | _ => false
  refine ⟨diagonal, fun f e => ?_⟩
  let h : Heap := #[.fn [] f]
  have bad : observe f h = !(observe f h) := congrFun e h
  cases v : observe f h <;> rw [v] at bad <;> contradiction

/-- A once-only reduction to a pointer independent of the environment
would also erase captures. -/
theorem no_constant_result :
    ¬ ∀ f : Fn, ∃ x, ∀ g, f.apply g = x := by
  intro all
  obtain ⟨f,bad⟩ := Closure.capture_matters
  obtain ⟨x,e⟩ := all f
  exact bad ((e _).trans (e _).symm)

#print axioms missing_observer

-- The same open variable cannot be compiled to a fixed instruction
-- independently of whether its binder is live.
theorem no_uniform_slot (d : Yuta.Typing.Sig) (s : Scope) :
    ¬ ∃ c, ∀ l, (Direct.slot d s 0).code l = c := by
  rintro ⟨c,h⟩
  have bad := (h [true]).trans (h [false]).symm
  contradiction

#print axioms simulation
#print axioms exact_heap
#print axioms checkRun_ok
#print axioms notTotal
end AutoRegion.Joint.Closure
