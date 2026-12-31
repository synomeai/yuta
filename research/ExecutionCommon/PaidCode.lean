import PortCut
import KernelAlgebra
import FusedConserve

/-! Compile release decisions with Fused. No history, flags on heap rows,
or dynamic use-counting. A free consumes the saved operand after opening. -/
namespace PaidCode
open UK2 UK3 Yuta.Memory Arena Arena.Pop
open YutaUsage (Grant)

inductive After where
  | keep
  | freeTop
  deriving DecidableEq, Repr

structure Instr where
  op : Op
  after : After

abbrev Code := List Instr
structure Image where
  entry : Code
  blocks : List Code

def lower (choose : Op → Bool) (op : Op) : Instr :=
  ⟨op,if choose op then .freeTop else .keep⟩

def encode (choose : Op → Bool) (p : Program) : Image :=
  ⟨p.entry.map (lower choose),p.blocks.map (List.map (lower choose))⟩

-- The five summary bits are computed by the same algebra as the code.
-- They do not survive finish. No scan for reuse over generated blocks.
open Arena.PortCut (join empty atWidth)
def effects (sig : Param.Sig) : Fused.Algebra where
  Term := PortCut.Info
  Args := PortCut.Info
  Arms := PortCut.Mask
  Result := PortCut.Mask
  var _ := ⟨empty,true⟩
  imm := ⟨empty,true⟩
  fn k _ _ body := ⟨join ⟨k == .many,false,false,false⟩ body.toMask,k == .many⟩
  call f args := ⟨join f.toMask args.toMask,true⟩
  pair l r args := ⟨join (atWidth ([l,r].filter Grant.live).length args.result) args.toMask,args.result⟩
  node k _ _ args := ⟨args.toMask,!Flow.exclusive sig k && args.result⟩
  split _ _ x body := ⟨join x.toMask body.toMask,body.result⟩
  dispatch _ x arms := ⟨join x.toMask arms,true⟩
  nil := ⟨empty,true⟩
  cons t ts := ⟨join t.toMask ts.toMask,t.result && ts.result⟩
  empty := empty
  branch _ _ x xs := join x.toMask xs
  finish x := x.toMask

def decorate (sig : Param.Sig) (mask : PortCut.Mask) (p : Program) : Image :=
  encode (PortCut.direct sig mask) p

def backend (sig : Param.Sig) : Fused.Algebra :=
  { Fused.Algebra.machine.product (effects sig) with
    Result := Image
    finish := fun t => decorate sig t.2.toMask t.1.program }

def compile (k : Surface.Kernel) (x a : Expr) : Option Image :=
  Fused.compileRuntime (backend k.fams.sig) k x a

def erase (p : Image) : Program :=
  ⟨p.entry.map Instr.op,p.blocks.map (List.map Instr.op)⟩

theorem erase_encode (choose) (p : Program) : erase (encode choose p) = p := by
  simp [erase,encode,List.map_map,Function.comp_def,lower]

variable {sig : Param.Sig} {g : Ctx} {t : Expr} {tr : Tree} {u : Uses}

-- Only the backend equations are new. The kernel already proves all
-- usage cases, including skipped operands and the bill for recursive arms.
theorem fold (sig : Param.Sig) (z : Tree) :
    (backend sig).eval z = (z.lower,PortCut.infer sig z) := by
  induction z using Tree.rec
    (motive_2 := fun es => (backend sig).args es = (es.lower,PortCut.args sig es))
    (motive_3 := fun bs => (backend sig).arms bs = (bs.lower,PortCut.methods sig bs)) <;>
    intros <;> simp only [Fused.Algebra.eval,Fused.Algebra.args,Fused.Algebra.arms,
      Tree.lower,Trees.lower,Methods.lower,PortCut.infer,PortCut.args,PortCut.methods, *] <;> rfl

theorem foldPaid (paid : Paid (Param.flat sig) g t tr u) :
    (backend sig).eval tr = (tr.lower,PortCut.infer sig tr) ∧ Mask u tr.reads :=
  ⟨fold sig tr,paid.tracks⟩

theorem ownership {b : Book} {σ : UK3.Sub} {r : Rho} {f : Nat → List Nat}
    (paid : Paid (Param.flat sig) g t tr u) (stock : Stock sig b g σ r u tr.reads)
    (empty : ∀ i, shareAt sig b.ty i → f i = []) :
    (backend sig).finish ((backend sig).eval tr) = decorate sig (PortCut.infer sig tr).toMask tr.lower.program ∧
    Conserve.rights f (selectEnv tr.reads r) = Conserve.due f u r ∧
    (Conserve.due f u r ++ Conserve.rights f (burn tr.reads r)).Perm (Conserve.rights f r) := by
  obtain ⟨eq,mask⟩ := foldPaid paid
  rw [eq]
  exact ⟨rfl,Conserve.ofStock mask stock empty⟩

theorem compiled (k : Surface.Kernel) (x a : Expr) :
    compile k x a = (Generate.generate k x a).map (fun r => decorate k.fams.sig (PortCut.infer k.fams.sig r).toMask r.lower.program) := by
  rw [compile,Fused.runtime_eq]
  cases gen : Generate.generate k x a with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,_,paid⟩ := Generate.generates.mp gen
    exact congrArg some (congrArg (backend k.fams.sig).finish (foldPaid paid).1)

theorem same (k : Surface.Kernel) (x a : Expr) :
    (compile k x a).map erase = (Fused.compile k x a).map Fused.Output.program := by
  rw [compiled,Fused.compile_eq,Direct.compile_eq]
  simp [Option.map_map,Function.comp_def,decorate,erase_encode]

-- The arena dispatcher already handles every local instruction. Only
-- jumps need a continuation whose elements are decorated instructions.
structure State where
  mem : Store
  stack : Stack
  code : Code

def openBox (s : Store) (bs : List Code) (op : Op) (tail : Code)
    (rest : Stack) (row : Arena.Row) : Option State :=
  let h := CommonStep.Machine.view row.2 row.1
  let jump := fun (j : Nat) (xs : Stack) => do
    let body ← bs[j]?
    some (⟨s,xs,body ++ tail⟩ : State)
  match op with
  | .app => CommonStep.reduce (A := Nat × Nat) h (.app Grant.live (fun m =>
      match rest with
      | y::ys => some (⟨m,y.val⟩,ys)
      | [] => none) rest jump) (fun _ => none)
  | .split .. => CommonStep.reduce (A := Nat × Nat) h (.split rest (fun xs => some ⟨s,xs,tail⟩)) (fun _ => none)
  | .elim _ arms => CommonStep.reduce h (.elim arms rest fun _ _ arm xs => do
      let (j,_) ← arm
      jump j xs) (fun _ => none)
  | _ => none

def runOp (bs : List Code) (s : Store) (xs : Stack) (op : Op) (tail : Code) :
    Option State := do
  match op with
  | .app | .split .. | .elim .. =>
    let ⟨_,.ptr i⟩::rest := xs | none
    openBox s bs op tail rest (← Pop.get s.rows i)
  | _ =>
    let y ← Arena.dispatch sparse [] ⟨s,xs,[op]⟩
    return ⟨y.store,y.stack,tail⟩

def release : After → Stack → Store → Store
  | .freeTop,⟨_,.ptr i⟩::_,s => Live.release s i
  | _,_,s => s

def step (bs : List Code) (x : State) (inst : Instr) (tail : Code) : Option State := do
  let y ← runOp bs x.mem x.stack inst.op tail
  return {y with mem := reclaim (release inst.after x.stack y.mem) y.stack}

def run (bs : List Code) (x : State) : Nat → Option State
  | 0 => some x
  | n+1 => match x.code with
    | [] => some x
    | inst::tail => do run bs (← step bs x inst tail) n

def evaluate (p : Image) (fuel : Nat) : Option (Store × Value) := do
  let ⟨s,[x],[]⟩ ← run p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ fuel | none
  return (reclaim s [x],x.val)

def execute (k : Surface.Kernel) (x a : Expr) (fuel : Nat) :=
  (compile k x a).bind fun p => evaluate p fuel

variable (q : Op → Bool)
def liftFrame (x : Arena.Frame Store) : State := ⟨x.store,x.stack,x.code.map (lower q)⟩

open scoped CommonStep.Machine.Rules in
theorem open_eq (bs : Blocks) (s : Store) (op : Op) (ops : List Op) (xs : Stack) (row : Arena.Row) :
    openBox s (bs.map (List.map (lower q))) op (ops.map (lower q)) xs row =
      (CommonStep.Machine.openRow s bs op ops xs row).map (liftFrame q) := by
  rcases row with ⟨k,fs⟩
  cases op with
  | split => cases k <;> rfl
  | app =>
    cases k with
    | fn m j =>
      cases xs <;> cases h : m.live <;> cases b : bs[j]? <;>
        simp [openBox,h,b,liftFrame]
    | _ => rfl
  | elim name arms =>
    cases k with
    | node _ j =>
      cases h : arms[j]? with
      | none => simp [openBox,h]
      | some z => cases b : bs[z.1]? <;> simp [openBox,h,b,liftFrame]
    | _ => rfl
  | _ => rfl

theorem op_eq (bs : Blocks) (s : Store) (xs : Stack) (op : Op) (ops : List Op) :
    runOp (bs.map (List.map (lower q))) s xs op (ops.map (lower q)) =
    (Arena.dispatch sparse bs ⟨s,xs,op::ops⟩).map (liftFrame q) := by
  cases op with
  | app | split | elim =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      rcases x with ⟨m,v⟩
      cases v with
      | ptr i =>
        cases h : Pop.get s.rows i <;> simp [runOp,Arena.dispatch,sparse,h,open_eq]
      | _ => rfl
  | load i => cases h : xs[i]? <;> simp [runOp,Arena.dispatch,h,liftFrame]
  | swap => cases xs with
    | nil => rfl
    | cons _ ys => cases ys <;> rfl
  | bind => cases xs <;> rfl
  | _ => rfl

def policy := Live.headCut (fun _ => q)

theorem release_eq (xs : Stack) (s : Store) (op : Op) (ops : List Op) :
    release (lower q op).after xs s = policy q (op::ops) xs s := by
  cases xs with
  | nil => cases h : q op <;> simp [release,lower,h,policy,Live.headCut]
  | cons x tail =>
    rcases x with ⟨m,v⟩
    cases v <;> cases h : q op <;> simp [release,lower,h,policy,Live.headCut]

theorem step_eq (bs : Blocks) (s : Store) (xs : Stack) (op : Op) (ops : List Op) :
    step (bs.map (List.map (lower q))) (liftFrame q ⟨s,xs,op::ops⟩)
      (lower q op) (ops.map (lower q)) =
    (Pop.advanceWith (policy q) bs ⟨s,xs,op::ops⟩).map (liftFrame q) := by
  unfold step Pop.advanceWith
  simp only [liftFrame,lower]
  rw [op_eq]
  cases h : Arena.dispatch sparse bs ⟨s,xs,op::ops⟩ with
  | none => rfl
  | some y =>
    have e := release_eq q xs y.store op ops
    simp only [lower] at e
    simp [liftFrame,e]

theorem loop_eq (bs : Blocks) (n : Nat) (x : Arena.Frame Store) :
    run (bs.map (List.map (lower q))) (liftFrame q x) n =
    (loopWith (policy q) bs x n).map (liftFrame q) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨s,xs,_|⟨op,ops⟩⟩
    · rfl
    rw [run,loopWith]
    change (step _ (liftFrame q ⟨s,xs,op::ops⟩) (lower q op) (ops.map (lower q))).bind
      (fun y => run _ y n) = _
    rw [step_eq]
    cases h : Pop.advanceWith (policy q) bs ⟨s,xs,op::ops⟩ with
    | none => rfl
    | some y => exact ih y

theorem eval_eq (p : Program) (n : Nat) :
    evaluate (encode q p) n = evaluateWith (policy q) p n := by
  unfold evaluate evaluateWith
  have eq := loop_eq q p.blocks n ⟨⟨0,[]⟩,[],p.entry⟩
  unfold encode
  simp only [liftFrame] at eq
  rw [eq]
  cases loopWith (policy q) p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ n with
  | none => rfl
  | some y =>
    rcases y with ⟨s,_|⟨a,_|⟨b,xs⟩⟩,ops⟩ <;> cases ops <;> rfl

theorem agreement (k : Surface.Kernel) (x a : Expr) (n : Nat) :
    execute k x a n = PortCut.execute k x a n 0 := by
  unfold execute PortCut.execute Live.runUsing
  rw [compiled,Residual.noChange]
  cases Generate.generate k x a with
  | none => rfl
  | some r => exact eval_eq _ _ _

theorem success {k x a n s v} (hit : execute k x a n = some (s,v)) :
    OwnedStore s ∧ ∃ img w nf, compile k x a = some img ∧
      Live.ResultOf k.fams.sig (erase img) s v w ∧
      Star (Generate.Entry k x) w ∧ Star w nf ∧
      (∃ m, ∀ j ≥ m, UK2.computeAt j (Generate.Entry k x) = .ok nf) := by
  rw [agreement] at hit
  obtain ⟨own,r,w,nf,gen,res,red,last,done⟩ := PortCut.success hit
  rw [Residual.noChange] at gen
  refine ⟨own,decorate k.fams.sig (PortCut.infer k.fams.sig r).toMask r.lower.program,w,nf,by rw [compiled,gen]; rfl,?_,red,last,done⟩
  simpa [decorate,erase_encode] using res

theorem total (k : Surface.Kernel) (x a : Expr) :
    (∃ s v n, ∀ m ≥ n, execute k x a m = some (s,v)) ↔
      OneContext.Whole k.module.items ∧ k.accepts x a = true := by
  simp only [agreement]
  exact PortCut.terminates k x a 0

-- The concrete output, usage split and substituted environment are
-- projections of the same derivation, without a generated execution trace.
theorem generated {k : Surface.Kernel} {x a img} (hit : compile k x a = some img) :
    ∃ r u, Param.Spends (Param.flat k.fams.sig) [] (Generate.Entry k x) u ∧
      Paid (Param.flat k.fams.sig) [] (Generate.Entry k x) r u ∧
      (backend k.fams.sig).finish ((backend k.fams.sig).eval r) = img ∧
      erase img = r.lower.program := by
  rw [compiled] at hit
  obtain ⟨r,gen,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,_,u,sp,paid⟩ := Generate.generates.mp gen
  exact ⟨r,u,sp,paid,by rw [(foldPaid paid).1]; rfl,erase_encode _ _⟩

open Yuta.Memory.Model in
theorem debit {w terms ty v a p c d op ops m i tail f}
    (paid : Paid (Param.flat sig) [] t tr u)
    (typed : TypedWorld sig w terms ty)
    (ev : Eval (shareAt sig ty) [] [] tr w [] v)
    (rec : Records (shareAt sig ty) p w a)
    (rule : Rule p.blocks c d) (pre : d.history <+: a) (code : c.code = op::ops)
    (stack : c.stack = ⟨m,.ptr i⟩::tail)
    (free : (lower (PortCut.direct sig ((backend sig).eval tr).2.toMask) op).after = .freeTop) :
    ¬shareAt sig ty i ∧ i ∈ Flow.spend (shareAt sig ty) f c := by
  rw [(foldPaid paid).1] at free
  have yes : PortCut.direct sig (PortCut.infer sig tr).toMask op = true := by
    simpa [lower] using free
  have covered := (PortCut.cover typed ev).1
  exact ⟨PortCut.priv typed rec covered rule pre code stack yes,
    PortCut.spent typed rec covered rule pre code stack yes⟩

-- Local safety uses the typed substitution and the current ownership
-- balance. This lemma does not require a complete execution witness.
open Yuta.Memory.Model in
theorem freeSafe {w terms ty v a p c d op ops m i tail f s past}
    (paid : Paid (Param.flat sig) [] t tr u)
    (typed : TypedWorld sig w terms ty)
    (ev : Eval (shareAt sig ty) [] [] tr w [] v)
    (rec : Records (shareAt sig ty) p w a)
    (rule : Rule p.blocks c d) (pre : d.history <+: a) (code : c.code = op::ops)
    (stack : c.stack = ⟨m,.ptr i⟩::tail)
    (free : (lower (PortCut.direct sig ((backend sig).eval tr).2.toMask) op).after = .freeTop)
    (law : Flow.Law (shareAt sig ty) a f) (valid : Arena.Valid c)
    (slots : SlotsOK (shareAt sig ty) c.stack)
    (balance : Flow.Balance (shareAt sig ty) f c past) (sound : Live.Sound d s) :
    Live.Sound d (Live.release s i) ∧ ¬Has (Live.release s i) i := by
  have used := (debit (f := f) paid typed ev rec rule pre code stack free).2
  have post := Flow.balanceStep law rule slots pre balance
  have gone := Flow.dead post law (Arena.preserve rule valid) pre
    (List.mem_append.mpr (.inr used))
  exact ⟨(Live.releaseIff sound).mpr gone,fun h =>
    ((Live.hasAfter (Live.exactGuard sound).sorted).mp h).1 rfl⟩

-- A slot drop cannot release a borrowed object. Its linear predecessor
-- may have been moved, in which case only a tombstone remains.
open Yuta.Memory.Model in
theorem dropEmpty {share a f} (law : Flow.Law share a f) (xs : Stack)
    (slots : SlotsOK share xs) (clean : ∀ j, Slot.mk .index (.ptr j) ∉ xs)
    {m v} (mem : Slot.mk m v ∈ xs) (ok : m = reuse ∨ m = .index) :
    Flow.part f v = [] := by
  rcases ok with rfl | rfl
  · exact Flow.noCopy law (slots _ mem)
  · cases v with
    | ptr i => exact (clean i mem).elim
    | _ => rfl

-- Even an arbitrarily shared loan writes no flag to the heap.
theorem borrow (bs : List Code) (s : Store) (xs : Stack) (ops : Code) (i : Nat) (v : Value)
    (get : xs[i]? = some ⟨reuse,v⟩) :
    step bs ⟨s,xs,⟨.load i,.keep⟩::ops⟩ ⟨.load i,.keep⟩ ops =
      some ⟨s,⟨linear,v⟩::xs,ops⟩ := by
  cases xs with
  | nil => simp at get
  | cons x xs => simp [step,runOp,Arena.dispatch,get,release,reclaim]

theorem move (bs : List Code) (s : Store) (xs : Stack) (ops : Code) (i : Nat) (v : Value)
    (get : xs[i]? = some ⟨linear,v⟩) :
    step bs ⟨s,xs,⟨.load i,.keep⟩::ops⟩ ⟨.load i,.keep⟩ ops =
      some ⟨s,⟨linear,v⟩::xs.set i ⟨.index,tomb v⟩,ops⟩ := by
  cases xs with
  | nil => simp at get
  | cons x xs => simp [step,runOp,Arena.dispatch,get,release,reclaim,linear,reuse]

#print axioms foldPaid
#print axioms ownership
#print axioms generated
#print axioms same
#print axioms debit
#print axioms freeSafe
#print axioms dropEmpty
#print axioms move
#print axioms borrow
#print axioms step_eq
#print axioms agreement
#print axioms success
#print axioms total
end PaidCode
