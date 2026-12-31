import Boundary
import Returning
import CommonStep

/-! A persistent context. Each suffix knows its region boundary.
No heap or continuation traversal to decide what can be popped. -/
namespace Arena.ContextRun
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live Arena.Boundary

abbrev Spine := List (Slot × Nat)
def top : Spine → Nat
  | [] => 0
  | (_,n)::_ => n

def prepend (xs : Stack) (tail : Spine) : Spine :=
  xs.foldr (fun x rest => (x,max (limit x.val) (top rest))::rest) tail

noncomputable def encode (xs : Stack) := prepend xs []

@[simp] theorem encoded (x : Slot) (xs : Stack) :
    encode (x::xs) = (x,max (limit x.val) (top (encode xs)))::encode xs := rfl

@[simp] theorem boundary (xs : Stack) : top (encode xs) = endOf xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (max (limit x.val)) ih

@[simp] theorem attach (xs ys : Stack) :
    prepend xs (encode ys) = encode (xs ++ ys) := by simp [encode,prepend]

-- Only the ordinary operands are exposed to the common Machine. An
-- erased call can leave the second slot unused, including at stack bottom.
def width : List Op → Nat
  | .load i :: _ | .drop i :: _ => i+1
  | .swap :: _ | .app :: _ => 2
  | .bind _ :: _ | .split .. :: _ | .elim .. :: _ => 1
  | .closure _ _ ms :: _ | .intro _ _ ms :: _ => (ms.filter YutaUsage.Grant.live).length
  | .pack l r :: _ => ([l,r].filter YutaUsage.Grant.live).length
  | _ => 0

def expose : Nat → Spine → Stack × Spine
  | 0,st => ([],st)
  | _+1,[] => ([],[])
  | n+1,(x,_)::xs =>
    let (ys,tail) := expose n xs
    (x::ys,tail)

theorem expose_eq (n : Nat) (xs : Stack) :
    expose n (encode xs) = (xs.take n,encode (xs.drop n)) := by
  induction n generalizing xs with
  | zero => simp [expose]
  | succ n ih => cases xs <;> simp [expose,ih,show encode [] = [] from rfl]

variable {bs : Blocks} {c d e : Config} {s t : Store} {sig : Param.Sig}

-- The remainder of the context is an unchanged frame. No duplication
-- of the machine's computation rules in the evaluator.
open scoped CommonStep.Machine.Rules in
theorem localStep (r : Rule bs c d) (cov : Sound c s)
    (hit : dispatch sparse bs (Pop.frame s c) = some (Pop.frame t d)) :
    let n := width c.code
    ∃ ys, dispatch sparse bs ⟨s,c.stack.take n,c.code⟩ = some ⟨t,ys,d.code⟩ ∧
      ys ++ c.stack.drop n = d.stack := by
  cases r with
  | @new op kind ms args hist tail ops b len _ =>
    have eq := (exactGuard cov).size
    cases b <;> simp [Pop.frame,dispatch,sparse,build,width,eq,← len,paint_append len] at hit ⊢ <;> grind
  | openBox getBox use =>
    obtain ⟨x,g,eq,_⟩ := (exactGuard cov).lookup _ (.root (List.mem_cons_self ..))
    cases Option.some.inj (eq.symm.trans getBox)
    cases use <;> simp [dispatch,Pop.frame,sparse,width, *] at hit ⊢ <;> try grind
    exact ⟨_,⟨hit,rfl⟩,by rw [List.append_assoc,← List.drop_one,List.take_append_drop]⟩
  | move | copy | drop =>
    simp [dispatch,Pop.frame,width,linear,reuse,List.eraseIdx_append,List.take_append,
      List.drop_append] at hit ⊢ <;> grind
  | _ => simp [dispatch,Pop.frame,width] at hit ⊢ <;> grind


structure State where
  store : Store
  stack : Spine
  code : List Op

noncomputable def atState (s : Store) (c : Config) : State := ⟨s,encode c.stack,c.code⟩

-- Preserve the existing special case for a single, fieldless result.
def collect (st : Spine) (s : Store) : Store :=
  let t := trim s (top st)
  match st with
  | [(x,_)] => leaf x.val t
  | _ => t

theorem collect_eq (xs : Stack) (s : Store) :
    collect (encode xs) s = reclaim (trim s (endOf xs)) xs := by
  unfold collect
  rw [boundary]
  cases xs with
  | nil =>
    change trim s 0 = _
    cases s with
    | mk n rows =>
      have zero : pop 0 rows = [] := by
        induction rows with
        | nil => rfl
        | cons x xs ih => simp [pop,ih]
      simp [trim,reclaim,zero]
  | cons x xs =>
    cases xs with
    | cons => rfl
    | nil =>
      have twice (k : Nat) (rs : List (Nat × Row)) : pop k (pop k rs) = pop k rs := by
        induction rs with
        | nil => rfl
        | cons y ys ih =>
          by_cases lt : y.1 < k <;> simp [pop,lt,ih]
      simp [encoded,show encode [] = [] from rfl,trim,endOf,reclaim,twice]

def advance (sig : Param.Sig) (bs : Blocks) (st : State) : Option State := do
  let (xs,tail) := expose (width st.code) st.stack
  let next ← CommonStep.Machine.step sparse bs ⟨st.store,xs,st.code⟩
  let out := prepend next.stack tail
  let s := Live.retire sig st.code (st.stack.head?.map Prod.fst).toList next.store
  return ⟨collect out s,out,next.code⟩

theorem retireHead (ops : List Op) (xs : Stack) :
    Live.retire sig ops ((encode xs).head?.map Prod.fst).toList t = Live.retire sig ops xs t := by
  cases ops with
  | nil => rfl
  | cons op ops =>
    cases xs with
    | nil => rfl
    | cons x xs => cases x with
      | mk m v => cases op <;> cases v <;> rfl

theorem next (r : Rule bs c d) (cov : Sound c s)
    (hit : dispatch sparse bs (Pop.frame s c) = some (Pop.frame t d)) :
    advance sig bs (atState s c) =
      some (atState (collect (encode d.stack) (Live.retire sig c.code c.stack t)) d) := by
  obtain ⟨ys,h,e⟩ := localStep r cov hit
  simp [advance,atState,expose_eq,CommonStep.Machine.step_eq,h,attach,e,retireHead]

def loop (sig : Param.Sig) (bs : Blocks) (st : State) : Nat → Option State
  | 0 => some st
  | n+1 => if st.code.isEmpty then some st else do loop sig bs (← advance sig bs st) n

def evaluate (sig : Param.Sig) (p : Program) (fuel : Nat) : Option (Store × Value) := do
  let ⟨s,[(x,_)],[]⟩ ← loop sig p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ fuel | none
  return (reclaim s [x],x.val)

open Arena.Flow

theorem complete {share : Nat → Prop} {f : Nat → List Nat} {past}
    (permit : PermittedCut (Live.retire sig) bs share f e.history)
    (law : Law share e.history f) (q : Path share bs c e)
    (slots : SlotsOK share c.stack) (b : Balance share f c past)
    (ok : Valid c) (cov : Sound c s) (owned : OwnedStore s) (stop : e.code = []) :
    ∃ n t, Sound e t ∧ OwnedStore t ∧ ∀ m ≥ n,
      ContextRun.loop sig bs (atState s c) m = some (atState t e) := by
  induction q generalizing s past with
  | nil =>
    refine ⟨0,s,cov,owned,fun m _ => ?_⟩
    cases m <;> simp [ContextRun.loop,atState,stop]
  | @cons c d e r valid rest ih =>
    obtain ⟨t,g,good,post,kept,ownedCut⟩ := Live.advanceCut permit law r rest.grows slots b ok cov owned
    obtain ⟨safe,own,_⟩ := surrender kept good ownedCut
    let out := collect (encode d.stack) (Live.retire sig c.code c.stack t)
    have pair : Sound d out ∧ OwnedStore out := by
      unfold out
      rw [collect_eq]
      exact reclaimed safe good own
    obtain ⟨n,u,q,o,f⟩ := ih permit law valid post good pair.1 pair.2 stop
    have more : c.code.isEmpty = false := by cases r <;> rfl
    refine ⟨n+1,u,q,o,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      have z : ContextRun.advance sig bs (atState s c) = some (atState out d) :=
        ContextRun.next r cov g
      rw [ContextRun.loop,show (atState s c).code.isEmpty = false from more]
      exact (by simpa [z] using f m (by omega))

def Correct (d : Surface.Kernel) (t : UK2.Expr) (r : Tree) : Prop :=
    let p := r.lower.program
    ∃ s v w nf,
      (∃ n, ∀ m ≥ n, ContextRun.evaluate d.fams.sig p m = some (s,v)) ∧
      Sorted (limit v) s.rows ∧ OwnedStore s ∧
      ResultOf d.fams.sig p s v w ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf)

theorem checked {d t ty r} (gen : Prepared d t ty r) : ContextRun.Correct d t r := by
  obtain ⟨a,v,w,nf,_,_,_,base,red,last,comp,tr,ev⟩ := Arena.detailed gen
  let init : Store := ⟨0,[]⟩
  have initOk : Sound (start r.lower.program) init :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Holds,start,vals]⟩
  have valid : Valid (start r.lower.program) := by simp [Valid,start,Ordered,Below,vals]
  have own : OwnedStore init := Pop.OwnedStore.empty
  have fin := invariant tr valid
  obtain ⟨_,_,_,typed,rec,path⟩ := ev.evidence
  obtain ⟨f,law⟩ := derive fin.1 rec
  obtain ⟨n,s,cov,o,done⟩ := ContextRun.complete (past := []) (sig := d.fams.sig)
    (fun r pre post => permitted typed rec law r pre post) law path
    (by simp [SlotsOK,start]) (by simp [Balance,issued,held,vals,start]) valid initOk own rfl
  have ord := (exactGuard cov).sorted
  have cap := leafSorted (s := ⟨s.next,pop (limit v) s.rows⟩) (ord.cut (limit v)) v
  refine ⟨reclaim s [⟨linear,v⟩],v,w,nf,⟨n,?_⟩,cap,returnRegion o (Owner.subset ord _),
    ⟨a,reclaimSafe cov fin,base⟩,red,last,comp⟩
  intro m ge
  unfold ContextRun.evaluate
  have eq := done m ge
  simp only [atState,init,start,show encode [] = [] from rfl] at eq
  rw [eq]
  rfl

theorem stable {p n x} (hit : ContextRun.evaluate sig p n = some x) (k : Nat) :
    ContextRun.evaluate sig p (n+k) = some x := by
  have extend {f g : State} (z : ContextRun.loop sig p.blocks f n = some g)
      (done : g.code = []) : ContextRun.loop sig p.blocks f (n+k) = some g := by
    exact Pop.extendFuel (ContextRun.loop sig p.blocks) (ContextRun.advance sig p.blocks) (fun x => x.code)
      (fun _ => rfl) (fun _ _ => rfl) z done k
  unfold ContextRun.evaluate at *
  cases e : ContextRun.loop sig p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ n with
  | none => simp [e] at hit
  | some g =>
    obtain ⟨s,xs,ops⟩ := g
    cases ops with
    | nil => rw [extend e rfl]; rw [e] at hit; exact hit
    | cons => simp [e] at hit


def execute (d : Surface.Kernel) (t ty : Expr) (n : Nat) (depth := 0) :
    Option (Store × Value) := do
  let p ← Returning.compile d t ty depth
  ContextRun.evaluate d.fams.sig p n

theorem successFrom {d t ty r n store v} (gen : Prepared d t ty r)
    (hit : ContextRun.evaluate d.fams.sig r.lower.program n = some (store,v)) :
    Conserve.Scoped store v ∧ ∃ w nf, Live.ResultOf d.fams.sig r.lower.program store v w ∧
      Star (Generate.Entry d t) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) := by
  obtain ⟨_,_,w,nf,⟨k,done⟩,_,owned,rep,red,last,norm⟩ := ContextRun.checked gen
  have eq := ContextRun.stable hit k
  rw [done (n+k) (by omega)] at eq
  cases eq
  exact ⟨Conserve.scopedOf owned rep,w,nf,rep,red,last,norm⟩

theorem success {d t ty n depth store v} (hit : ContextRun.execute d t ty n depth = some (store,v)) :
    Conserve.Scoped store v ∧ ∃ p w nf, Returning.compile d t ty depth = some p ∧
      Live.ResultOf d.fams.sig p store v w ∧
      Star (Generate.Entry d t) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) := by
  unfold ContextRun.execute at hit
  cases h : Returning.compile d t ty depth with
  | none => simp [h] at hit
  | some p =>
    simp only [h] at hit
    obtain ⟨r,gen,rfl⟩ := Returning.prepared h
    obtain ⟨scope,w,nf,rest⟩ := ContextRun.successFrom gen hit
    exact ⟨scope,_,w,nf,rfl,rest⟩

theorem terminates (d : Surface.Kernel) (t ty : Expr) (depth : Nat) :
    (∃ s v n, ∀ m ≥ n, ContextRun.execute d t ty m depth = some (s,v)) ↔
      Whole d.module.items ∧ d.accepts t ty = true := by
  rw [← Returning.accepted d t ty depth]
  unfold ContextRun.execute
  cases h : Returning.compile d t ty depth with
  | none =>
    constructor
    · rintro ⟨s,v,n,all⟩
      exact (by simpa using all n (Nat.le_refl _))
    · intro h; contradiction
  | some p =>
    obtain ⟨_,gen,rfl⟩ := Returning.prepared h
    obtain ⟨s,v,_,_,⟨n,done⟩,_⟩ := ContextRun.checked gen
    exact ⟨fun _ => rfl,fun _ => ⟨s,v,n,done⟩⟩

#print axioms localStep
#print axioms success
#print axioms terminates
end Arena.ContextRun
