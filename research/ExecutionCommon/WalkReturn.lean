import WalkEmit
import OriginDrop

namespace WalkEmit.Return
open UK2 UK3 OneContext Param Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open Arena.OriginDrop
variable {a z : History} {s : Sig} {g : Ctx} {t : Expr} {u : Uses} {tr : Tree}
  {i : Nat} {bs : Blocks} {arms : Methods} {k : String} {v : Value} {p : Program}
  {store : Store} {sh : Nat → Prop} {w h : World}

-- The discriminator consumes one use. In a total budget of one,
-- no branch can also capture the original argument.
def scrutinizes : Expr → Bool
  | .elim _ _ _ _ (.var j) => j == 0
  | _ => false

theorem once (paid : Paid (flat s) g t tr u) (head : scrutinizes t = true)
    (one : (u 0).get 1 = 1) :
    ∃ k arms, tr = .dispatch k (.var 0) arms ∧ arms.reads 0 = false := by
  cases paid with
  | elim _ _ _ subject methods bill =>
    cases subject <;> simp [scrutinizes] at head
    subst_vars
    refine ⟨_,_,rfl,(methods.tracks bill 0).1 ?_⟩

    rename_i cost _ _ _ _ _ _ _ _ _
    change 1 + (cost 0).get 1 = (1 : YutaUsage.Q) at one
    cases e : (cost 0).get 1 <;> rw [e] at one <;> first | rfl | contradiction
    · rename_i er; cases er <;> simp at head
  | imm erased => cases erased <;> simp [scrutinizes] at head
  | _ => simp [scrutinizes] at head

-- Machine argument after a linear projection. The retained slot is
-- outside this proof run. No replacement is made in executable code.
def moved (i : Nat) : Yuta.Memory.Slot := ⟨.index,tomb (.ptr i)⟩

theorem opened {table d}
    (ord : Ordered a) (step : Rule bs ⟨a,[ret (.ptr i),moved i],[.elim k table]⟩ d) :
    d.history = a ∧ Below d.stack i := by
  generalize e : [ret (.ptr i),moved i] = ys at step
  cases step with
  | new build _ _ => cases build
  | openBox hit use =>
    simp [ret] at e; obtain ⟨rfl,rfl⟩ := e
    cases use
    exact ⟨rfl,belowAppend.mpr ⟨ord _ _ _ hit,by simp [Arena.Below,moved,tomb,vals]⟩⟩

theorem noOuter {table ys}
    (ok : Sound ⟨a,[ret (.ptr i)],[.load 0,.elim k table]⟩ store)
    (ord : Ordered a)
    (path : Trace bs ⟨a,[ret (.ptr i)],[.load 0,.elim k table]⟩ ⟨z,ret v::ys,[]⟩) :
    ¬ Flow.ReadsAt z [ret v] i := by
  cases path with
  | cons step tail =>
    have mv := Rule.move (bs := bs) (a := a) (pre := []) (xs := [])
      (ops := [.elim k table]) (v := .ptr i)
    have eq := Option.some.inj ((Arena.tickRule step).symm.trans (Arena.tickRule mv))
    subst_vars
    obtain ⟨_,_,_,post⟩ := Live.advance mv ok
    cases tail with
    | cons op rest =>
      obtain ⟨hist,low⟩ := opened ord op
      obtain ⟨_,_,_,ready⟩ := Live.advance op post
      have lt := (validOf ok ord).2 i (by simp [vals,ret])
      have no := Uniqueness.lifetime ready (i := i) (by rw [hist]; exact lt)
        (before (hist.symm ▸ ord) low) rest
      exact fun seen => no (Lifetime.widen (by simp) seen)

def choice (k : String) (arms : Methods) := Tree.dispatch k (.var 0) arms
def argEnv (m : YutaUsage.Grant) (i : Nat) : Rho := [some ⟨m,.ptr i⟩]
theorem rebind {out} (no : arms.reads 0 = false)
    (ev : Eval sh h (argEnv reuse i) (choice k arms) w out v) :
    ∃ r, Eval sh h (argEnv linear i) (choice k arms) w r v := by
  cases ev with
  | dispatch gather subj pick =>
    cases gather with
    | take hit => simp [no] at hit
    | skip _ q =>
      cases q
      cases subj with
      | var get fetch =>
        simp at get
        subst_vars
        cases fetch
        exact ⟨_,.dispatch (.skip no .nil) (.var rfl .linearMove) pick⟩

theorem layout (no : arms.reads 0 = false) (m : YutaUsage.Grant) :
    code (choice k arms) (argEnv m i) bs =
    ([.load 0,.elim k (jumpTable bs.length arms)],armBlocks k arms [none] bs) := by
  simp only [code,choice,Tree.lower,Frag.dispatch,Methods.use]
  simp [argEnv,Tree.reads,selectEnv,Yuta.Memory.dense,Frag.captures,Frag.compact,no,
    Frag.gather,Frag.var,Frag.loc,Frag.shift,armBlocks,jumpTable]

  rfl

theorem discharged {out} (no : arms.reads 0 = false)
    (ev : Eval sh h (argEnv reuse i) (choice k arms) w out v)
    (win : Window p bs (code (choice k arms) (argEnv reuse i) bs).2)
    (rel : Corresponds sh p h a) (corr : Corresponds sh p w z)
    (ord : Ordered a)
    (ok : Sound ⟨a,[ret (.ptr i)],[.load 0,.elim k (jumpTable bs.length arms)]⟩ store) :
    ¬ Flow.ReadsAt z [ret v] i := by
  obtain ⟨_,lin⟩ := rebind no ev
  rw [layout no] at win
  have eq := layout (k := k) (i := i) (bs := bs) no linear
  have sel : selectEnv (choice k arms).reads (argEnv linear i) = argEnv linear i := rfl
  unfold code at eq
  rw [sel] at eq
  have ww : Window p bs ((choice k arms).lower.code (Yuta.Memory.dense (argEnv linear i)) bs).2 := by
    rw [eq]; exact win
  obtain ⟨z',ys,corr',_,_,_,path⟩ :=
    lin.simulate p _ bs ww a _ [] rel (dense_segment _).toLayout
      (by simp [argEnv,SlotsOK,Allows,linear,reuse])
  rw [eq,List.append_nil] at path
  intro seen
  exact noOuter (bs := p.blocks) (z := z') (ys := ys) (v := v) ok ord path.trace
    (Lifetime.transport corr corr' seen)

-- Emission already gathers captures before loading the subject.
-- With one free variable a captured argument starts with load/bind.
def opensOnly : List Op → Bool
  | .load 0 :: .elim .. :: _ => true
  | _ => false

theorem front (yes : arms.reads 0 = true) :
    opensOnly (code (choice k arms) (argEnv reuse i) bs).1 = false := by
  simp only [code,choice,Tree.lower,Frag.dispatch,Methods.use]
  simp [argEnv,Tree.reads,selectEnv,Yuta.Memory.dense,Frag.captures,Frag.compact,yes,
    Frag.gather,Frag.var,Frag.loc,Frag.shift]
  rfl

def returns (t : Expr) (f : Frag) (ops : List Op) : Bool :=
  f.uses 0 && !(scrutinizes t && opensOnly ops)

def exitFor (t : Expr) (f : Frag) (ops : List Op) : Exit :=
  if returns t f ops then .plain else .direct

theorem oneRead (paid : Paid (flat s) g t tr u) (head : scrutinizes t = true)
    (one : (u 0).get 1 = 1) :
    returns t tr.lower (code tr (argEnv reuse i) bs).1 = false := by
  obtain ⟨key,arms,rfl,no⟩ := once paid head one
  rw [show Tree.dispatch key (.var 0) arms = choice key arms from rfl, layout no]
  simp [returns,opensOnly,head]

-- The instruction stream still needs the input slot even when the exit
-- releases it. Keep the old entry layout and specialize only the exit.
structure Plan where
  block : Block
  leave : Exit

def plan (t : Expr) (f : Frag) : Plan :=
  let b := compileFresh f
  ⟨b,exitFor t f b.program.entry⟩

def lower (c : Code s g t) := plan t (c.frag id)

def invoke (q : Plan) (mem : Store) (i : Nat) (xs : Stack) (fuel : Nat) :=
  let rest := loan i::xs
  let stack := match q.block.exit with
    | .direct => rest
    | _ => loan i::rest
  execute q.leave q.block.program.blocks ⟨mem,stack,q.block.program.entry⟩ fuel

def fresh (q : Plan) (mem : Store) (row : Arena.Row) (xs : Stack) :=
  invoke q (Pop.push mem row) mem.next xs

theorem headAppend (ys : List Op) (x : List Op) (short : ∀ op ∈ ys, op = Op.drop 1) :
    opensOnly (x ++ ys) = opensOnly x := by
  cases x with
  | nil =>
    cases ys with
    | nil => rfl
    | cons h tl => rw [short h (.head _)]; rfl
  | cons h tl =>
    cases tl with
    | nil =>
      cases ys with
      | nil => rfl
      | cons o os => rw [short o (.head _)]; cases h <;> simp [opensOnly]
    | cons y ys => simp only [List.cons_append]; unfold opensOnly; split <;> simp_all

theorem exitEq (c : Code s g t) (paid : Paid (flat s) g t tr u) (i : Nat) :
    (lower c).leave = exitFor t tr.lower (code tr (argEnv reuse i) []).1 := by
  have eq : tr.lower = c.frag id := c.lowerAt paid.tree
  simp only [lower,← eq,plan,compileFresh,Tree.use,code,argEnv,exitFor,returns]
  rw [headAppend _ _ (by simp [Frag.cleanup])]
  cases e : tr.reads 0 <;> simp [selectEnv,e,Yuta.Memory.dense,loan]

theorem invokeEq (c : Code s g t) (paid : Paid (flat s) g t tr u)
    (mem : Store) (i : Nat) (xs : Stack) (n : Nat) :
    invoke (lower c) mem i xs n =
      execute (lower c).leave (code tr (argEnv reuse i) []).2
        (Pop.frame mem (entry a tr (argEnv reuse i) [] (loan i::xs))) n := by
  have eq : tr.lower = c.frag id := c.lowerAt paid.tree
  simp only [invoke,lower,← eq,plan,compileFresh,Tree.use,code,argEnv,entry,Lifetime.inputs,
    Pop.frame,directExit]
  cases e : tr.reads 0 <;> simp [selectEnv,e,Yuta.Memory.dense,loan]

theorem oneExit (c : Code s g t) (paid : Paid (flat s) g t tr u)
    (head : scrutinizes t = true) (one : (u 0).get 1 = 1) :
    (lower c).leave = .direct := by
  rw [exitEq c paid 0,exitFor,oneRead paid head one]; rfl

-- The proof-side read set is the actual returned value, including all
-- transitive paths. The compiler needs no representation of this set.
theorem resultMask {rest out}
    (paid : Paid (flat s) g t tr u)
    (ev : Eval sh h (selectEnv tr.reads (argEnv reuse i)) tr w out v)
    (win : Window p bs (code tr (argEnv reuse i) bs).2)
    (rel : Corresponds sh p h a) (corr : Corresponds sh p w z) (ord : Ordered a)
    (ok : Sound (entry a tr (argEnv reuse i) bs rest) store)
    (used : Flow.ReadsAt z [ret v] i → tr.reads 0 = true)
    (seen : Flow.ReadsAt z [ret v] i) :
    returns t tr.lower (code tr (argEnv reuse i) bs).1 = true := by
  have read := used seen
  unfold returns
  rw [Tree.use,read]
  by_cases test : scrutinizes t && opensOnly (code tr (argEnv reuse i) bs).1
  · obtain ⟨head,frontEq⟩ := Bool.and_eq_true _ _ |>.mp test
    cases paid with
    | elim _ _ _ subj methods bill =>
      cases subj <;> simp [scrutinizes] at head
      · subst_vars
        rename_i key _ _ _ _ _ _ arms _ _ _ _ _
        have no : arms.reads 0 = false := by
          cases e : arms.reads 0
          · rfl
          · exact frontEq.symm.trans (front (k := key) (i := i) (bs := bs) e)
        exfalso
        refine discharged no ev win rel corr ord (store := store) ?_ seen
        obtain ⟨P,guard,roots⟩ := ok
        refine ⟨P,guard,?_⟩
        have first := (Live.append.mp roots).1
        simpa [Live.Holds,vals,ret,Lifetime.inputs,argEnv,selectEnv,Tree.reads] using first
      · rename_i er; cases er <;> simp at head
    | imm erased => cases erased <;> simp [scrutinizes] at head
    | _ => simp [scrutinizes] at head
  · simp [test]

-- Follow the first heap edge out of the argument. We reason about
-- paths in the immutable pre-call history, even after the row is freed.
theorem outerOrField {j} (seen : Flow.ReadsAt a [loan i] j) :
    j = i ∨ ∃ kind fs, a[i]? = some (kind,fs) ∧ Flow.ReadsAt a fs j := by
  generalize he : [loan i] = roots at seen
  induction seen with
  | root m => exact .inl (by simpa [← he,loan,vals] using m)
  | field _ hit m ih =>
    right
    rcases ih he with same | ⟨k,fs,get,fromField⟩
    · subst_vars; exact ⟨_,_,hit,.root m⟩
    · exact ⟨k,fs,get,.field fromField hit m⟩

def Inherits (a z : History) (i : Nat) (v : Value) (leave : Exit) :=
  ∀ j, j < a.length → Flow.ReadsAt z [ret v] j →
    (j = i ∧ leave = .plain) ∨
      ∃ kind fs, a[i]? = some (kind,fs) ∧ Flow.ReadsAt a fs j

theorem identity {out} (ev : Eval sh h (argEnv reuse i) (.var 0) w out v) :
    v = .ptr i := by
  cases ev with
  | var get fetch =>
    simp [argEnv] at get
    subst_vars
    cases fetch
    rfl

-- A scope has one free argument. Other live roots are the older caller.
-- The beta substitution can still include arbitrary closed type indices.
theorem application {D : Fams} {b : Book} {σ : UK3.Sub} {A x : Expr}
    {xs : Stack} {mem : Owner.Memory} {tickets : Owner.Tickets}
    (tab : Tabled D) (c : Code D.sig [⟨reuse,A⟩] t)
    (paid : Paid (flat D.sig) [⟨reuse,A⟩] t tr u)
    (fit : YutaUsage.Fits reuse (u 0)) (arg : Bound D.sig b reuse x (some (loan i)))
    (maps : Param.Maps D.sig σ [] []) (actual : Param.Types D.sig [] x (UK3.run σ A))
    (book : SoundBook D.sig b) (ck : Checked D (UK2.subst [x] (UK3.run (up σ) t)))
    (ok : Sound (entry a tr (argEnv reuse i) [] (loan i::xs)) store)
    (link : Corresponds (shareAt D.sig b.ty) (lower c).block.program b.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig b.ty) (loan i::xs))
    (older : Arena.Below xs i) (own : Owner.Tracks store mem tickets) :
    ∃ b' v w z pre H L N,
      Star (UK2.subst [x] (UK3.run (up σ) t)) w ∧ Points b' v w ∧
      Corresponds (shareAt D.sig b'.ty) (lower c).block.program b'.objs z ∧
      Owner.Tracks pre H L ∧ L i = tickets i ∧ H i = mem i ∧
      (Flow.ReadsAt z [ret v] i → (lower c).leave = .plain) ∧
      Inherits a z i v (lower c).leave ∧
      (t = .var 0 → v = .ptr i) ∧
      Settled (lower c).block.program.blocks (resumed z v xs []) pre (output (lower c).leave pre i v) H L i ∧
      (∀ n ≥ N, invoke (lower c) store i xs n =
        some (Pop.frame (output (lower c).leave pre i v) (resumed z v xs []))) := by
  rw [Compute.beta] at ck ⊢
  have caps : Stock D.sig b [] σ [] (tail u) (fun j => tr.reads (j+1)) := by
    refine ⟨rfl,?_⟩
    intro j read
    exact (Bool.false_ne_true ((paid.scoped (j+1) (by simp)).symm.trans read)).elim
  have blocks : (lower c).block.program.blocks = (code tr (argEnv reuse i) []).2 := by
    have eq : tr.lower = c.frag id := c.lowerAt paid.tree
    simp only [lower,← eq,plan,compileFresh,Tree.use,code,argEnv]
    cases e : tr.reads 0 <;> simp [selectEnv,e,Yuta.Memory.dense,loan]
  have win : Window (lower c).block.program [] (code tr (argEnv reuse i) []).2 := by
    intro j _ _; rw [blocks]
  have st := arg.push (A := A) paid.tracks fit caps
  obtain ⟨b',v,w,z,ext,_,red,pt,rel,path,ev,dep⟩ :=
    bodyWitness tab paid st (mapsPush maps actual) book ck win ok link ord caller
  have valid := validOf ok ord
  have lt : i < a.length := valid.2 i
    (List.mem_map.mpr ⟨loan i,List.mem_append.mpr (.inr (.head _)),rfl⟩)
  have lo : i < store.next := by rw [(exactGuard ok).size]; exact lt
  obtain ⟨pre,H,L,N,cov,track,ticket,cell,loop⟩ :=
    preserveTicket path.trace ok own lo rfl
  have ready : Sound (atDrop z v i xs []) pre := cov
  have used : Flow.ReadsAt z [ret v] i → tr.reads 0 = true := by
    intro read
    obtain ⟨j,yes,y,get,_⟩ := dep _ lt read
    cases j with
    | zero => exact yes
    | succ j => simp at get
  have mask (seen : Flow.ReadsAt z [ret v] i) : (lower c).leave = .plain := by
    have yes := resultMask paid ev win (Lifetime.extend link ord ext) rel ord ok used seen
    rw [exitEq c paid i,exitFor,yes]; rfl
  refine ⟨b',v,w,z,pre,H,L,N,red,pt,rel,track,ticket,cell,mask,?_,?_,?_,?_⟩
  · intro j old seen
    obtain ⟨n,_,y,get,_,reach⟩ := dep _ old seen
    cases n with
    | succ n => simp at get
    | zero =>
      change some (some (loan i)) = some (some y) at get
      cases get
      rcases outerOrField reach with rfl | field
      · exact .inl ⟨rfl,mask seen⟩
      · exact .inr field
  · intro var
    subst t
    cases paid with
    | var => exact identity ev
    | imm er => cases er
  · have old := before (invariant path.trace valid).1 older
    rw [exitEq c paid i,exitFor]
    split
    · exact ⟨forget ready,.inl ⟨rfl,track⟩⟩
    · rename_i neg
      have no := fun seen => neg (resultMask paid ev win (Lifetime.extend link ord ext) rel ord ok used seen)
      obtain ⟨_,safe,auth,out,next⟩ := OriginDrop.finish (lower c).block.program.blocks ready track no old
      exact ⟨safe,.inr ⟨rfl,out,auth,next⟩⟩
  · intro n le
    rw [invokeEq (a := a) c paid,OriginDrop.execute,← blocks]
    change (OriginDrop.run _ (Pop.frame store (entry a tr [some (loan i)] [] (loan i::xs))) n).bind _ = _
    rw [loop n le]
    rfl

-- Open checker entry for a single fresh reuse parameter.
def compile (d : Surface.Kernel) (a body result : Expr) : Option Plan := do
  if w : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built (List.all_eq_true.mp w)
    let ok := tab.table.2.ready
    match (OneContext.walk ok ctx.known (d.entry a)).sorted ok ctx.known.formed with
    | .no _ => none
    | .yes ty _ l j =>
      let b := Binder.mk reuse ty.out
      match asksR ok ctx.known.formed b ⟨l,j⟩, Via.existsR (ty.use false) with
      | .isTrue _,.isTrue _ =>
        match Fused.check (src := target) tab (ctx.known.bind ok b ⟨l,j⟩)
          (WalkWith.Bindings.bind target ctx.env b) (d.writeAt 1 body) (d.writeAt 1 result) with
        | .no _ => none
        | .yes o => some (lower o.term)
      | _,_ => none
  else none

def Certified (d : Surface.Kernel) (a body result : Expr) (q : Plan) : Prop :=
  let S := scope d.module.items
  let A := S.at_ (d.entry a)
  let T := S.bind ⟨reuse,A⟩
  let t := T.at_ (d.writeAt 1 body)
  Whole d.module.items ∧ Asks d.fams.sig S.ctx ⟨reuse,A⟩ ∧
  Types d.fams.sig [⟨reuse,A⟩] t (T.at_ (d.writeAt 1 result)) ∧
  ∃ u tr, ∃ c : Code d.fams.sig [⟨reuse,A⟩] t,
    Spends (flat d.fams.sig) [⟨reuse,A⟩] t u ∧ YutaUsage.Fits reuse (u 0) ∧
    Paid (flat d.fams.sig) [⟨reuse,A⟩] t tr u ∧ lower c = q

theorem checkedBody {d : Surface.Kernel} {a body result : Expr}
    (whole : Whole d.module.items)
    (ask : Asks d.fams.sig (scope d.module.items).ctx ⟨reuse,(scope d.module.items).at_ (d.entry a)⟩)
    (o : Fused.SourceResult target d.fams ((scope d.module.items).bind ⟨reuse,(scope d.module.items).at_ (d.entry a)⟩)
      (d.writeAt 1 body) (d.writeAt 1 result)) :
    Certified d a body result (lower o.term) := by
  let T := d.log.tabled.table.2
  let S := scope d.module.items
  let b : Binder := ⟨reuse,S.at_ (d.entry a)⟩
  obtain ⟨F,pay⟩ := d.module.built.bounds T
  have budget : Budget (Param.frame d.fams.sig (S.bind b).ctx) (UK3.extend F o.usage.den) := by
    intro j y e
    cases j with
    | zero => cases e; exact o.checked.budget 0 ⟨reuse,.univ 0⟩ rfl
    | succ j => exact pay.budget (tail o.usage.den) (fun j a e => o.checked.budget (j+1) a e) j y e
  obtain ⟨u,sp,le⟩ := o.checked.admit.pays T.ready rfl ⟨_,o.checked.typed⟩
    (pay.toPays.bind T.ready b) (Usage.upperBudget (budget_iff.mpr o.checked.budget))
    (Usage.upperBudget (budget_iff.mpr budget))
  have fits := Usage.fits le 0 (budget 0 b rfl)
  obtain ⟨tr,paid⟩ := erasePaid (by simp [flat,T.closed]) sp
  have eq : (S.bind b).ctx = [b] := by change b::S.ctx = _; rw [show S.ctx = [] from wholeCtx whole]
  refine ⟨whole,ask,?_,?_⟩
  · exact eq ▸ o.checked.typed
  · generalize targetEq : lower o.term = q
    have aux : ∃ c : Code d.fams.sig (S.bind b).ctx ((S.bind b).at_ (d.writeAt 1 body)),
        lower c = q := ⟨o.term,targetEq⟩
    rw [eq] at aux sp paid
    obtain ⟨c,hc⟩ := aux
    exact ⟨u,tr,c,sp,fits,paid,hc⟩

theorem certified {d : Surface.Kernel} {a body result : Expr} {q : Plan}
    (hit : compile d a body result = some q) : Certified d a body result q := by
  unfold compile at hit
  split at hit
  · rename_i w
    dsimp only at hit
    split at hit
    · contradiction
    · rename_i ty _ _ _ _
      split at hit
      · rename_i ask _ _ _
        split at hit
        · contradiction
        · rename_i o eqO
          cases hit
          have same := ty.eq
          clear eqO
          revert o
          rw [same]; intro o
          exact checkedBody (List.all_eq_true.mp w) (same ▸ ask) o
      · contradiction
  · contradiction


abbrev domain (d : Surface.Kernel) (a : Expr) := (scope d.module.items).at_ (d.entry a)
abbrev expanded (d : Surface.Kernel) (a body : Expr) :=
  ((scope d.module.items).bind ⟨reuse,domain d a⟩).at_ (d.writeAt 1 body)

-- Join checker, fresh allocation and scope exit. The caller supplies the
-- typed argument and matching machine world, not an erasure or a mask.
theorem freshCorrect {d : Surface.Kernel} {ty body result x : Expr} {q : Plan}
    {b : Book} {σ : UK3.Sub} {xs fs : Stack} {kind : Kind}
    {mem : Owner.Memory} {tickets : Owner.Tickets}
    (hit : compile d ty body result = some q)
    (old : Sound ⟨a,fs ++ xs,[]⟩ store) (ord : Ordered a) (own : Owner.Tracks store mem tickets)
    (arg : Bound d.fams.sig b reuse x (some (loan store.next)))
    (maps : Param.Maps d.fams.sig σ [] [])
    (actual : Param.Types d.fams.sig [] x (UK3.run σ (domain d ty)))
    (book : SoundBook d.fams.sig b)
    (ck : Checked d.fams (UK2.subst [x] (UK3.run (up σ) (expanded d ty body))))
    (link : Corresponds (shareAt d.fams.sig b.ty) q.block.program b.objs (a ++ [(kind,fs)]))
    (caller : SlotsOK (shareAt d.fams.sig b.ty) (loan store.next::xs)) :
    ∃ b' v w z pre H L N,
      Star (UK2.subst [x] (UK3.run (up σ) (expanded d ty body))) w ∧ Points b' v w ∧
      Corresponds (shareAt d.fams.sig b'.ty) q.block.program b'.objs z ∧
      Owner.Tracks pre H L ∧ L store.next = some (mem store.next).gen ∧
      Inherits (a ++ [(kind,fs)]) z store.next v q.leave ∧
      (Flow.ReadsAt z [ret v] store.next → q.leave = .plain) ∧
      Settled q.block.program.blocks (resumed z v xs []) pre (output q.leave pre store.next v) H L store.next ∧
      ∀ n ≥ N, fresh q store (kind,fs) xs n =
        some (Pop.frame (output q.leave pre store.next v) (resumed z v xs [])) := by
  obtain ⟨_,_,_,u,tr,c,_,fit,paid,rfl⟩ := certified hit
  obtain ⟨older,ord',ok,M,T,track,tick⟩ :=
    issue (k := kind) (r := []) (xs := xs) old ord own tr []
  obtain ⟨b',v,w,z,pre,H,L,N,red,pt,rel,auth,eq,_,mask,origins,_,settled,done⟩ :=
    application d.log.tabled c paid fit arg maps actual book ck ok link ord' caller older track
  exact ⟨b',v,w,z,pre,H,L,N,red,pt,rel,auth,eq.trans tick,origins,mask,settled,done⟩

#print axioms resultMask
#print axioms application
#print axioms oneExit
#print axioms certified
#print axioms freshCorrect
end WalkEmit.Return

