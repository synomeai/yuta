import PhysicalSub

/-! A checked path as a stream of transitions followed by optional returns.
The generator uses only an ordinary program, the current frame and Transfer bits.
Neither the path, the footprint nor a decision procedure for Absent is executed. -/
namespace ReleaseOrder
open UK2 UK3 Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Flow
open Arena.Transfer (Bits action applyAction atState)
open PhysicalSub (Allowed blank selected)

abbrev Act := PhysicalSub.Action Unit
def lane (c : Config) : PhysicalSub.World Unit := fun _ => c
def blocks (bs : Blocks) (_ : Unit) := bs
def layout : PhysicalSub.Layout Unit := fun _ => id

def target (u : Transfer.Action) (b : Bits) : Option Nat :=
  u.1.bind fun i => if i ∈ b then none else some i

def emit (i : Option Nat) (xs : List Act) : List Act :=
  match i with
  | none => xs
  | some p => .drop p :: xs

-- Observe the existing evaluator for a fixed fuel. The trace needs no
-- second interpretation of the source. In particular, erasing every
-- observation gives RegionRun on arbitrary frames, even on failure.
abbrev State := Arena.Frame Transfer.State

def record (bs : Blocks) (x : State) : Option (State × Option Nat) := do
  let g ← dispatch sparse bs ⟨x.store.1,x.stack,x.code⟩
  let u := action x.code x.stack g.store
  return (⟨applyAction u g.store x.store.2,g.stack,g.code⟩,target u x.store.2)

theorem forgetRecord (x : State) :
    (record bs x).map Prod.fst = RegionRun.step bs x := by
  simp only [record,RegionRun.step,CommonStep.Machine.step_eq]
  cases dispatch sparse bs ⟨x.store.1,x.stack,x.code⟩ <;> rfl

def generate (bs : Blocks) (x : Arena.Frame Transfer.State) : Nat → Option (List Act)
  | 0 => if x.code.isEmpty then some [] else none
  | n+1 => do
    if x.code.isEmpty then return []
    let (y,ret) ← record bs x
    let tail ← generate bs y n
    return .next () x.store.1.next :: emit ret tail

def actions (p : Program) (fuel : Nat) :=
  generate p.blocks ⟨(blank,[]),[],p.entry⟩ fuel

variable {bs : Blocks} {s t : Store} {c d e : Config} {share : Nat → Prop}
  {f : Nat → List Nat} {b : Bits} {u : Transfer.Action} {xs : List Act}

-- The trace itself records each rule, the balance update and exactly the
-- corresponding private debit. Some shared but unaliased cells may also go.
inductive Explains (sh : Nat → Prop) (foot : Nat → List Nat) (bs : Blocks) :
    Config → List Nat → List Act → Config → Prop where
  | done {c past} : Balance sh foot c past → c.code = [] → Explains sh foot bs c past [] c
  | step {c d e past dest ret xs} : Rule bs c d → SlotsOK sh c.stack →
      Balance sh foot c past →
      (∀ i, i ∈ spend sh foot c ↔ ¬sh i ∧ ret = some i) →
      Explains sh foot bs d (past ++ spend sh foot c) xs e →
      Explains sh foot bs c past (.next () dest :: emit ret xs) e

theorem returned (ef : Transfer.Effect share b d.stack s u) (ok : Live.Sound d s)
    (tail : Allowed (blocks bs) layout (lane d) (Has (applyAction u s b).1) xs (lane e)) :
    Allowed (blocks bs) layout (lane d) (Has s) (emit (target u b) xs) (lane e) := by
  cases h : u.1 with
  | none => simpa [emit,target,applyAction,h] using tail
  | some i =>
    by_cases mem : i ∈ b
    · simpa [emit,target,applyAction,h,mem] using tail
    obtain ⟨x,hit,_⟩ := ef.origin i h
    obtain ⟨safe,_,dom⟩ := Transfer.retire ef ok h mem
    have gone := (Live.releaseIff ok).mp safe
    have eq : Has (Live.release s i) = (fun j => j ≠ i ∧ Has s j) :=
      funext fun j => propext (dom j)
    simp [target,h,mem,emit]
    refine .release ⟨x,hit⟩ (fun _ j seen same => gone ((show j = i from same) ▸ seen)) ?_
    rw [← eq]
    simpa [applyAction,h,mem] using tail

theorem domain (r : Rule bs c d) (ok : Live.Sound c s) (post : Live.Sound d t)
    (change : t = s ∨ ∃ x, t = push s x) :
    Has t = PhysicalSub.mark (Has s) c s.next := by
  have a := (Live.exactGuard ok).size
  have z := (Live.exactGuard post).size
  rw [PhysicalSub.grow r] at z
  funext i
  rcases change with rfl | ⟨x,rfl⟩
  · have h : PhysicalSub.new c = false := by split at z <;> simp_all only <;> omega
    simp [PhysicalSub.mark,h]
  · simp [Pop.push] at z
    have h : PhysicalSub.new c = true := by split at z <;> simp_all only <;> omega
    by_cases eq : s.next = i <;> simp [PhysicalSub.mark,h,Has,Pop.push,Pop.get,eq]

theorem explainOne (ef : Transfer.Effect share b d.stack s (action c.code c.stack s))
    (ok : Live.Sound d s) (clean : Transfer.CleanAt c) (r : Rule bs c d)
    (slots : SlotsOK share c.stack) {a} (law : Law share a f) (auth : Transfer.Allowed share b) :
    ∀ i, i ∈ spend share f c ↔ ¬share i ∧ target (action c.code c.stack s) b = some i := by
  intro i
  have debit := Transfer.exactSpend (i := i) clean r slots law auth ok ef
  dsimp only at debit
  rw [debit,
      Transfer.removedIff (Live.exactGuard ok).sorted]
  simp [target,Option.bind_eq_some_iff]
  intro _ hit _
  obtain ⟨x,h,_⟩ := ef.origin _ hit
  exact ⟨x,h⟩

theorem derive {p : Program} {w} {past}
    (rec : Records share p w e.history) (path : Path share p.blocks c e)
    (slots : SlotsOK share c.stack) (ok : Arena.Valid c) (cov : Live.Sound c s)
    (own : OwnedStore s) (law : Law share e.history f) (clean : Transfer.CleanAt c)
    (uniq : Transfer.Unique b c.stack s) (auth : Transfer.Allowed share b)
    (bal : Balance share f c past) (stop : e.code = []) :
    ∃ xs n, (∀ m ≥ n, generate p.blocks (atState s b c) m = some xs) ∧
      Explains share f p.blocks c past xs e ∧
      Allowed (blocks p.blocks) layout (lane c) (Has s) xs (lane e) := by
  induction path generalizing s b past with
  | nil =>
    exact ⟨[],0,fun m _ => by cases m <;> simp [generate,atState,stop],
      .done bal stop,.nil⟩
  | @cons c d e r nextSlots rest ih =>
    obtain ⟨t,change,g,post⟩ := Live.advance r cov
    have ef := Transfer.project rec r rest.grows ok slots cov uniq change g post
    obtain ⟨kept,o,un,au⟩ := Transfer.safe ef auth post
      (own.advance (Live.exactGuard cov).sorted change)
    obtain ⟨xs,n,done,why,tail⟩ := ih rec nextSlots (preserve r ok) kept o law
      (Transfer.cleanStep r clean) un au (balanceStep law r slots rest.grows bal) stop
    have drop := returned ef post tail
    rw [domain r cov post change] at drop
    let u := action c.code c.stack t
    refine ⟨.next () s.next :: emit (target u b) xs,n+1,?_,
      .step r slots bal (explainOne ef post clean r slots law auth) why,.run r ?_ ?_⟩
    · intro m le
      cases m with
      | zero => omega
      | succ m =>
        have more : c.code.isEmpty = false := by cases r <;> rfl
        have h := done m (by omega)
        unfold Pop.frame at g
        unfold atState at h
        simp [generate,record,atState,more,g,u,h]
    · intro _
      refine ⟨(Live.exactGuard cov).size,?_⟩
      rintro ⟨x,hit⟩
      exact (Nat.lt_irrefl _ ((Live.exactGuard cov).sorted.bound hit))
    · have eq : PhysicalSub.set (lane c) () d = lane d := by funext j; cases j; rfl
      rw [eq]
      exact drop

theorem enough (x : State) (n : Nat) :
    (generate bs x n).isSome = ((RegionRun.loop bs x n).any (fun y => y.code.isEmpty)) := by
  induction n generalizing x with
  | zero => cases h : x.code.isEmpty <;> simp [generate,RegionRun.loop,h]
  | succ n ih =>
    rw [generate,RegionRun.loop,← forgetRecord]
    split
    · simp [*]
    · cases q : record bs x with
      | none => rfl
      | some y =>
        change _ = (RegionRun.loop bs y.1 n).any (fun q => q.code.isEmpty)
        rw [← ih]
        cases y with
        | mk z ret => cases hz : generate bs z n <;> simp [hz]

-- Successful finite observations are stable, including a zero-step return.
theorem stable {x : Arena.Frame Transfer.State} {n}
    (hit : generate bs x n = some xs) (k : Nat) :
    generate bs x (n+k) = some xs := by
  induction n generalizing x xs with
  | zero =>
    by_cases h : x.code.isEmpty = true
    · cases k <;> simpa [generate,h] using hit
    · simp [generate,h] at hit
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases h : x.code.isEmpty = true
    · simpa [generate,h] using hit
    simp only [generate,h,ite_false,Bool.false_eq_true,Option.bind_eq_bind] at hit ⊢
    cases go : record bs x with
    | none => simp [go] at hit
    | some y =>
      rcases y with ⟨z,ret⟩
      cases aux : generate bs z n with
      | none => simp [go,aux] at hit
      | some ys => simpa [go,ih aux,aux] using hit

theorem fromStart {p : Program} {w}
    (rec : Records share p w e.history) (path : Path share p.blocks (Arena.start p) e)
    (law : Law share e.history f) (stop : e.code = []) :
    ∃ xs n, (∀ m ≥ n, actions p m = some xs) ∧
      Explains share f p.blocks (Arena.start p) [] xs e ∧
      Allowed (blocks p.blocks) layout (lane (Arena.start p)) (Has blank) xs (lane e) := by
  have init : Live.Sound (Arena.start p) blank :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Live.Holds,Arena.start,vals]⟩
  obtain ⟨xs,n,run,why,legal⟩ := derive (b := []) (past := []) rec path
    (by simp [SlotsOK,Arena.start]) (by simp [Arena.Valid,Arena.start,Ordered,Arena.Below,vals])
    init OwnedStore.empty law (by simp [Transfer.CleanAt,Transfer.Clean,Arena.start])
    (by simp [Transfer.Unique,Arena.start,Transfer.weight,vals,Transfer.edges,blank])
    (by simp [Transfer.Allowed]) (by simp [Balance,issued,held,vals,Arena.start]) stop
  exact ⟨xs,n,run,why,legal⟩

open OneContext
def Certified (k : Surface.Kernel) (x : Expr) (o : Fused.Output) (xs : List Act) :=
  let p := o.program
  let t := Generate.Entry k x
  ∃ u tree a v book f,
    Param.Spends (Param.flat k.fams.sig) [] t u ∧
    Paid (Param.flat k.fams.sig) [] t tree u ∧ tree.lower.program = p ∧
    CommonStep.Origins book a (shareAt k.fams.sig book.ty) f ∧
    Conserve.Conserved p a (shareAt k.fams.sig book.ty) f ∧
    let endC : Config := ⟨a,[⟨linear,v⟩],[]⟩
    Explains (shareAt k.fams.sig book.ty) f p.blocks (Arena.start p) [] xs endC ∧
    Allowed (blocks p.blocks) layout (lane (Arena.start p)) (Has blank) xs (lane endC) ∧
    ∃ s, PhysicalSub.execute (blocks p.blocks)
      (PhysicalSub.machine layout (lane (Arena.start p)) blank) xs =
        some (PhysicalSub.machine layout (lane endC) s) ∧
      PhysicalSub.Safe layout (lane endC) s ∧
      PhysicalSub.Observed k.fams.sig t (o.normalize ()) s
        ((PhysicalSub.machine layout (lane endC) s).ctrl ())

variable {k : Surface.Kernel} {x ty : Expr} {o : Fused.Output}
theorem checked (hit : Fused.compile k x ty = some o) :
    ∃ xs n, (∀ m ≥ n, actions o.program m = some xs) ∧ Certified k x o xs := by
  obtain ⟨u,tr,a,v,book,f,w,nf,sp,paid,eq,_,_,red,last,⟨_,done⟩,rep,rec,path,law,orig⟩ :=
    CommonStep.checked hit
  obtain ⟨xs,n,run,why,legal⟩ := fromStart rec path law.1 rfl
  have safe := PhysicalSub.safeStart (fun _ : Unit => o.program) layout
  obtain ⟨s,go,post⟩ := (PhysicalSub.allOrders legal safe).1
  refine ⟨xs,n,run,u,tr,a,v,book,f,sp,paid,eq,orig,law,why,legal,s,go,post,?_⟩
  exact PhysicalSub.observe (prog := o.program)
    ⟨v,w,rfl,rfl,red,Fused.normalOfCompute hit done ▸ last,rep⟩ (post.1 ()).2

theorem success (hit : Fused.compile k x ty = some o) {m} (go : actions o.program m = some xs) :
    Certified k x o xs := by
  obtain ⟨ys,n,h,proof⟩ := checked hit
  have eq := stable go n
  rw [show generate _ _ (m+n) = some ys from h (m+n) (by omega)] at eq
  cases eq
  exact proof

open Arena.Lifetime Arena.Conserve
-- A nested application, pair, or field sequence can recursively split
-- the same budget. Both children may read a reuse slot.
theorem children {sig : Param.Sig} {book : Book} {σ : UK3.Sub} {r : Rho}
    {a : History} {g : Ctx} {l m : Yuta.Memory.ReadsAt} {u v : Uses}
    (law : Law (shareAt sig book.ty) a f)
    (left : Mask u l) (right : Mask v m)
    (st : Stock sig book g σ r (plus u v) (fun i => l i || m i)) :
    (due f (plus u v) r).Perm
      (held f (inputs l r) ++ held f (inputs m (burn l r))) ∧
    (held f (inputs l r) ++ held f (inputs m (burn l r)) ++
      rights f (burn m (burn l r))).Perm (rights f r) := by
  have first := ofStock left (st.first left) law.shared
  have second := ofStock right (st.second left right) law.shared
  change (due f _ _).Perm (rights f _ ++ rights f _) ∧
    (rights f _ ++ rights f _ ++ _).Perm _
  rw [first.1,second.1]
  refine ⟨plusDue left right st,?_⟩
  rw [List.append_assoc]
  exact (second.2.append_left _).trans first.2

-- A suspended caller is included in both the balance and the alias invariant.
-- The code window is the very one used in the proof of substitution.
theorem substitute {D : Fams} {g : Ctx} {t : Expr} {tree : Tree} {u : Uses}
    {book : Book} {σ : UK3.Sub} {r : Rho} {a : History} {p : Program} {rest : Stack}
    (tab : Tabled D) (paid : Paid (Param.flat D.sig) g t tree u)
    (st : Stock D.sig book g σ r u tree.reads) (maps : Param.Maps D.sig σ g [])
    (typed : SoundBook D.sig book) (ck : Checked D (UK3.run σ t))
    (win : Window p bs (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).2)
    (eq : c = ⟨a,inputs tree.reads r ++ rest,
      (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).1 ++ []⟩)
    (cov : Live.Sound c s) (own : OwnedStore s) (clean : Transfer.CleanAt c)
    (link : Corresponds (shareAt D.sig book.ty) p book.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig book.ty) rest) :
    ∃ book' v w z ys foot,
      Ext book book' ∧ SoundBook D.sig book' ∧ Star (UK3.run σ t) w ∧ Points book' v w ∧
      (∀ i, i < a.length → Flow.ReadsAt z [⟨linear,v⟩] i →
        ∃ j, Via a book σ r tree.reads j i) ∧
      let sh := shareAt D.sig book'.ty
      Law sh z foot ∧ held foot c.stack = due foot u r ++ held foot rest ∧
      (due foot u r ++ rights foot (burn tree.reads r)).Perm (rights foot r) ∧
      (∀ l m u₁ u₂, u = plus u₁ u₂ → tree.reads = (fun i => l i || m i) →
        Mask u₁ l → Mask u₂ m →
        (due foot u r).Perm
          (held foot (inputs l r) ++ held foot (inputs m (burn l r))) ∧
        (held foot (inputs l r) ++ held foot (inputs m (burn l r)) ++
          rights foot (burn m (burn l r))).Perm (rights foot r)) ∧
      ∀ past bits, (past ++ (due foot u r ++ held foot rest)).Perm (issued sh a.length) →
        Transfer.Unique bits c.stack s → Transfer.Allowed sh bits →
        ∃ xs n, (∀ m ≥ n, generate p.blocks (atState s bits c) m = some xs) ∧
          Explains sh foot p.blocks c past xs ⟨z,⟨linear,v⟩::ys,[]⟩ ∧
          Allowed (blocks p.blocks) layout (lane c) (Has s) xs (lane ⟨z,⟨linear,v⟩::ys,[]⟩) := by
  subst c
  obtain ⟨book',v,w,z,ys,ext,sound,red,pt,corr,path,via⟩ :=
    Lifetime.result tab paid st maps typed ck win cov link ord caller
  have valid : Arena.Valid ⟨a,inputs tree.reads r ++ rest,
      (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).1 ++ []⟩ := by
    refine ⟨ord,fun i mem => ?_⟩
    obtain ⟨_,_,hit,_⟩ := (Live.exactGuard cov).lookup i (.root mem)
    exact (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨foot,law⟩ := Flow.derive (invariant path.trace valid).1 corr.records
  have split := ofStock paid.tracks (st.ext ext) law.shared
  have take : held foot (inputs tree.reads r ++ rest) = due foot u r ++ held foot rest := by
    rw [Flow.heldAppend]; exact congrArg (· ++ held foot rest) split.1
  refine ⟨book',v,w,z,ys,foot,ext,sound,red,pt,via,law,take,split.2,?_,?_⟩
  · intro l m u₁ u₂ sum mask left right
    have combined := st.ext ext
    rw [sum,mask] at combined
    rw [sum]
    exact children law left right combined
  intro past bits bal uniq auth
  have slots : SlotsOK (shareAt D.sig book'.ty) (inputs tree.reads r ++ rest) := by
    apply SlotsOK.append
    · intro y mem
      obtain ⟨o,m,h⟩ := List.mem_filterMap.mp mem
      change o = some y at h
      subst o
      obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨_,_,_,_,_,allow,_⟩ := (st.ext ext).captured get
      exact allow
    · intro y m sh i ptr
      have read : Flow.ReadsAt a (inputs tree.reads r ++ rest) i :=
        .root (List.mem_map.mpr ⟨y,List.mem_append.mpr (.inr m),ptr⟩)
      obtain ⟨_,_,hit,_⟩ := (Live.exactGuard cov).lookup i read
      have lt : i < a.length := (List.getElem?_eq_some_iff.mp hit).choose
      unfold shareAt
      rw [(ext.2 i (link.size ▸ lt)).2]
      exact caller y m sh i ptr
  rw [← take] at bal
  exact derive corr.records path slots valid cov own law clean uniq auth bal rfl

def frees : List Act → List Nat
  | [] => []
  | .drop i :: xs => i :: frees xs
  | .next .. :: xs => frees xs

theorem account {past} (why : Explains share f bs c past xs e) :
    ∃ last, Balance share f e last ∧
      ∀ i, i ∈ last ↔ i ∈ past ∨ (¬ share i ∧ i ∈ frees xs) := by
  induction why with
  | done bal => exact ⟨_,bal,by simp [frees]⟩
  | @step c d e past dest ret xs _ _ _ exactUse _ ih =>
    obtain ⟨last,bal,eq⟩ := ih
    refine ⟨last,bal,fun i => ?_⟩
    rw [eq,List.mem_append,exactUse]
    cases ret <;> simp [frees,emit] <;> grind

theorem exactEnd {a i} (why : Explains share f bs c [] xs e)
    (law : Law share a f) (pre : e.history <+: a) (valid : Arena.Valid e)
    (old : i < e.history.length) (privateBox : ¬share i) :
    i ∈ frees xs ↔ ¬Live.Visible e i := by
  obtain ⟨last,bal,eq⟩ := account why
  rw [← lastRead bal law valid pre old privateBox,eq]
  simp [privateBox]

-- Use the existing recursive argument interpretation. No assumptions on
-- the choice of a permutation, generated drops, or physical success.
open Schedule in
theorem permutations {D : Fams} {terms : List Expr} {cost : Uses}
    (tab : Tabled D) (src : Schedulable D terms cost) :
    ∃ js : List Job, js.map Job.term = terms ∧ bill js = cost ∧
    ∀ ks, js.Perm ks → ∃ book vs hist foot xs n, ∃ (wire : List Value → List Value),
      let p := program (trees ks)
      let endC : Config := ⟨hist,temps vs,[]⟩
      SoundBook D.sig book ∧ Answers Expr.var book js (wire vs) ∧
      (∀ m ≥ n, actions p m = some xs) ∧
      Explains (shareAt D.sig book.ty) foot p.blocks (Arena.start p) [] xs endC ∧
      Allowed (blocks p.blocks) layout (lane (Arena.start p)) (Has blank) xs (lane endC) ∧
      ∃ s, PhysicalSub.execute (blocks p.blocks)
        (PhysicalSub.machine layout (lane (Arena.start p)) blank) xs =
        some (PhysicalSub.machine layout (lane endC) s) ∧ PhysicalSub.Safe layout (lane endC) s := by
  obtain ⟨js,eq,costEq,ok⟩ := src
  refine ⟨js,eq,costEq,fun ks perm => ?_⟩
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have all := fun j m => (ok j m).1
  have st : Stock D.sig b [] Expr.var [] (bill js) (trees js).reads := by
    refine ⟨rfl,fun i hit => ?_⟩
    simp [closedReads all i] at hit
  obtain ⟨book,vs,_,sound,res,run⟩ := anyOrder tab (by intro i x h; simp at h) all
    (fun j m => by rw [idRun,id_eq]; exact (ok j m).2) st (by simp [SoundBook,b]) perm
  let ts := trees ks
  let p := program ts
  have win : Window p [] (Frag.args ts.lower [] []).2 := fun _ _ _ => rfl
  obtain ⟨a,ys,rel,_,fix,_,path⟩ := run.2 p [] [] win [] [] []
    ⟨rfl,by simp [Records]⟩ ⟨.nil,by simp⟩ (by simp [SlotsOK])
  have gone := List.length_eq_zero_iff.mp fix.size
  subst ys
  simp only [List.append_nil] at path
  have tr : Path (shareAt D.sig book.ty) p.blocks (Arena.start p) ⟨a,temps vs,[]⟩ := path
  have valid : Arena.Valid (Arena.start p) := by simp [Arena.Valid,Arena.start,Ordered,Arena.Below,vals]
  obtain ⟨f,law⟩ := Flow.derive (Arena.invariant tr.trace valid).1 rel.records
  obtain ⟨xs,n,go,why,leg⟩ := fromStart rel.records tr law rfl
  obtain ⟨wire,_,back⟩ := wiring perm
  exact ⟨book,vs,a,f,xs,n,wire,sound,back _ _ _ (answer res),go,why,leg,
    (PhysicalSub.allOrders leg (PhysicalSub.safeStart (fun _ => p) layout)).1⟩

theorem privateResult {p : Program} {a v i}
    (why : Explains share f p.blocks (Arena.start p) [] xs ⟨a,[⟨linear,v⟩],[]⟩)
    (law : Law share a f) (old : i < a.length) (priv : ¬share i) :
    i ∈ frees xs ↔ ¬Flow.ReadsAt a [⟨linear,v⟩] i := by
  have trace : ∀ {c e past ys}, Explains share f p.blocks c past ys e → Trace p.blocks c e := by
    intro c e past ys h
    induction h with
    | done => exact .nil
    | step r _ _ _ _ ih => exact .cons r ih
  have init : Arena.Valid (Arena.start p) := by simp [Arena.Valid,Arena.start,Ordered,Arena.Below,vals]
  exact exactEnd why law (List.prefix_refl _) (Arena.invariant (trace why) init) old priv

#print axioms ReleaseOrder.enough
#print axioms ReleaseOrder.checked
#print axioms ReleaseOrder.success
#print axioms ReleaseOrder.substitute
#print axioms ReleaseOrder.children
#print axioms ReleaseOrder.permutations
#print axioms ReleaseOrder.privateResult
end ReleaseOrder
