import FusedConserve

import Lifetime
namespace Arena.OriginDrop
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live
variable {a z : History} {g : Ctx} {s : Param.Sig} {b : Book} {r : Rho}
  {σ : Sub} {u : Uses} {tree : Tree} {t x : Expr} {i : Nat} {xs : Stack}
  {c d : Config} {store : Store} {bs : Blocks} {l : Yuta.Memory.ReadsAt}
  {h : Owner.Memory} {tickets : Owner.Tickets}

-- A retained slot in the caller is ordinary reuse data. The sole
-- generation ticket lives in Owner.Tracks, never in the borrowed value.
def loan (i : Nat) : Slot := ⟨reuse,.ptr i⟩
def ret (v : Value) : Slot := ⟨linear,v⟩

theorem separate {f : Nat → List Nat} (q : Stock s b g σ r (times reuse.weight u) l)
    (empty : ∀ i, shareAt s b.ty i → f i = [])
    (ok : Sound c store) (own : Owner.Tracks store h tickets)
    (kept : loan i ∈ c.stack) :
    burn l r = r ∧ Conserve.rights f (selectEnv l r) = [] ∧
    ∃ gen, tickets i = some gen ∧ (h i).gen = gen ∧ ¬Sound c (Live.release store i) := by
  have seen : Visible c i := .root (List.mem_map.mpr ⟨_,kept,rfl⟩)
  obtain ⟨row,get,_⟩ := (exactGuard ok).lookup i seen
  obtain ⟨gen,ticket⟩ := (own.2 i).mp ⟨row,get⟩
  have loaned := Conserve.reuseArgument q empty
  exact ⟨loaned.1,loaned.2,gen,ticket,(Research.Ownership.current own.1 ticket).1,
    Conserve.stillBorrowed ok kept⟩

-- A derived cleanup instruction. Only the origin may use this variant.
def dropOwner (y : Arena.Frame Store) : Option (Arena.Frame Store) :=
  match y.stack,y.code with
  | v::⟨.pass .reuse,.ptr j⟩::tail,.drop 1::ops =>
    some ⟨Live.release y.store j,v::tail,ops⟩
  | _,_ => none

def atDrop (z : History) (v : Value) (i : Nat) (xs : Stack) (ops : List Op) : Config :=
  ⟨z,ret v::loan i::xs,.drop 1::ops⟩

def resumed (z : History) (v : Value) (xs : Stack) (ops : List Op) : Config :=
  ⟨z,ret v::xs,ops⟩

theorem ordinary {v ops} :
    Rule bs (atDrop z v i xs ops) (resumed z v xs ops) :=
  Rule.drop (pre := [ret v]) (xs := xs) (m := reuse) (v := .ptr i) (.inl rfl)

theorem forget {v ops} (ok : Sound (atDrop z v i xs ops) store) :
    Sound (resumed z v xs ops) store := by
  obtain ⟨P,g,roots⟩ := ok
  exact ⟨P,g,Live.cons.mpr ⟨(Live.cons.mp roots).1,(Live.cons.mp (Live.cons.mp roots).2).2⟩⟩

theorem exactDrop {v ops} (ok : Sound (atDrop z v i xs ops) store) :
    Sound (resumed z v xs ops) (Live.release store i) ↔
      ¬Flow.ReadsAt z [ret v] i ∧ ¬Flow.ReadsAt z xs i := by
  rw [releaseIff (forget ok)]
  change (¬ Flow.ReadsAt z ([ret v] ++ xs) i) ↔ _
  rw [Lifetime.readsAppend,not_or]

theorem finish {v ops} (blocks : Blocks) (ok : Sound (atDrop z v i xs ops) store)
    (own : Owner.Tracks store h tickets)
    (result : ¬Flow.ReadsAt z [ret v] i) (caller : ¬Flow.ReadsAt z xs i) :
    dropOwner (Pop.frame store (atDrop z v i xs ops)) =
      some (Pop.frame (Live.release store i) (resumed z v xs ops)) ∧
    Sound (resumed z v xs ops) (Live.release store i) ∧
    Owner.Tracks (Live.release store i) (Research.Ownership.free h i)
      (Research.Ownership.put tickets i none) ∧
    ¬Has (Live.release store i) i ∧
    ∀ e, Trace blocks (resumed z v xs ops) e → ¬Visible e i := by
  have seen : Visible (atDrop z v i xs ops) i := .root (by simp [atDrop,vals,loan])
  obtain ⟨row,get,hit,_⟩ := (exactGuard ok).lookup i seen
  have sorted := (exactGuard ok).sorted
  have gone := (exactDrop ok).mpr ⟨result,caller⟩
  exact ⟨rfl,gone,Owner.releaseAt own ⟨_,get⟩ (fun _ => hasAfter sorted),
    fun h => ((hasAfter sorted).mp h).1 rfl,fun _ tr =>
      Uniqueness.lifetime (forget ok) (List.getElem?_eq_some_iff.mp hit).choose
        ((releaseIff (forget ok)).mp gone) tr⟩

-- Execute an isolated fragment. All continuations are ordinary stack
-- suffixes. The owner instruction is emitted outside the fragment.
def run (bs : Blocks) (y : Arena.Frame Store) : Nat → Option (Arena.Frame Store)
  | 0 => if y.code.isEmpty then some y else none
  | n+1 => if y.code.isEmpty then some y else do run bs (← dispatch sparse bs y) n


-- The starting ticket is the very same generation at return.
theorem preserveTicket (tr : Trace bs c d) (ok : Sound c store)
    (own : Owner.Tracks store h tickets) (old : i < store.next) (done : d.code = []) :
    ∃ t h' l' N, Sound d t ∧ Owner.Tracks t h' l' ∧ l' i = tickets i ∧ h' i = h i ∧
      ∀ n ≥ N, run bs (Pop.frame store c) n = some (Pop.frame t d) := by
  induction tr generalizing store h tickets with
  | nil =>
    refine ⟨_,_,_,0,ok,own,rfl,rfl,fun n _ => ?_⟩
    cases n <;> simp [run,Pop.frame,done]
  | @cons c d e step tail ih =>
    obtain ⟨t,change,exec,post⟩ := Live.advance step ok
    have stable : ∃ H L, Owner.Tracks t H L ∧ L i = tickets i ∧ H i = h i ∧ i < t.next := by
      rcases change with rfl|⟨row,rfl⟩
      · exact ⟨_,_,own,rfl,rfl,old⟩
      have empty : Pop.get store.rows store.next = none := by
        cases eq : Pop.get store.rows store.next with
        | none => rfl
        | some => exact (Nat.lt_irrefl _ ((exactGuard ok).sorted.bound eq)).elim
      obtain ⟨H,L,_,own',_,same⟩ := Owner.allocateAt own empty row
      exact ⟨H,L,own',(same i (Nat.ne_of_lt old)).2,(same i (Nat.ne_of_lt old)).1,Nat.lt_succ_of_lt old⟩
    obtain ⟨H,L,own',keep,eq,lt⟩ := stable
    obtain ⟨t',H',L',N,last,auth,tick,cell,loop⟩ := ih post own' lt done
    refine ⟨t',H',L',N+1,last,auth,tick.trans keep,cell.trans eq,?_⟩
    have non : (Pop.frame store c).code.isEmpty = false := by cases step <;> rfl
    rintro (_|n) le
    · omega
    simp [run,non,exec,loop n (by omega)]

-- Any old address reachable from a retained older root would have to
-- precede it. This holds even for shared closures with nested fields.
theorem before (ord : Ordered z) (low : Below xs i) :
    ¬Flow.ReadsAt z xs i := by
  suffices ∀ j, Flow.ReadsAt z xs j → j < i from fun h => Nat.lt_irrefl _ (this i h)
  intro j seen
  induction seen with
  | root h => exact low _ h
  | field _ hit mem ih => exact Nat.lt_trans (ord _ _ _ hit _ mem) (ih low)

theorem validOf (ok : Sound c store) (ord : Ordered c.history) : Valid c := by
  refine ⟨ord,fun j mem => ?_⟩
  obtain ⟨_,_,hit,_⟩ := (exactGuard ok).lookup j (.root mem)
  exact (List.getElem?_eq_some_iff.mp hit).choose


open Lifetime (inputs)
def code (tree : Tree) (r : Rho) (bs : Blocks) :=
  tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs

def entry (a : History) (tree : Tree) (r : Rho) (bs : Blocks) (rest : Stack) : Config :=
  let args := inputs tree.reads r
  ⟨a,args ++ rest,(code tree r bs).1 ++ Frag.cleanup args.length⟩

-- Keep the ordinary compact layout and append its already existing cleanup.
-- The isolated replay is solely in Prop, never an extra run of the interpreter.
theorem bodyWitness {D : Fams} {p : Program} {rest : Stack}
    (tab : Tabled D) (paid : Paid (Param.flat D.sig) g t tree u)
    (st : Stock D.sig b g σ r u tree.reads) (maps : Param.Maps D.sig σ g [])
    (book : SoundBook D.sig b) (ck : Checked D (UK3.run σ t))
    (win : Window p bs (code tree r bs).2)
    (ok : Sound (entry a tree r bs rest) store)
    (link : Corresponds (shareAt D.sig b.ty) p b.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest) :
    ∃ b' v w z, Ext b b' ∧ SoundBook D.sig b' ∧ Star (UK3.run σ t) w ∧
      Points b' v w ∧ Corresponds (shareAt D.sig b'.ty) p b'.objs z ∧
      Path (shareAt D.sig b'.ty) p.blocks (entry a tree r bs rest) (resumed z v rest []) ∧
      Eval (shareAt D.sig b'.ty) b.objs (selectEnv tree.reads r) tree b'.objs
        (burn tree.reads (selectEnv tree.reads r)) v ∧
      ∀ j, j < a.length → Flow.ReadsAt z [ret v] j →
        ∃ k, Lifetime.Via a b σ r tree.reads k j := by
  obtain ⟨_,typed⟩ := ck.has
  have task := (fullEval tab (tab.table.2.ready.strong .nil typed)).1
  obtain ⟨b',v,w,ext,sound,red,pt,future⟩ := task rfl paid maps st.selected book ck
  have ev := future _ _ (.refl _)
  have rel := Lifetime.extend link ord ext
  have slots : SlotsOK (shareAt D.sig b'.ty) rest := by
    intro y m sh n ptr
    have lt := (validOf ok ord).2 n (List.mem_map.mpr ⟨y,List.mem_append.mpr (.inr m),ptr⟩)
    unfold shareAt
    rw [(ext.2 n (link.size ▸ lt)).2]
    exact caller y m sh n ptr
  have safe : SlotsOK (shareAt D.sig b'.ty) (inputs tree.reads r) := by
    intro y mem
    obtain ⟨o,m,e⟩ := List.mem_filterMap.mp mem
    change o = some y at e
    subst o
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨_,_,_,_,_,allow,_⟩ := (st.ext ext).captured hj
    exact allow
  have seg := dense_segment (selectEnv tree.reads r)
  obtain ⟨z,ys,corr,lay,fix,allowed,path⟩ :=
    ev.simulate p _ bs win a _ (Frag.cleanup (inputs tree.reads r).length) rel
      (seg.suffix rest) (safe.append slots)
  obtain ⟨pre,rfl,len,clean⟩ := seg.done lay fix st.clear
  have cleanPath := clean.path (bs := p.blocks) (a := z) (v := v) (tail := []) allowed
  rw [len,List.append_nil] at cleanPath
  refine ⟨b',v,w,z,ext,sound,red,pt,corr,path.trans cleanPath,ev,?_⟩
  intro j lt seen
  obtain ⟨z0,_,corr0,_,_,_,run0⟩ :=
    ev.simulate p _ bs win a _ [] rel seg.toLayout safe
  have start0 : Sound ⟨a,inputs tree.reads r,(code tree r bs).1 ++ []⟩ store := by
    obtain ⟨P,guard,roots⟩ := ok
    exact ⟨P,guard,(Live.append.mp roots).1⟩
  apply (Lifetime.roots st).mp
  exact Classical.byContradiction fun no =>
    Uniqueness.lifetime start0 lt no run0.trace
      (Lifetime.widen (by simp [temps,ret]) (Lifetime.transport corr corr0 seen))


theorem body {D : Fams} {p : Program} {rest : Stack}
    (tab : Tabled D) (paid : Paid (Param.flat D.sig) g t tree u)
    (st : Stock D.sig b g σ r u tree.reads) (maps : Param.Maps D.sig σ g [])
    (book : SoundBook D.sig b) (ck : Checked D (UK3.run σ t))
    (win : Window p bs (code tree r bs).2)
    (ok : Sound (entry a tree r bs rest) store)
    (link : Corresponds (shareAt D.sig b.ty) p b.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest) :
    ∃ b' v w z, Ext b b' ∧ SoundBook D.sig b' ∧ Star (UK3.run σ t) w ∧
      Points b' v w ∧ Corresponds (shareAt D.sig b'.ty) p b'.objs z ∧
      Path (shareAt D.sig b'.ty) p.blocks (entry a tree r bs rest) (resumed z v rest []) ∧
      ∀ j, j < a.length → Flow.ReadsAt z [ret v] j →
        ∃ k, Lifetime.Via a b σ r tree.reads k j := by
  obtain ⟨_,_,_,_,ext,sound,red,pt,corr,path,_,dep⟩ :=
    bodyWitness tab paid st maps book ck win ok link ord caller
  exact ⟨_,_,_,_,ext,sound,red,pt,corr,path,dep⟩

-- An ordinary reference to an older object can never point forward.
-- A newly returned leaf cannot contain even a single field path.
-- Only inspect the result and the head of the existing sparse store.
def detached (s : Store) (i : Nat) (v : Value) : Bool :=
  decide (limit v ≤ i) || match v,s.rows with
    | .ptr j,(k,(_,[]))::_ => j == k && j != i
    | _,_ => false

theorem detachedSafe {v ops} (ok : Sound (atDrop z v i xs ops) store)
    (ord : Ordered z) (test : detached store i v = true) :
    ¬Flow.ReadsAt z [ret v] i := by
  unfold detached at test
  simp only [Bool.or_eq_true] at test; rcases test with low|leaf
  · apply before ord
    cases v <;> simp [limit,Below,vals,ret] at low ⊢
    exact of_decide_eq_true low
  split at leaf
  · rename_i _ j k kind rows top
    simp at leaf
    obtain ⟨rfl,diff⟩ := leaf
    have root : Visible (atDrop z (.ptr j) i xs ops) j := .root (by simp [atDrop,vals,ret])
    obtain ⟨row,get,hit,_⟩ := (exactGuard ok).lookup j root
    simp [top,Pop.get] at get
    subst row
    change z[j]? = some (kind,[]) at hit
    suffices ∀ n, Flow.ReadsAt z [ret (.ptr j)] n → n = j from fun seen => diff (this i seen).symm
    intro n seen
    generalize hx : [ret (.ptr j)] = ys at seen
    induction seen with
    | root mem => simpa [← hx,ret,vals] using mem
    | field _ row mem ih =>
      have := ih hx
      subst_vars
      simp [hit] at row
      obtain ⟨_,rfl⟩ := row
      simp [vals] at mem
  · contradiction

-- Choose the instruction once at emission. No share test, ticket or
-- bit on a slot is needed. A borrowed binder always uses plain drop.
inductive Exit where
  | plain | direct | byResult
  deriving DecidableEq, Repr

-- The purely static policy is the default at a fresh origin.
def staticExit (tree : Tree) : Exit := if tree.reads 0 then .plain else .direct

-- Optional refinement for nonzero uses.
def emit (tree : Tree) : Exit := if tree.reads 0 then .byResult else .direct

def output (e : Exit) (s : Store) (i : Nat) (v : Value) :=
  match e with
  | .plain => s
  | .direct => Live.release s i
  | .byResult => if detached s i v then Live.release s i else s

def close (e : Exit) (y : Arena.Frame Store) : Option (Arena.Frame Store) :=
  match y.stack with
  | v::⟨.pass .reuse,.ptr j⟩::tail => some ⟨output e y.store j v.val,v::tail,[]⟩
  | _ => none

def execute (e : Exit) (bs : Blocks) (y : Arena.Frame Store) (n : Nat) :=
  (run bs y n).bind (close e)

theorem unused (paid : Paid (Param.flat s) g t tree u) (zero : (u 0).get 1 = 0) :
    emit tree = .direct := by simp [emit,(paid.tracks 0).1 zero]


-- Generation consumption and the read barrier are stated separately.
def Settled (bs : Blocks) (c : Config) (s t : Store) (h : Owner.Memory)
    (l : Owner.Tickets) (i : Nat) :=
  Sound c t ∧
  ((t = s ∧ Owner.Tracks t h l) ∨
   (t = Live.release s i ∧ ¬ Has t i ∧
    Owner.Tracks t (Research.Ownership.free h i) (Research.Ownership.put l i none) ∧
    ∀ e, Trace bs c e → ¬Visible e i))

theorem settle {v} (blocks : Blocks) (ok : Sound (atDrop z v i xs []) store)
    (own : Owner.Tracks store h tickets) (ord : Ordered z) (caller : Below xs i)
    (dep : Flow.ReadsAt z [ret v] i → tree.reads 0 = true) :
    Settled blocks (resumed z v xs []) store (output (emit tree) store i v) h tickets i ∧
    (Has (output (emit tree) store i v) i ↔ tree.reads 0 = true ∧ detached store i v = false) := by
  have done (no : ¬Flow.ReadsAt z [ret v] i) :
      Settled blocks (resumed z v xs []) store (Live.release store i) h tickets i ∧
      ¬Has (Live.release store i) i := by
    obtain ⟨_,cov,auth,out,next⟩ := finish blocks ok own no (before ord caller)
    exact ⟨⟨cov,.inr ⟨rfl,out,auth,next⟩⟩,out⟩
  cases used : tree.reads 0 with
  | false =>
    have no := done (fun r => Bool.false_ne_true (used.symm.trans (dep r)))
    simpa [emit,used,output] using no
  | true =>
    cases test : detached store i v with
    | true => simpa [emit,used,output,test] using done (detachedSafe ok ord test)
    | false =>
      have seen : Visible (atDrop z v i xs []) i := .root (by simp [atDrop,vals,loan])
      obtain ⟨row,get,_⟩ := (exactGuard ok).lookup i seen
      have mem : Has store i := ⟨row,get⟩
      simp only [emit,used,output,test,↓reduceIte,Bool.false_eq_true,iff_true,true_and]
      exact ⟨⟨forget ok,.inl ⟨rfl,own⟩⟩,mem⟩

theorem staticSettle {v} (blocks : Blocks) (ok : Sound (atDrop z v i xs []) store)
    (own : Owner.Tracks store h tickets) (caller : Below xs i) (ord : Ordered z)
    (dep : Flow.ReadsAt z [ret v] i → tree.reads 0 = true) :
    Settled blocks (resumed z v xs []) store (output (staticExit tree) store i v) h tickets i ∧
    (Has (output (staticExit tree) store i v) i ↔ tree.reads 0 = true) := by
  cases used : tree.reads 0 with
  | false =>
    simpa [emit,staticExit,used] using settle blocks ok own ord caller dep
  | true =>
    have seen : Visible (atDrop z v i xs []) i := .root (by simp [atDrop,vals,loan])
    obtain ⟨row,get,_⟩ := (exactGuard ok).lookup i seen
    simp only [staticExit,used,output,↓reduceIte,iff_true]
    exact ⟨⟨forget ok,.inl ⟨rfl,own⟩⟩,row,get⟩

-- A fresh scope. In the proof, the retained handle is in the stack suffix.
-- Captures and continuation must predate it. No condition on the returned
-- value is assumed; it may contain the argument through arbitrarily many fields.
theorem application {D : Fams} {p : Program} {A}
    (tab : Tabled D) (paid : Paid (Param.flat D.sig) (⟨reuse,A⟩::g) t tree u)
    (fit : YutaUsage.Fits reuse (u 0)) (arg : Bound D.sig b reuse x (some (loan i)))
    (caps : Stock D.sig b g σ r (tail u) (fun j => tree.reads (j+1)))
    (maps : Param.Maps D.sig σ g []) (actual : Param.Types D.sig [] x (UK3.run σ A))
    (book : SoundBook D.sig b) (ck : Checked D (UK2.subst [x] (UK3.run (up σ) t)))
    (win : Window p bs (code tree (some (loan i)::r) bs).2)
    (ok : Sound (entry a tree (some (loan i)::r) bs (loan i::xs)) store)
    (link : Corresponds (shareAt D.sig b.ty) p b.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig b.ty) (loan i::xs))
    (older : Below (r.filterMap id ++ xs) i)
    (own : Owner.Tracks store h tickets) :
    ∃ b' v w z pre H L N,
      Star (UK2.subst [x] (UK3.run (up σ) t)) w ∧ Points b' v w ∧
      Corresponds (shareAt D.sig b'.ty) p b'.objs z ∧
      Owner.Tracks pre H L ∧ L i = tickets i ∧ H i = h i ∧
      Settled p.blocks (resumed z v xs []) pre (output (staticExit tree) pre i v) H L i ∧
      (Has (output (staticExit tree) pre i v) i ↔ tree.reads 0 = true) ∧
      (∀ n ≥ N, execute (staticExit tree) p.blocks
        (Pop.frame store (entry a tree (some (loan i)::r) bs (loan i::xs))) n =
        some (Pop.frame (output (staticExit tree) pre i v) (resumed z v xs []))) ∧
      Settled p.blocks (resumed z v xs []) pre (output (emit tree) pre i v) H L i ∧
      (Has (output (emit tree) pre i v) i ↔ tree.reads 0 = true ∧ detached pre i v = false) ∧
      ∀ n ≥ N, execute (emit tree) p.blocks
        (Pop.frame store (entry a tree (some (loan i)::r) bs (loan i::xs))) n =
        some (Pop.frame (output (emit tree) pre i v) (resumed z v xs [])) := by
  rw [Compute.beta] at ck ⊢
  have st := arg.push (A := A) paid.tracks fit caps
  obtain ⟨b',v,w,z,_,_,red,pt,rel,path,dep⟩ :=
    body tab paid st (mapsPush maps actual) book ck win ok link ord caller
  have valid := validOf ok ord
  have lt : i < a.length := valid.2 i
    (List.mem_map.mpr ⟨loan i,List.mem_append.mpr (.inr (.head _)),rfl⟩)
  have lo : i < store.next := by rw [(exactGuard ok).size]; exact lt
  obtain ⟨pre,H,L,N,cov,track,ticket,cell,loop⟩ :=
    preserveTicket path.trace ok own lo rfl
  have ready : Sound (atDrop z v i xs []) pre := cov
  have fromArg : Flow.ReadsAt z [ret v] i → tree.reads 0 = true := by
    intro read
    obtain ⟨j,used,y,get,_,seen⟩ := dep _ lt read
    cases j with
    | zero => exact used
    | succ j =>
      have mem : y ∈ r.filterMap id :=
        List.mem_filterMap.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨j,get⟩,rfl⟩
      exact (before ord (belowAppend.mp older).1
        (Lifetime.widen (by simpa using mem) seen)).elim
  obtain ⟨safe,iff⟩ := settle p.blocks ready track (invariant path.trace valid).1
    (belowAppend.mp older).2 fromArg
  obtain ⟨staticOK,staticIff⟩ := staticSettle p.blocks ready track (belowAppend.mp older).2
    (invariant path.trace valid).1 fromArg
  refine ⟨b',v,w,z,pre,H,L,N,red,pt,rel,track,ticket,cell,staticOK,staticIff,?_,safe,iff,?_⟩
  · intro n le
    rw [execute,loop n le]
    rfl
  intro n le
  rw [execute,loop n le]
  rfl



-- Issue at the allocating side. Captures and the suspended caller are
-- exactly the old frame. Thus the age premise needs no run-time test.
theorem issue {k fs ops} (old : Sound ⟨a,fs ++ (r.filterMap id ++ xs),ops⟩ store)
    (ord : Ordered a) (owner : Owner.Tracks store h tickets) (bodyTree : Tree) (blocks : Blocks) :
    let j := store.next
    let next := Pop.push store (k,fs)
    let hist := a ++ [(k,fs)]
    Below (r.filterMap id ++ xs) j ∧ Ordered hist ∧
    Sound (entry hist bodyTree (some (loan j)::r) blocks (loan j::xs)) next ∧
    ∃ H L, Owner.Tracks next H L ∧ L j = some (h j).gen := by
  have valid := validOf old ord
  have gd := exactGuard old
  have size : store.next = a.length := gd.size
  have empty : Pop.get store.rows store.next = none := by
    cases e : Pop.get store.rows store.next with
    | none => rfl
    | some => exact (Nat.lt_irrefl _ (gd.sorted.bound e)).elim
  obtain ⟨H,L,_,track,tick,_⟩ := Owner.allocateAt owner empty (k,fs)
  obtain ⟨P,guard,roots⟩ := old
  have fields := (Live.append.mp roots).1
  have kept := Live.append.mp (Live.append.mp roots).2
  have auth := Live.pushGuard (x := (k,fs)) guard fields
  have keep : Holds (fun j => j = store.next ∨ P j) (loan store.next::xs) :=
    Live.cons.mpr ⟨fun _ eq => .inl (Value.ptr.inj eq).symm,Live.widen kept.2 _⟩
  refine ⟨by rw [size]; exact (belowAppend.mp valid.2).2,
    Arena.extend ord (belowAppend.mp valid.2).1,
    ⟨_,auth,Live.append.mpr ⟨?_,keep⟩⟩,H,L,track,tick⟩
  intro j mem
  obtain ⟨y,m,e⟩ := List.mem_map.mp mem
  obtain ⟨o,m1,eq⟩ := List.mem_filterMap.mp m
  change o = some y at eq
  subst o
  obtain ⟨n,hit⟩ := List.mem_iff_getElem?.mp m1
  have get := (selected hit).2
  cases n with
  | zero =>
    have same : loan store.next = y := Option.some.inj (Option.some.inj get)
    subst y
    exact .inl (Value.ptr.inj e).symm
  | succ n =>
    exact .inr (kept.1 j (List.mem_map.mpr ⟨y,
      List.mem_filterMap.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨n,get⟩,rfl⟩,e⟩))

-- Use the very same free-variable projection as closure generation.
def directExit (f : Frag) : Exit := if f.uses 0 then .plain else .direct
def lowerExit (f : Frag) : Exit := if f.uses 0 then .byResult else .direct

theorem fused {ρ : Fused.Renaming} {ctx}
    (c : Fused.Code Fused.Algebra.machine s g t) (maps : Param.Maps s (Fused.sub ρ) g ctx)
    (paid : Paid (Param.flat s) ctx (UK3.run (Fused.sub ρ) t) tree u) :
    directExit (c.gen ρ) = staticExit tree ∧
    ((u 0).get 1 = 0 → directExit (c.gen ρ) = .direct) ∧
    lowerExit (c.gen ρ) = emit tree ∧
    ((u 0).get 1 = 0 → lowerExit (c.gen ρ) = .direct) := by
  rw [← c.correct maps paid.tree,Fused.Algebra.lower]
  have eq : lowerExit tree.lower = emit tree := by rw [lowerExit,Tree.use,emit]
  have plain : directExit tree.lower = staticExit tree := by rw [directExit,Tree.use,staticExit]
  exact ⟨plain,fun zero => by simp [plain,staticExit,(paid.tracks 0).1 zero],
    eq,fun zero => eq.trans (unused paid zero)⟩


-- A surviving loan (including a returned pointer) forbids the release.
theorem escape {ops} (ok : Sound (atDrop z (.ptr i) i xs ops) store) :
    ¬Sound (resumed z (.ptr i) xs ops) (Live.release store i) :=
  fun bad => ((exactDrop ok).mp bad).1 (.root (by simp [ret,vals]))

theorem plain {v} (ok : Sound (atDrop z v i xs []) store) :
    Sound (resumed z v xs []) (output .plain store i v) := forget ok


-- Compile a closed one-argument body. The local layout uses only a dummy
-- pointer. At execution the allocation site supplies the actual address.
structure Block where
  program : Program
  exit : Exit

def compileFresh (f : Frag) : Block :=
  let env := selectEnv f.uses [some (loan 0)]
  let gen := f.code (Yuta.Memory.dense env) []
  ⟨⟨gen.1 ++ Frag.cleanup (env.filterMap id).length,gen.2⟩,directExit f⟩

def callFresh (b : Block) (s : Store) (row : Arena.Row) (caller : Stack) (fuel : Nat) :=
  let slot := loan s.next
  let stack := match b.exit with
    | .direct => slot::caller
    | _ => slot::slot::caller
  execute b.exit b.program.blocks
    ⟨Pop.push s row,stack,b.program.entry⟩ fuel

theorem compiled {v : Store} (z : Tree) (row : Arena.Row) (caller : Stack) (fuel : Nat) :
    let env := [some (loan v.next)]
    callFresh (compileFresh z.lower) v row caller fuel =
      execute (staticExit z) (code z env []).2
        (Pop.frame (Pop.push v row) (entry a z env [] (loan v.next::caller))) fuel := by
  simp only [callFresh,compileFresh,code,entry,Lifetime.inputs,Pop.frame,directExit,Tree.use,staticExit]
  cases h : z.reads 0 <;> simp [selectEnv,h,Yuta.Memory.dense,loan]

#print axioms separate
#print axioms issue
#print axioms application
#print axioms fused
#print axioms compiled
#print axioms escape
#print axioms exactDrop
end Arena.OriginDrop
