import SharedRun
import OwnedOrder

/-! Typed groups, disjoint ownership and a common block table. -/
namespace SharedHeap
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Schedule
open Arena.Live (Visible)
open Arena.Lifetime (inputs)
open Arena.Flow (held Law)
open Arena.Conserve (due rights)
open Arena.Partition (pick)
open Research.Ownership (Join)

variable {base : Store} {bs : Blocks} {c d e : Config} {i : Nat}
  {I : Type} {share : Nat → Prop}

def readSet (js : List Job) := (trees js).reads
def argsCode (r : Rho) (js : List Job) (bs : Blocks) :=
  Frag.args (trees js).lower (Yuta.Memory.dense (selectEnv (readSet js) r)) bs

def entry (a : History) (r : Rho) (js : List Job) (bs : Blocks) : Config :=
  ⟨a,inputs (readSet js) r,(argsCode r js bs).1⟩

def beginAt (s : Store) (c : Config) := startAt s c.stack c.code

variable {a : History} {p : Program} {D : Fams} {b : Book} {g : Ctx} {σ : UK3.Sub}
  {r : Rho} {js l q : List Job} {f : Nat → List Nat}

def Output (D : Fams) (b : Book) (σ : UK3.Sub) (p : Program) (js : List Job) (c e : Config) :=
  ∃ b' vs rest, Ext b b' ∧ SoundBook D.sig b' ∧ Results σ js b' vs ∧
    Corresponds (shareAt D.sig b'.ty) p b'.objs e.history ∧
    e.stack = temps vs ++ rest ∧ e.code = [] ∧
    SlotsOK (shareAt D.sig b'.ty) c.stack ∧ Path (shareAt D.sig b'.ty) p.blocks c e

theorem selectedSound (st : Stock D.sig b g σ r (bill js) (readSet js))
    (ok : Live.Sound ⟨a,r.filterMap id,[]⟩ base) :
    Live.Sound (entry a r js bs) base := by
  obtain ⟨ord,sz,get⟩ := Live.iff_reads.mp ok
  refine Live.iff_reads.mpr ⟨ord,sz,fun i h => get i ?_⟩
  obtain ⟨j,_,y,hit,_,seen⟩ := (Lifetime.roots st).mp h
  apply Lifetime.widen _ seen
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact List.mem_filterMap.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨j,hit⟩,rfl⟩

theorem group (tab : Tabled D) (maps : Param.Maps D.sig σ g [])
    (book : SoundBook D.sig b) (link : Corresponds (shareAt D.sig b.ty) p b.objs a)
    (ord : Ordered a) (ok : Live.Sound ⟨a,r.filterMap id,[]⟩ base)
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j ∧ Checked D (UK3.run σ j.term))
    (st : Stock D.sig b g σ r (bill js) (readSet js))
    (win : Window p bs (argsCode r js bs).2) :
    Fits base (entry a r js bs) (beginAt base (entry a r js bs)) ∧
    ∃ n e, Chain p.blocks (entry a r js bs) e n ∧ Output D b σ p js (entry a r js bs) e := by
  refine ⟨⟨by simp [beginAt,startAt,fresh],rfl,rfl,selectedSound st ok⟩,?_⟩
  obtain ⟨b',vs,ext,sound,res,ev⟩ := anyOrder tab maps (fun j m => (all j m).1)
    (fun j m => (all j m).2) st.selected book (.refl js)
  have slots : SlotsOK (shareAt D.sig b'.ty) (inputs (readSet js) r) := by
    intro y mem
    obtain ⟨o,m,e⟩ := List.mem_filterMap.mp mem
    change o = some y at e
    subst o
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨_,_,_,_,_,allow,_⟩ := (st.ext ext).captured hj
    exact allow
  obtain ⟨z,ys,corr,_,_,_,run⟩ :=
    ev.2 p _ bs win a _ [] (Lifetime.extend link ord ext) (dense_segment _).toLayout slots
  rw [List.append_nil] at run
  obtain ⟨n,path⟩ := chain run rfl
  exact ⟨n,_,path,b',vs,ys,ext,sound,res,corr,rfl,rfl,slots,run⟩

theorem narrow (perm : js.Perm (l ++ q))
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (readSet js)) :
    Stock D.sig b g σ r (bill l) (readSet l) := by
  have sel := assemble (js := l) (fun j m => all j (perm.mem_iff.mpr (List.mem_append_left _ m)))
  obtain ⟨cost,reads⟩ := Schedule.invariant perm
  obtain ⟨add,join⟩ := Schedule.split l q
  unfold readSet at st
  rw [cost,add,reads,join] at st
  exact st.first sel.tracks

theorem divide (perm : js.Perm (l ++ q))
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (readSet js)) :
    (due f (bill js) r).Perm (due f (bill l) r ++ due f (bill q) r) :=
  (independent perm all st).2 f

theorem exclusive {ks : List Job} (perm : js.Perm (l ++ (q ++ ks)))
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (readSet js))
    (empty : ∀ i, shareAt D.sig b.ty i → f i = []) (nd : (rights f r).Nodup) :
    ∀ i ∈ due f (bill l) r, i ∉ due f (bill q) r := by
  have h := (Conserve.ofStock (assemble all).tracks st empty).2
  have uniq := (List.nodup_append.mp (h.nodup_iff.mpr nd)).1
  have outer := divide (f := f) perm all st
  have tail := perm.trans List.perm_append_comm
  have inner := divide (f := f) (List.Perm.refl (q ++ ks))
    (fun j m => all j (tail.mem_iff.mpr (List.mem_append_left _ m))) (narrow tail all st)
  have no := (List.nodup_append.mp (outer.nodup_iff.mp uniq)).2.2
  exact fun i x y => no i x i (inner.mem_iff.mpr (List.mem_append_left _ y)) rfl

theorem collect (groups : List (List Job))
    (all : ∀ j ∈ groups.flatten, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill groups.flatten) (readSet groups.flatten)) :
    (due f (bill groups.flatten) r).Perm
      (groups.flatMap fun l => due f (bill l) r) := by
  induction groups with
  | nil =>
    simp only [List.flatten_nil,bill,List.flatMap_nil]
    have eq : ∀ rho, due f zero rho = [] := by
      intro rho
      induction rho with
      | nil => rfl
      | cons x xs ih =>
        have ne : (zero 0).get 1 ≠ 1 := by decide
        have t : tail zero = zero := rfl
        cases x <;> simp [due,ne,t,ih]
    rw [eq]
  | cons l gs ih =>
    have swap : (l::gs).flatten.Perm (gs.flatten ++ l) := List.perm_append_comm
    exact (divide (.refl (l ++ gs.flatten)) all st).trans
      ((ih (fun j m => all j (List.mem_append_right _ m)) (narrow swap all st)).append_left _)

-- The combined debit and the caller's untouched resources recover the
-- original rights exactly, including physical generation numbers.
theorem rejoin {groups : List (List Job)} {L : Owner.Tickets}
    (order : js.Perm groups.flatten)
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (readSet js))
    (law : Law (shareAt D.sig b.ty) a f) (nd : (rights f r).Nodup) :
    let claims := groups.flatMap fun l => due f (bill l) r
    let caller := rights f (burn (readSet js) r)
    (claims ++ caller).Perm (rights f r) ∧ (claims ++ caller).Nodup ∧
      Join (pick L claims) (pick L caller) (pick L (rights f r)) := by
  have route := (Conserve.ofStock (assemble all).tracks st law.shared).2
  have tail := (Schedule.invariant order)
  have total : (due f (bill js) r).Perm (groups.flatMap fun l => due f (bill l) r) := by
    unfold readSet at st
    rw [tail.1,tail.2] at st
    rw [tail.1]
    exact collect groups (fun j m => all j (order.mem_iff.mpr m)) st
  have back := (total.symm.append_right _).trans route
  exact ⟨back,back.nodup_iff.mpr nd,Partition.split nd back.symm⟩

theorem held_eq {f' : Nat → List Nat} {xs : Stack}
    (agree : ∀ i, Value.ptr i ∈ vals xs → f i = f' i) : held f xs = held f' xs := by
  unfold held
  generalize vals xs = vs at *
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons,ih (fun i m => agree i (.tail _ m))]
    cases v with
    | ptr i => rw [Flow.part,Flow.part,agree i (.head _)]
    | _ => rfl

theorem stableLaw {sh f' z} (ord : Ordered a) (law : Law share a f)
    (new : Law sh z f') (pre : a <+: z) (same : ∀ k, k < a.length → (share k ↔ sh k)) :
    ∀ k, k < a.length → f k = f' k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro low
    obtain ⟨⟨kind,fs⟩,hit⟩ : ∃ row, a[k]? = some row := ⟨_,List.getElem?_eq_getElem low⟩
    rw [law.unfoldAt _ _ _ hit,new.unfoldAt _ _ _ (Flow.atPrefix pre hit)]
    have tok : Flow.token share k = Flow.token sh k := by
      by_cases h : share k
      · simp [Flow.token,h,(same k low).mp h]
      · simp [Flow.token,h,mt (same k low).mpr h]
    rw [tok,held_eq (f := f) (f' := f') (xs := fs) (fun i m =>
      ih i (ord _ _ _ hit _ m) (Nat.lt_trans (ord _ _ _ hit _ m) low))]

theorem audit {past} (q : Path share bs c e) (stop : e.code = [])
    (law : Law share e.history f) (slots : SlotsOK share c.stack)
    (b : Flow.Balance share f c past) (tr : Trace bs c d) :
    ∃ used, Flow.Audit share f bs c past d used ∧ Flow.Balance share f d used ∧
      d.history <+: e.history := by
  induction q generalizing past d with
  | nil =>
    cases tr with
    | nil => exact ⟨_,.done b,b,List.prefix_refl _⟩
    | cons r _ => cases r <;> contradiction
  | cons r valid rest ih =>
    cases tr with
    | nil => exact ⟨_,.done b,b,(Path.cons r valid rest).grows⟩
    | cons step tail =>
      cases Option.some.inj ((Arena.tickRule r).symm.trans (Arena.tickRule step))
      obtain ⟨u,h,z,grow⟩ := ih stop law valid (Flow.balanceStep law r slots rest.grows b) tail
      exact ⟨u,.next b r h,z,grow⟩

-- The residual caller is outside this lane, so its rights are unavailable
-- from the start. Audit records the exact debits of actual machine steps.
theorem accounting {past}
    (law : Law (shareAt D.sig b.ty) a f)
    (bal : Flow.Balance (shareAt D.sig b.ty) f ⟨a,r.filterMap id,[]⟩ past)
    (ord : Ordered a) (sz : a.length = b.objs.length)
    (ok : Live.Sound ⟨a,r.filterMap id,[]⟩ base)
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (readSet js))
    (out : Output D b σ p js (entry a r js bs) e)
    (tr : Trace p.blocks (entry a r js bs) d) :
    let unavailable := past ++ rights f (burn (readSet js) r)
    ∃ sh f' used, Flow.Audit sh f' p.blocks (entry a r js bs) unavailable d used ∧
      Flow.Balance sh f' d used ∧ (used ++ held f' d.stack).Nodup ∧
      ∀ i ∈ due f (bill js) r, i ∈ used ↔ ¬ Visible d i := by
  classical
  obtain ⟨b',vs,rest,ext,_,_,corr,_,stop,slots,run⟩ := out
  let sh := shareAt D.sig b'.ty
  have same (i : Nat) (lt : i < a.length) : shareAt D.sig b.ty i ↔ sh i := by
    unfold sh shareAt
    rw [(ext.2 i (sz ▸ lt)).2]
  have init : Arena.Valid (entry a r js bs) := by
    refine ⟨ord,fun j mem => ?_⟩
    obtain ⟨_,_,hit,_⟩ := (Live.exactGuard (selectedSound (bs := bs) st ok)).lookup j (.root mem)
    exact (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨f',new⟩ := Flow.derive (Arena.invariant run.trace init).1 corr.records
  have agree := stableLaw ord law new run.grows same
  have eq : held f' (entry a r js bs).stack = held f (entry a r js bs).stack :=
    held_eq (fun j mem => (agree j (init.2 j mem)).symm)
  have issued : Flow.issued sh a.length = Flow.issued (shareAt D.sig b.ty) a.length := by
    unfold Flow.issued
    apply List.filter_congr
    intro i m
    simp [(same i (List.mem_range.mp m))]
  obtain ⟨debit,split⟩ := Conserve.ofStock (assemble all).tracks st law.shared
  let prior := past ++ rights f (burn (readSet js) r)
  have start : Flow.Balance sh f' (entry a r js bs) prior := by
    unfold Flow.Balance
    rw [eq]
    change ((past ++ rights f (burn (readSet js) r)) ++
      rights f (selectEnv (trees js).reads r)).Perm (Flow.issued sh a.length)
    rw [issued,debit,List.append_assoc]
    exact ((List.perm_append_comm.trans split).append_left past).trans bal
  obtain ⟨used,log,h,pre⟩ := audit run stop new slots start tr
  refine ⟨sh,f',used,log,h,Flow.unique h,?_⟩
  intro i mine
  have org := bal.mem_iff.mp (List.mem_append.mpr (.inr
    (split.mem_iff.mp (List.mem_append_left _ mine))))
  obtain ⟨m,priv⟩ := List.mem_filter.mp org
  have low : i < a.length := List.mem_range.mp m
  have grows : a <+: d.history := by
    have more : ∀ {x y : Config}, Trace p.blocks x y → x.history <+: y.history := by
      intro x y t
      induction t with
      | nil => exact List.prefix_refl _
      | cons r _ ih =>
        apply List.IsPrefix.trans _ ih
        cases r <;> first | exact List.prefix_refl _ | exact ⟨_,rfl⟩
    exact more tr
  exact Flow.lastRead h new (Arena.invariant tr init) pre (Nat.lt_of_lt_of_le low grows.length_le)
    (mt (same i low).mpr (of_decide_eq_true priv))

theorem protectedCaller {past}
    (law : Law (shareAt D.sig b.ty) a f)
    (bal : Flow.Balance (shareAt D.sig b.ty) f ⟨a,r.filterMap id,[]⟩ past)
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (readSet js))
    (borrow : i ∈ due f (bill js) r)
    (valid : Arena.Valid ⟨a,(burn (readSet js) r).filterMap id,[]⟩) :
    ¬ Flow.ReadsAt a ((burn (readSet js) r).filterMap id) i := by
  classical
  have debit := (Conserve.ofStock (assemble all).tracks st law.shared).2
  have nd : (rights f r).Nodup := (List.nodup_append.mp (Flow.unique bal)).2.1
  have dis := (List.nodup_append.mp (debit.nodup_iff.mpr nd)).2.2
  have org := bal.mem_iff.mp (List.mem_append.mpr (.inr
    (debit.mem_iff.mp (List.mem_append_left _ borrow))))
  have priv := of_decide_eq_true (List.mem_filter.mp org).2
  intro seen
  exact dis i borrow i (Flow.carried law seen priv (fun _ => Live.below valid.1 valid.2)) rfl

variable [DecidableEq I]

-- Allocate disjoint block windows in one program, keeping existing
-- closure addresses stable. No relocation pass is needed.
def table (r : Rho) (jobs : I → List Job) : List I → Blocks → Blocks × (I → Blocks)
  | [],pre => (pre,fun _ => [])
  | j::ids,pre =>
    let next := table r jobs ids (argsCode r (jobs j) pre).2
    (next.1,fun k => if k = j then pre else next.2 k)

theorem table_ok (jobs : I → List Job) (ids : List I) (pre : Blocks) :
    let t := table r jobs ids pre
    pre <+: t.1 ∧ ∀ j ∈ ids, (argsCode r (jobs j) (t.2 j)).2 <+: t.1 := by
  induction ids generalizing pre with
  | nil => exact ⟨List.prefix_refl _,by simp⟩
  | cons j ids ih =>
    have aux := ih (argsCode r (jobs j) pre).2
    refine ⟨List.IsPrefix.trans ((trees (jobs j)).prefixCode _ _) aux.1,?_⟩
    intro k m
    by_cases e : k = j
    · subst k; simpa only [table,ite_true] using aux.1
    · simpa only [table,ite_eq_right e] using aux.2 k ((List.mem_cons.mp m).resolve_left e)

omit [DecidableEq I] in
theorem extendLink {q : Program} {world}
    (link : Corresponds share p world a) (pre : p.blocks <+: q.blocks) :
    Corresponds share q world a := by
  refine ⟨link.size,?_⟩
  intro i kind fs hit
  obtain ⟨obj,get,shape,fields,grant⟩ := link.records i kind fs hit
  refine ⟨obj,get,?_,fields,grant⟩
  cases shape with
  | pair => exact .pair
  | node => exact .node
  | fn clo =>
    obtain ⟨before,eq,le,atBlock,here⟩ := clo
    apply Shape.fn
    refine ⟨before,eq,le,?_,?_⟩
    · intro j l h
      have lt := (List.getElem?_eq_some_iff.mp here).choose
      obtain ⟨tail,z⟩ := pre
      rw [← z,List.getElem?_append_left (Nat.lt_trans h lt)]
      exact atBlock j l h
    · obtain ⟨tail,z⟩ := pre
      rw [← z,List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).choose]
      exact here

-- Any number of groups of argument occurrences. Count every occurrence once.
theorem typed {past} {jobs : I → List Job}
    (tab : Tabled D) (maps : Param.Maps D.sig σ g [])
    (book : SoundBook D.sig b) (before : Corresponds (shareAt D.sig b.ty) p b.objs a)
    (ord : Ordered a) (ok : Live.Sound ⟨a,r.filterMap id,[]⟩ base)
    (law : Law (shareAt D.sig b.ty) a f)
    (bal : Flow.Balance (shareAt D.sig b.ty) f ⟨a,r.filterMap id,[]⟩ past)
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j ∧ Checked D (UK3.run σ j.term))
    (st : Stock D.sig b g σ r (bill js) (readSet js))
    (ids : List I) (cover : (∀ j, j ∈ ids) ∧ ids.Nodup) (partition : js.Perm (ids.flatMap jobs)) :
    let starts := (table r jobs ids p.blocks).2
    let program : Program := ⟨[],(table r jobs ids p.blocks).1⟩
    let src := fun j => entry a r (jobs j) (starts j)
    let pool := fun j => beginAt base (src j)
    let blocks := fun _ : I => program.blocks
    let claims := (ids.map jobs).flatMap fun l => due f (bill l) r
    (∀ L, Join (pick L claims) (pick L (rights f (burn (readSet js) r))) (pick L (rights f r))) ∧
    Separated base.next (shareAt D.sig b.ty) (fun j => due f (bill (jobs j)) r) src ∧
    ∃ len ends, (∃ w : List (Weave.Event len), Weave.Linear w) ∧ Running base blocks pool src ends len ∧
      (∀ j, Output D b σ program (jobs j) (src j) (ends j)) ∧
      (∀ j d, Trace program.blocks (src j) d →
        ∃ sh f' used, Flow.Audit sh f' program.blocks (src j)
            (past ++ rights f (burn (readSet (jobs j)) r)) d used ∧
          Flow.Balance sh f' d used ∧ (used ++ held f' d.stack).Nodup ∧
          ∀ i ∈ due f (bill (jobs j)) r, i ∈ used ↔ ¬Visible d i) ∧
      ∃ out : I → Local, (∀ w : List (Weave.Event len), Weave.Linear w →
        play base blocks pool w = fun j => some (out j)) ∧ ∀ j, Fits base (ends j) (out j) := by
  let starts := (table r jobs ids p.blocks).2
  let program : Program := ⟨[],(table r jobs ids p.blocks).1⟩
  have tabOk := table_ok (r := r) jobs ids p.blocks
  have link := extendLink (q := program) before tabOk.1
  have win (j : I) : Window program (starts j) (argsCode r (jobs j) (starts j)).2 := by
    intro k _ lt
    obtain ⟨tail,h⟩ := tabOk.2 j (cover.1 j)
    change (table r jobs ids p.blocks).1[k]? = _
    rw [← h,List.getElem?_append_left lt]
  have nd : (rights f r).Nodup := (List.nodup_append.mp (Flow.unique bal)).2.1
  have one (j : I) : ∃ rest, js.Perm (jobs j ++ rest) :=
    ⟨_,partition.trans ((List.perm_cons_erase (cover.1 j)).flatMap_right jobs)⟩
  have two (j k : I) (ne : j ≠ k) : ∃ rest, js.Perm (jobs j ++ (jobs k ++ rest)) := by
    have pull := List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr (cover.1 k))
    exact ⟨_,partition.trans (((List.perm_cons_erase (cover.1 j)).trans (pull.cons j)).flatMap_right jobs)⟩
  have good := fun j m => (all j m).1
  have sub (j : I) := narrow (one j).choose_spec good st
  have members (j : I) := fun k m => all k ((one j).choose_spec.mem_iff.mpr (List.mem_append_left _ m))
  have each (j : I) := group tab maps book link ord ok (members j) (sub j) (win j)
  obtain ⟨len,h⟩ := Classical.axiomOfChoice (fun j => (each j).2)
  obtain ⟨ends,cert⟩ := Classical.axiomOfChoice h
  let src := fun j => entry a r (jobs j) (starts j)
  have run : Running base (fun _ => program.blocks) (fun j => beginAt base (src j)) src ends len :=
    ⟨(Live.exactGuard ok).sorted,fun j => (each j).1,fun j => (cert j).1⟩
  have order : js.Perm (ids.map jobs).flatten := by
    rw [← List.flatMap_def]; exact partition
  refine ⟨fun _ => (rejoin order good st law nd).2.2,⟨fun j k ne => exclusive (two j k ne).choose_spec good st law.shared nd,?_⟩,
    len,ends,⟨Weave.serial len ids,fun j => by
      rw [Weave.serialProject j ids cover.2,ite_eq_left (cover.1 j)]⟩,run,fun j => (cert j).2,
      fun j _ tr => accounting law bal ord link.size ok (fun k m => (members j k m).1)
        (sub j) (cert j).2 tr,finish run⟩
  intro j i _ priv read
  have eq := (Conserve.ofStock (assemble (js := jobs j) (fun k m => (members j k m).1)).tracks
    (sub j) law.shared).1
  change i ∈ due f (bill (jobs j)) r
  rw [← eq]
  apply Flow.carried law read priv
  intro k seen
  obtain ⟨_,_,hit,_⟩ := (Live.exactGuard (selectedSound (bs := starts j) (sub j) ok)).lookup k seen
  exact (List.getElem?_eq_some_iff.mp hit).choose

-- Input to typed comes from the existing erasure derivation, including
-- logically present but runtime-erased fields.
theorem fromPaid {ms xs ts u}
    (paid : PaidArgs (Param.flat D.sig) g ms xs ts u)
    (checked : ∀ x ∈ xs, Checked D (UK3.run σ x))
    (stock : Stock D.sig b g σ r u ts.reads) :
    ∃ js, js.map Job.term = xs ∧ js.map Job.mode = ms ∧ bill js = u ∧
      (∀ j ∈ js, Good (Param.flat D.sig) g j ∧ Checked D (UK3.run σ j.term)) ∧
      Stock D.sig b g σ r (bill js) (readSet js) := by
  obtain ⟨js,rfl,rfl,rfl,rfl,ok⟩ := extract paid
  exact ⟨js,rfl,rfl,rfl,fun j m => ⟨ok j m,checked _ (List.mem_map_of_mem m)⟩,stock⟩

#print axioms typed
#print axioms fromPaid
#print axioms rejoin
#print axioms readable
#print axioms accounting
#print axioms protectedCaller
#print axioms interrupt
end SharedHeap
