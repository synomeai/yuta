import Conserve

/-! Substitution, observable dependencies and lifetime of a caller's region. -/
namespace Arena.Lifetime
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live
variable {a z : History} {g : Ctx} {s : Param.Sig} {b : Book} {r : Rho}
  {σ : Sub} {u : Uses} {tree : Tree} {t x : Expr} {i : Nat} {xs : Stack}
  {c d : Config} {store : Store} {bs : Blocks} {l : Yuta.Memory.ReadsAt}

-- Every field path starts at an actual stack slot. The slot may be a loan.
theorem root (seen : Flow.ReadsAt a xs i) :
    ∃ y ∈ xs, Flow.ReadsAt a [y] i := by
  induction seen with
  | root mem =>
    obtain ⟨y,h,e⟩ := List.mem_map.mp mem
    exact ⟨y,h,.root (List.mem_map.mpr ⟨_,.head _,e⟩)⟩
  | field _ hit mem ih =>
    obtain ⟨y,h,start⟩ := ih
    exact ⟨y,h,.field start hit mem⟩

theorem widen {ys : Stack} (sub : ∀ y ∈ xs, y ∈ ys) (seen : Flow.ReadsAt a xs i) :
    Flow.ReadsAt a ys i := by
  induction seen with
  | root mem =>
    obtain ⟨y,h,e⟩ := List.mem_map.mp mem
    exact .root (List.mem_map.mpr ⟨_,sub y h,e⟩)
  | field _ hit mem ih => exact .field (ih sub) hit mem

-- Index j and σ j are logical evidence, not extra object metadata.
def Via (a : History) (b : Book) (σ : Sub) (r : Rho) (l : Yuta.Memory.ReadsAt)
    (j i : Nat) :=
  l j = true ∧ ∃ y, r[j]? = some (some y) ∧ Points b y.val (σ j) ∧ Flow.ReadsAt a [y] i

def inputs (l : Yuta.Memory.ReadsAt) (r : Rho) := (selectEnv l r).filterMap id

theorem roots (st : Stock s b g σ r u l) :
    Flow.ReadsAt a (inputs l r) i ↔ ∃ j, Via a b σ r l j i := by
  constructor
  · intro seen
    obtain ⟨y,mem,h⟩ := root seen
    obtain ⟨o,m,e⟩ := List.mem_filterMap.mp mem
    change o = some y at e
    subst o
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨read,get⟩ := selected hj
    obtain ⟨_,_,_,_,pt,_⟩ := st.captured hj
    exact ⟨j,read,y,get,pt,h⟩
  · rintro ⟨j,read,y,get,_,seen⟩
    apply widen _ seen
    simp only [List.mem_singleton,forall_eq]
    have h := select_at l r j
    rw [read,get] at h
    have eq : (selectEnv l r)[j]? = some (some y) := by
      cases e : (selectEnv l r)[j]? <;> simp [e] at h ⊢
      exact h
    exact List.mem_filterMap.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨j,eq⟩,rfl⟩

-- The same rule for inputs, returned values, and captures. A frame may
-- hold another view of the same cell, even if both slots are linear.
theorem readsAppend {ys : Stack} :
    Flow.ReadsAt a (xs ++ ys) i ↔ Flow.ReadsAt a xs i ∨ Flow.ReadsAt a ys i := by
  constructor
  · intro seen
    obtain ⟨y,mem,path⟩ := root seen
    rcases List.mem_append.mp mem with m | m
    · exact .inl (widen (by simpa using m) path)
    · exact .inr (widen (by simpa using m) path)
  · exact fun h => Or.elim h (widen (fun _ m => List.mem_append.mpr (.inl m)))
      (widen (fun _ m => List.mem_append.mpr (.inr m)))

-- Exact at either boundary. The candidate region is supplied, not found
-- by traversing the heap. No assumption on how its cells were used.
theorem cutIff {rest : Stack} {ids : List Nat}
    (layout : c.stack = xs ++ rest) (ok : Sound c store) :
    Sound c (ids.foldl Live.release store) ↔
      ∀ i ∈ ids, ¬Flow.ReadsAt c.history xs i ∧ ¬Flow.ReadsAt c.history rest i := by
  simp only [Uniqueness.region ids ok,Visible,layout,readsAppend,not_or]

-- Entry: relate the first view to the closing substitution.
theorem entry {rest : Stack} {ids : List Nat} (st : Stock s b g σ r u l)
    (layout : c.stack = inputs l r ++ rest) (ok : Sound c store) :
    Sound c (ids.foldl Live.release store) ↔
      ∀ i ∈ ids, (∀ j, ¬Via c.history b σ r l j i) ∧ ¬Flow.ReadsAt c.history rest i := by
  simp only [cutIff layout ok,roots st,not_exists]

-- Exit: discharge *all* the rights of a candidate region exactly when
-- neither the result nor the caller retains a view. Includes consumed
-- inputs and new temporaries. No knowledge of the entry state is needed.
theorem relinquish {ids : List Nat} {rest : Stack} {h tickets} (blocks : Blocks)
    (layout : c.stack = xs ++ rest) (cov : Sound c store)
    (own : Owner.Tracks store h tickets) (nd : ids.Nodup)
    (live : ∀ i ∈ ids, Has store i) :
    (Sound c (ids.foldl Live.release store) ∧
      Owner.Tracks (ids.foldl Live.release store) (Uniqueness.returnCells ids h)
        (Uniqueness.returnRights ids tickets) ∧
      ∀ i ∈ ids, ∀ e, Trace blocks c e → ¬Visible e i) ↔
    ∀ i ∈ ids, ¬Flow.ReadsAt c.history xs i ∧ ¬Flow.ReadsAt c.history rest i := by
  rw [← cutIff layout cov]
  exact ⟨And.left,fun after =>
    Uniqueness.freeRegion cov own nd live ((Uniqueness.region ids cov).mp after)⟩

def Through (a : History) (b : Book) (o : Option Slot) (x : Expr) (i : Nat) :=
  ∃ y, o = some y ∧ Points b y.val x ∧ Flow.ReadsAt a [y] i

-- Two placements of the same world agree on every field path, even if
-- their closure block numbers differ.
theorem transport {p q w sh sh'} (left : Corresponds sh p w a)
    (right : Corresponds sh' q w z) (seen : Flow.ReadsAt a xs i) :
    Flow.ReadsAt z xs i := by
  induction seen with
  | root h => exact .root h
  | field _ hit mem ih =>
    obtain ⟨o,get,_,rfl,_⟩ := left.records _ _ _ hit
    obtain ⟨_,eq,_⟩ := right.find get
    exact .field ih eq mem

theorem extend {p b'} (rel : Corresponds (shareAt s b.ty) p b.objs a)
    (ord : Ordered a) (ext : Ext b b') :
    Corresponds (shareAt s b'.ty) p b.objs a := by
  refine ⟨rel.size,?_⟩
  intro j k fs hit
  obtain ⟨o,get,shape,eq,grant⟩ := rel.records _ _ _ hit
  refine ⟨o,get,shape,eq,?_⟩
  intro y mem sh n ptr
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have low := ord _ _ _ hit n (List.mem_map.mpr ⟨y,eq.symm ▸ mem,ptr⟩)
  unfold shareAt at sh ⊢
  rw [(ext.2 j lt).2] at sh
  rw [(ext.2 n (Nat.lt_trans low lt)).2]
  exact grant y mem sh n ptr

-- A proof of dependencies of the actual value, not just its type.
-- Simulate the selected substitution with the caller's stack as suffix.
theorem result {D : Fams} {p : Program} {rest : Stack} {ops : List Op}
    (tab : Tabled D) (paid : Paid (Param.flat D.sig) g t tree u)
    (st : Stock D.sig b g σ r u tree.reads) (maps : Param.Maps D.sig σ g [])
    (book : SoundBook D.sig b) (ck : Checked D (UK3.run σ t))
    (win : Window p bs (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).2)
    (ok : Sound ⟨a,inputs tree.reads r ++ rest,
      (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).1 ++ ops⟩ store)
    (link : Corresponds (shareAt D.sig b.ty) p b.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest) :
    ∃ b' v w z ys, Ext b b' ∧ SoundBook D.sig b' ∧ Star (UK3.run σ t) w ∧
      Points b' v w ∧ Corresponds (shareAt D.sig b'.ty) p b'.objs z ∧
      Path (shareAt D.sig b'.ty) p.blocks
        ⟨a,inputs tree.reads r ++ rest,
          (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).1 ++ ops⟩
        ⟨z,⟨linear,v⟩::ys,ops⟩ ∧
      ∀ i, i < a.length → Flow.ReadsAt z [⟨linear,v⟩] i →
        ∃ j, Via a b σ r tree.reads j i := by
  obtain ⟨_,typed⟩ := ck.has
  have task := (fullEval tab (tab.table.2.ready.strong .nil typed)).1
  obtain ⟨b',v,w,ext,sound,red,pt,future⟩ := task rfl paid maps st.selected book ck
  have ev := future _ _ (.refl _)
  have rel := extend link ord ext
  have slots : SlotsOK (shareAt D.sig b'.ty) rest := by
    intro y m sh n ptr
    have read : Flow.ReadsAt a (inputs tree.reads r ++ rest) n :=
      .root (List.mem_map.mpr ⟨y,List.mem_append.mpr (.inr m),ptr⟩)
    obtain ⟨_,_,hit,_⟩ := (exactGuard ok).lookup n read
    have lt : n < a.length := (List.getElem?_eq_some_iff.mp hit).choose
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
  obtain ⟨z,ys,corr,_,_,_,run⟩ :=
    ev.simulate p _ bs win a _ ops rel ((dense_segment _).suffix rest) (safe.append slots)
  refine ⟨b',v,w,z,ys,ext,sound,red,pt,corr,run,?_⟩
  intro i lt seen
  -- Replay only in Prop, without the caller. The result cannot borrow
  -- even a single pointer solely from the suspended continuation.
  obtain ⟨z0,ys0,corr0,_,_,_,run0⟩ :=
    ev.simulate p _ bs win a _ [] rel (dense_segment _).toLayout safe
  have start0 : Sound ⟨a,inputs tree.reads r,
      (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).1 ++ []⟩ store := by
    obtain ⟨P,guard,roots⟩ := ok
    exact ⟨P,guard,(Live.append.mp roots).1⟩
  apply (roots st).mp
  exact Classical.byContradiction fun no =>
    Uniqueness.lifetime start0 lt no run0.trace
      (widen (by simp [temps]) (transport corr corr0 seen))


-- The ordinary dependent β rule supplies the closing substitution.
-- A witness points either to the argument (index zero), or to a capture.
theorem application {D : Fams} {p : Program} {mode A o rest ops}
    (tab : Tabled D) (paid : Paid (Param.flat D.sig) (⟨mode,A⟩::g) t tree u)
    (fit : YutaUsage.Fits mode (u 0)) (arg : Bound D.sig b mode x o)
    (caps : Stock D.sig b g σ r (tail u) (fun j => tree.reads (j+1)))
    (maps : Param.Maps D.sig σ g []) (actual : Param.Types D.sig [] x (UK3.run σ A))
    (book : SoundBook D.sig b) (ck : Checked D (UK2.subst [x] (UK3.run (up σ) t)))
    (win : Window p bs (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads (o::r))) bs).2)
    (ok : Sound ⟨a,inputs tree.reads (o::r) ++ rest,
      (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads (o::r))) bs).1 ++ ops⟩ store)
    (link : Corresponds (shareAt D.sig b.ty) p b.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest) :
    ∃ b' v w z ys, Ext b b' ∧ SoundBook D.sig b' ∧
      Star (UK2.subst [x] (UK3.run (up σ) t)) w ∧ Points b' v w ∧
      Corresponds (shareAt D.sig b'.ty) p b'.objs z ∧
      Path (shareAt D.sig b'.ty) p.blocks
        ⟨a,inputs tree.reads (o::r) ++ rest,
          (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads (o::r))) bs).1 ++ ops⟩
        ⟨z,⟨linear,v⟩::ys,ops⟩ ∧
      ∀ i, i < a.length → Flow.ReadsAt z [⟨linear,v⟩] i →
        ((u 0).get 1 ≠ 0 ∧ Through a b o x i) ∨
        ∃ j, (u (j+1)).get 1 ≠ 0 ∧ Through a b (r[j]?.join) (σ j) i := by
  rw [Compute.beta] at ck ⊢
  have st := arg.push (A := A) paid.tracks fit caps
  obtain ⟨b',v,w,z,ys,ext,sound,red,pt,corr,run,dep⟩ :=
    result tab paid st (mapsPush maps actual) book ck win ok link ord caller
  refine ⟨b',v,w,z,ys,ext,sound,red,pt,corr,run,?_⟩
  intro i old seen
  obtain ⟨j,read,y,get,points,path⟩ := dep i old seen
  have nz : (u j).get 1 ≠ 0 := fun zero =>
    Bool.false_ne_true (((paid.tracks j).1 zero).symm.trans read)
  cases j with
  | zero => exact .inl ⟨nz,y,Option.some.inj get,points,path⟩
  | succ j =>
    change r[j]? = some (some y) at get
    exact .inr ⟨j,nz,y,by simp [get],points,path⟩


#print axioms cutIff
#print axioms application
#print axioms entry
#print axioms relinquish
#print axioms result
end Arena.Lifetime
