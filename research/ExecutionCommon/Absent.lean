import PhysicalSub

/-! Derive the premise for a physical drop. All layout, use and reachability
arguments are proofs. No decision procedure for Absent is used. -/
namespace PhysicalSub
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop
open Arena.Live (Visible)
open Arena.Flow (Law Balance spend)
variable {I : Type} {C E : PhysicalSub.World I} {R : Layout I} {s : Store}
  {code : I → Blocks} {j : I} {i p : Nat} {d : Config} {a : History}

-- A spent token was visible before the step and cannot be read afterwards.
-- In particular, the step cannot be a simultaneous fresh allocation.
theorem spentRead {c : Config} {bs : Blocks} {share f past}
    (law : Law share a f) (r : Rule bs c d) (pre : d.history <+: a)
    (slots : SlotsOK share c.stack) (ok : Arena.Valid c) (bal : Balance share f c past)
    (used : i ∈ spend share f c) :
    new c = false ∧ ¬share i ∧ Visible c i ∧ ¬Visible d i := by
  classical
  have off : new c = false := by
    cases r with
    | new b _ _ => cases b <;> simp [spend] at used
    | openBox _ use => cases use <;> rfl
    | _ => rfl
  have post := Flow.balanceStep law r slots pre bal
  have debit : i ∈ past ++ spend share f c := List.mem_append.mpr (.inr used)
  have token := post.mem_iff.mp (List.mem_append.mpr (.inl debit))
  obtain ⟨lt,priv⟩ := List.mem_filter.mp token
  have no := of_decide_eq_true priv
  refine ⟨off,no,?_,Flow.dead post law (Arena.preserve r ok) pre debit⟩
  rw [unchanged r off] at pre lt
  apply Classical.byContradiction
  intro dead
  have old := (Flow.lastRead bal law ok pre (List.mem_range.mp lt) no).mpr dead
  exact (List.nodup_append.mp (List.nodup_append.mp (Flow.unique post)).1).2.2 i old i used rfl

variable [DecidableEq I]

-- Only an address's pre-step readers matter. A silent second alias of
-- an old name in the layout imposes no restriction on reuse.
theorem afterRead (safe : Safe R C s) (r : Rule (code j) (C j) d)
    (off : new (C j) = false) (atP : R j i = p)
    (only : ∀ k l, Visible (C k) l → R k l = p → k = j ∧ l = i) :
    Absent R (set C j d) p ↔ ¬Visible d i := by
  constructor
  · intro absent seen
    exact absent j i (by simpa [set] using seen) atP
  intro dead k l read eq
  by_cases same : k = j
  · subst k
    simp [set] at read
    have before : Visible (C j) l := by
      rcases (shadowStep r (safe.1 j).1).2 l read with old|fresh
      · exact old
      obtain ⟨_,z⟩ := (shadowStep r (safe.1 j).1).1
      obtain ⟨_,_,hit,_⟩ := (Live.exactGuard z).lookup _ read
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      rw [unchanged r off,fresh] at lt
      exact (Nat.lt_irrefl _ lt).elim
    exact dead ((only j l before eq).2 ▸ read)
  exact same (only k l (by simpa [set,same] using read) eq).1

-- Global names only have to be separated for currently visible cells.
-- This is derived below for *every* permitted prefix from a closed start.
theorem spendIff {share f past}
    (safe : Safe R C s) (distinct : ∀ key, Distinct key R C)
    (law : Law share a f) (r : Rule (code j) (C j) d) (pre : d.history <+: a)
    (slots : SlotsOK share (C j).stack) (ok : Arena.Valid (C j))
    (bal : Balance share f (C j) past) :
    i ∈ spend share f (C j) ↔
      ¬share i ∧ Visible (C j) i ∧ Absent R (set C j d) (R j i) := by
  constructor
  · intro used
    obtain ⟨off,priv,read,dead⟩ := spentRead law r pre slots ok bal used
    refine ⟨priv,read,(afterRead safe r off rfl ?_).mpr dead⟩
    intro k l seen eq
    have same := distinct (fun t _ => if t = j then 0 else 1) k l j i seen read eq
    exact ⟨by simpa using same,distinct (fun _ n => n) k l j i seen read eq⟩
  · rintro ⟨priv,read,absent⟩
    have lt := Live.below ok.1 ok.2 read
    have low : i < d.history.length := by rw [grow r]; omega
    have no : ¬Visible d i := fun h => absent j i (by simpa [set] using h) rfl
    have used := (Flow.lastRead (Flow.balanceStep law r slots pre bal) law
      (Arena.preserve r ok) pre low priv).mpr no
    have before : (C j).history <+: a := List.IsPrefix.trans (by
      show (C j).history <+: d.history
      generalize C j = c at r ⊢
      cases r <;> first | exact List.prefix_refl _ | exact ⟨_,rfl⟩) pre
    exact (List.mem_append.mp used).resolve_left (fun h => Flow.dead bal law ok before h read)

theorem laneTrace {ids} (order : Order code C ids E) (j : I) :
    Trace (code j) (C j) (E j) := by
  induction order with
  | stop => exact .nil
  | @next C E k d tail r _ ih =>
    by_cases eq : j = k
    · subst k
      exact .cons r (by simpa [set] using ih)
    · simpa [set,eq] using ih

-- No assumption about where different lanes were placed. The proof only
-- needs the prefix that has already run, never an Absent for this step.
theorem checkedSpend {k : Surface.Kernel} {x ty : Expr} {o : Fused.Output}
    {ps : I → Program} {xs : List (Action I)}
    (hit : Fused.compile k x ty = some o) (prog : ps j = o.program)
    (route : Allowed (fun t => (ps t).blocks) R (initial ps) (Has blank) xs C)
    (r : Rule (ps j).blocks (C j) d) :
    ∃ a, ∃ b : Book, ∃ f v, let sh := shareAt k.fams.sig b.ty
      SoundBook k.fams.sig b ∧ Records sh o.program b.objs a ∧
      Path sh o.program.blocks (Arena.start o.program) ⟨a,[⟨linear,v⟩],[]⟩ ∧
      Conserve.Conserved o.program a sh f ∧
      (∀ i, i ∈ spend sh f (C j) ↔
        ¬sh i ∧ Visible (C j) i ∧ Absent R (set C j d) (R j i)) ∧
      ∀ i ∈ spend sh f (C j), ∃ t,
        execute (fun l => (ps l).blocks) (machine R (initial ps) blank)
          (xs ++ [.next j 0,.drop (R j i)]) = some (machine R (set C j d) t) ∧
        Safe R (set C j d) t ∧ ¬Has t (R j i) := by
  obtain ⟨_,_,hist,v,b,f,_,_,_,_,_,book,_,_,_,_,_,rec,path,law,_⟩ := CommonStep.checked hit
  have startOk := safeStart ps R
  obtain ⟨s,ran,safe⟩ := (allOrders route startOk).1
  have distinct : ∀ key, Distinct key R C := by
    intro key
    apply names route (fun t => (startOk.1 t).1)
    · intro t l read
      obtain ⟨_,_,bad⟩ := (startOk.1 t).2 l read
      simp [blank,Pop.get] at bad
    · intro t l u m read
      obtain ⟨_,_,bad⟩ := (startOk.1 t).2 l read
      simp [blank,Pop.get] at bad
  have tr : Trace o.program.blocks (Arena.start o.program) (C j) := by
    simpa [initial,prog] using laneTrace (forget route) j
  rw [prog] at r
  obtain ⟨tail,valid,slots,past,bal⟩ := Uniqueness.suffix path rfl law.1
    (by simp [Arena.Valid,Arena.start,Ordered,Arena.Below,vals]) (by simp [Arena.start,SlotsOK])
    (past := []) (by simp [Flow.Balance,Flow.issued,Flow.held,vals,Arena.start]) tr
  have pre : d.history <+: hist := by
    generalize C j = c at tail r
    have more : c.code ≠ [] := by cases r <;> simp
    cases tail with
    | nil => exact (more rfl).elim
    | cons step _ rest =>
      cases Option.some.inj ((Arena.tickRule step).symm.trans (Arena.tickRule r))
      exact rest.grows
  have exactUse := fun i => spendIff (code := fun _ => o.program.blocks)
    (j := j) (i := i) safe distinct law.1 r pre slots valid bal
  refine ⟨hist,b,f,v,book,rec,path,law,exactUse,?_⟩
  intro i used
  obtain ⟨off,_,read,_⟩ := spentRead law.1 r pre slots valid bal used
  obtain ⟨_,_,cell⟩ := (safe.1 j).2 i read
  have absent := ((exactUse i).mp used).2.2
  let blocks := fun t => (ps t).blocks
  have step : Rule (blocks j) (C j) d := by simpa [blocks,prog] using r
  obtain ⟨u,go,post,domain⟩ := one (code := blocks) (p := 0) (j := j) safe step
    (fun mk => by simp [off] at mk)
  have mem : Has u (R j i) := by rw [domain]; exact .inr ⟨_,cell⟩
  refine ⟨erase u (R j i),?_,(returnIff post mem).mpr absent,by simp [Has,erased]⟩
  obtain ⟨_,loc⟩ := mem
  have drop : advance blocks (machine R (set C j d) u) (.drop (R j i)) =
      some (machine R (set C j d) (erase u (R j i))) := by
    simp [advance,machine,loc,guard]
  unfold execute at ran ⊢
  rw [List.foldlM_append,ran]
  change (advance blocks (machine R C s) (.next j 0)).bind _ = _
  rw [go]
  simp [List.foldlM,← show blocks = (fun l => (ps l).blocks) from rfl,drop]

section Substitution
open Schedule
open SharedHeap (entry readSet)
variable {D : Fams} {b : Book} {g : Ctx} {σ : UK3.Sub} {r : Rho}
  {js : List Job} {jobs : I → List Job} {starts : I → Blocks} {ids : List I}
  {ρ : Map}

-- The three possible sources of a read at a continuation boundary.
-- Each lane can have its own substitution, split, caller and physical map.
omit [DecidableEq I] in
theorem pendingIff {books : I → Book} {ctx : I → Ctx} {sub : I → UK3.Sub} {env : I → Rho}
    {done todo : I → List Job} {out caller : I → Stack}
    (order : ∀ j, (jobs j).Perm (done j ++ todo j))
    (all : ∀ j, ∀ task ∈ jobs j, Good (Param.flat D.sig) (ctx j) task)
    (stock : ∀ j, Stock D.sig (books j) (ctx j) (sub j) (env j) (bill (jobs j)) (readSet (jobs j)))
    (stacks : ∀ j, (C j).stack = Lifetime.inputs (readSet (todo j))
      (burn (readSet (done j)) (env j)) ++ (out j ++ caller j)) :
    Absent R C p ↔ ∀ j,
      (∀ k i, Lifetime.Via (C j).history (books j) (sub j) (burn (readSet (done j)) (env j))
        (readSet (todo j)) k i → R j i ≠ p) ∧
      (∀ i, Flow.ReadsAt (C j).history (out j) i → R j i ≠ p) ∧
      (∀ i, Flow.ReadsAt (C j).history (caller j) i → R j i ≠ p) :=
  forall_congr' fun j => Fused.Owned.pendingRoots (fun i => R j i ≠ p)
    (order j) (all j) (stock j) (stacks j)

-- For a shared input, quantify over the original substitution only.
-- No inverse layout or injectivity is assumed, even for aliased inputs.
omit [DecidableEq I] in
theorem groupIff
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (stock : Stock D.sig b g σ r (bill js) (readSet js))
    (cover : ∀ j, j ∈ ids) (perm : js.Perm (ids.flatMap jobs))
    (src : ∀ j, C j = entry a r (jobs j) (starts j))
    (common : ∀ j i, Visible (C j) i → R j i = ρ i) :
    Absent R C p ↔ ∀ k i, Lifetime.Via a b σ r (readSet js) k i → ρ i ≠ p := by
  have via (i) : (∃ j, Visible (C j) i) ↔ ∃ k, Lifetime.Via a b σ r (readSet js) k i := by
    simp only [src]
    exact ContextPlace.groupRoots all stock cover perm starts
  constructor
  · intro no k i path
    obtain ⟨j,seen⟩ := (via i).mpr ⟨k,path⟩
    rw [← common j i seen]
    exact no j i seen
  · intro no j i seen
    obtain ⟨k,path⟩ := (via i).mp ⟨j,seen⟩
    rw [common j i seen]
    exact no k i path

-- Only the substitution components capable of reaching p need zero usage.
-- The statement is one-way: a many-weight can overapproximate actual reads.
omit [DecidableEq I] in
theorem zeroUse
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (stock : Stock D.sig b g σ r (bill js) (readSet js))
    (cover : ∀ j, j ∈ ids) (perm : js.Perm (ids.flatMap jobs))
    (src : ∀ j, C j = entry a r (jobs j) (starts j))
    (common : ∀ j i, Visible (C j) i → R j i = ρ i)
    (zero : ∀ k i, Lifetime.Through a b (r[k]?.join) (σ k) i →
      ρ i = p → (bill js k).get 1 = 0) : Absent R C p := by
  apply (groupIff all stock cover perm src common).mpr
  rintro k i ⟨read,y,slot,pt,path⟩ eq
  have unused := zero k i ⟨y,by simp [slot],pt,path⟩ eq
  exact Bool.false_ne_true (((assemble all).tracks k).1 unused |>.symm.trans read)
end Substitution

-- With a common input the same logical id may occur in several lanes.
-- Use the split from SharedHeap.typed (preserved by stays), not global
-- injectivity between lanes. Only distinct visible logical ids must differ.
theorem separatedSpend {base : Store} {claims : I → List Nat}
    {sh share f past}
    (safe : Safe R C s) (same : Distinct (fun _ => id) R C)
    (sep : SharedHeap.Separated base.next sh claims C) (low : i < base.next)
    (agree : sh i → share i)
    (law : Law share a f) (r : Rule (code j) (C j) d) (pre : d.history <+: a)
    (slots : SlotsOK share (C j).stack) (ok : Arena.Valid (C j))
    (bal : Balance share f (C j) past) (used : i ∈ spend share f (C j)) :
    Absent R (set C j d) (R j i) := by
  obtain ⟨off,priv,read,dead⟩ := spentRead law r pre slots ok bal used
  refine (afterRead safe r off rfl ?_).mpr dead
  intro k l seen eq
  have e : l = i := same k l j i seen read eq
  subst l
  exact ⟨Classical.byContradiction fun ne =>
    priv (agree (SharedHeap.overlap (base := base) sep ne low seen read)),rfl⟩

#print axioms checkedSpend
#print axioms separatedSpend
#print axioms pendingIff
#print axioms groupIff
#print axioms zeroUse
end PhysicalSub
