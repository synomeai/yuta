import Live

/-! Execute the ownership transfer of the erased instructions.
Only addresses actually copied (or exposed by a shared box) need a bit.
All multiplicities in this file are proof terms, never machine state. -/
namespace Arena.Transfer
open Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live

variable {a : History} {c d e : Config} {s t : Store} {p : Program} {bs : Blocks}
  {i j n : Nat} {x : Row} {xs : List Slot} {share : Nat → Prop} {w : World}

-- An optional shell is surrendered. Its fields transfer to the caller,
-- or are borrowed if that shell is shared. A copy only borrows.
abbrev Action := Option Nat × List Value

def take : Value → Action
  | .ptr i => (some i,[])
  | _ => (none,[])

def action (code : List Op) (stack : List Slot) (s : Store) : Action :=
  match code,stack with
  | .load n :: _,xs =>
    match xs[n]? with
    | some x => if x.mode == reuse then (none,[x.val]) else (none,[])
    | none => (none,[])
  | .drop n :: _,xs => (xs[n]?.map fun x => take x.val).getD (none,[])
  | .app :: _,⟨_,.ptr i⟩::_ | .split .. :: _,⟨_,.ptr i⟩::_ | .elim .. :: _,⟨_,.ptr i⟩::_ =>
    (some i,((Pop.get s.rows i).map fun x => vals x.2).getD [])
  | _,_ => (none,[])

abbrev Bits := List Nat
def mark (v : Value) (b : Bits) : Bits :=
  match v with
  | .ptr i => b.insert i
  | _ => b

def applyAction (u : Action) (s : Store) (b : Bits) : Store × Bits :=
  match u.1 with
  | some i => if i ∈ b then (s,u.2.foldr mark b) else (Live.release s i,b)
  | none => (s,u.2.foldr mark b)

-- Ghost accounting of immediate occurrences, not transitive paths.
abbrev Rows := List (Nat × Row)
noncomputable def edges (i : Nat) : Rows → Nat
  | [] => 0
  | (_,x)::rs => (vals x.2).count (.ptr i) + edges i rs

noncomputable def weight (i : Nat) (xs : List Slot) (s : Store) :=
  (vals xs).count (.ptr i) + edges i s.rows

noncomputable def budget (s : Store) (i : Nat) := if i < s.next then 1 else 0

def Unique (b : Bits) (xs : List Slot) (s : Store) :=
  ∀ i, (Has s i ∧ i ∉ b) ∨ s.next ≤ i → weight i xs s ≤ budget s i

theorem markIff {b : Bits} {vs : List Value} :
    i ∈ vs.foldr mark b ↔ i ∈ b ∨ Value.ptr i ∈ vs := by
  induction vs with
  | nil => simp
  | cons v vs ih => cases v <;> simp [mark,ih] <;> grind

theorem unlink {rs : Rows} (hit : Pop.get rs i = some x) (j : Nat) :
    edges j rs = (vals x.2).count (.ptr j) + edges j (Live.remove i rs) := by
  induction rs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨k,z⟩ := y
    by_cases eq : i = k
    · subst k; simp [Pop.get] at hit; subst z; simp [edges,Live.remove]
    · simp [Pop.get,Ne.symm eq] at hit
      simp [edges,Live.remove,eq,ih hit,Nat.add_left_comm]

theorem fieldLe {rs : Rows} (hit : Pop.get rs i = some x) (j : Nat) :
    (vals x.2).count (.ptr j) ≤ edges j rs := by rw [unlink hit]; omega

variable {b : Bits} {u : Action}

-- Every new direct edge either came from the surrendered row, or is a
-- copy authorised by SlotsOK. The latter and Grant protect private boxes.
structure Effect (share : Nat → Prop) (b : Bits) (xs : List Slot) (s : Store) (u : Action) : Prop where
  bound : ∀ j, (Has s j ∧ j ∉ b) ∨ s.next ≤ j →
    weight j xs s + (if u.1 = some j then 1 else 0) ≤ budget s j + u.2.count (.ptr j)
  origin : ∀ i, u.1 = some i → ∃ x, Pop.get s.rows i = some x ∧
    (∀ j, u.2.count (.ptr j) ≤ (vals x.2).count (.ptr j)) ∧ Value.ptr i ∉ u.2
  grant : (∀ i, u.1 = some i → share i) → ∀ j, Value.ptr j ∈ u.2 → share j
  low : ∀ j, Value.ptr j ∈ u.2 → j < s.next

theorem unchanged (h : Unique b xs s) : Effect share b xs s (none,[]) :=
  ⟨by simpa [Unique] using h,by simp,by simp,by simp⟩

theorem transfer {ys : List Slot} (h : Unique b xs s)
    (eq : ∀ j, (vals ys).count (.ptr j) = (vals xs).count (.ptr j)) :
    Effect share b ys s (none,[]) :=
  unchanged (fun j hj => by simpa only [weight,eq] using h j hj)

theorem effect {ys : List Slot} {fs : List Slot} {k : Kind}
    (h : Unique b xs s) (hit : Pop.get s.rows i = some (k,fs))
    (lt : i < s.next) (low : Below fs i)
    (gr : share i → ∀ j, Value.ptr j ∈ vals fs → share j)
    (eq : ∀ j, (vals ys).count (.ptr j) + (if i = j then 1 else 0) =
      (vals xs).count (.ptr j) + (vals fs).count (.ptr j)) :
    Effect share b ys s (some i,vals fs) := by
  refine ⟨fun j hj => ?_,fun j e => ?_,fun sh => gr (sh i rfl),
    fun j m => Nat.lt_trans (low j m) lt⟩
  · have z := h j hj
    simp only [weight,Option.some.injEq] at z ⊢
    have := eq j
    omega
  · cases e; exact ⟨_,hit,fun _ => Nat.le_refl _,fun m => Nat.lt_irrefl i (low i m)⟩

theorem onDrop {ys : List Slot} {v : Value} (h : Unique b xs s)
    (cov : Sound c s) (mem : v ∈ vals c.stack)
    (eq : ∀ j, (vals xs).count (.ptr j) =
      (vals ys).count (.ptr j) + (if v = .ptr j then 1 else 0)) :
    Effect share b ys s (take v) := by
  cases v with
  | unit | moved => apply transfer h; intro j; simpa using (eq j).symm
  | ptr i =>
    obtain ⟨x,z,_⟩ := (exactGuard cov).lookup i (.root mem)
    refine ⟨fun j hj => ?_,fun j e => ?_,by simp [take],by simp [take]⟩
    · have := h j hj
      simp [take,weight,eq] at this ⊢
      omega
    · simp [take] at e; subst j; exact ⟨x,z,fun _ => Nat.zero_le _,by simp [take]⟩

theorem onPush {args tail fs : List Slot} {k : Kind}
    (h : Unique b (args ++ tail) s) (eq : vals fs = vals args) :
    Unique b (⟨linear,.ptr s.next⟩::tail) (push s (k,fs)) := by
  intro j hj
  have prev : (Has s j ∧ j ∉ b) ∨ s.next ≤ j := by
    by_cases lt : j < s.next
    · left
      simp [Has,push,Pop.get,Nat.ne_of_gt lt] at hj
      simpa [Has] using hj.resolve_right (by omega)
    · exact Or.inr (by omega)
  have z := h j prev
  simp [weight,vals,edges,push,budget,show fs.map Slot.val = args.map Slot.val from eq,
    List.count_cons] at z ⊢
  grind

theorem onCopy {ys : List Slot} {v : Value} (h : Unique b xs s)
    (allowed : Allows share reuse v) (bound : ∀ j, v = .ptr j → j < s.next)
    (eq : vals ys = v :: vals xs) : Effect share b ys s (none,[v]) := by
  refine ⟨fun j hj => ?_,by simp,?_,?_⟩
  · have := h j hj
    simp only [weight,eq,List.count_cons] at this ⊢
    simp only [reduceCtorEq,ite_false]
    omega
  · intro _ j m; exact allowed rfl j (List.mem_singleton.mp m).symm
  · intro j m; exact bound j (List.mem_singleton.mp m).symm

open scoped CommonStep.Machine.Rules in
theorem project (rec : Records share p w a) (r : Rule p.blocks c d)
    (pre : d.history <+: a) (valid : Valid c) (slots : SlotsOK share c.stack)
    (cov : Sound c s) (h : Unique b c.stack s)
    (change : t = s ∨ ∃ x, t = push s x)
    (go : dispatch sparse p.blocks (Pop.frame s c) = some (Pop.frame t d)) (post : Sound d t) :
    Effect share b d.stack t (action c.code c.stack t) := by
  have same : c.history = d.history → t = s := by
    intro eq
    rcases change with z | ⟨x,rfl⟩
    · exact z
    · have z := (exactGuard cov).size
      have q := (exactGuard post).size
      simp [push,← eq, z] at q
  have size := (exactGuard cov).size
  cases r with
  | @new op kind ms args hist tail ops buildR len _ =>
    dsimp only at size h
    have next := onPush (fs := paint (ms.filter YutaUsage.Grant.live) args) (k := kind)
      h (paint_vals len)
    rw [size] at next
    cases buildR <;>
      simp [dispatch,Pop.frame,sparse,build,← len,paint_append len,size] at go
    all_goals subst t; exact unchanged next
  | @openBox hist i k fs op xs ys body ops hit use =>
    have tEq := same rfl
    subst t
    obtain ⟨x,get,eq,_⟩ := (exactGuard cov).lookup i (.root (List.mem_cons_self ..))
    cases Option.some.inj (eq.symm.trans hit)
    have gr : share i → ∀ j, Value.ptr j ∈ vals fs → share j := by
      obtain ⟨o,_,_,z,g⟩ := rec _ _ _ (Flow.atPrefix pre hit)
      rw [z]
      intro sh j m
      obtain ⟨y,mem,ptr⟩ := List.mem_map.mp m
      exact g _ mem sh _ ptr
    have ef := effect (ys := ys) h get ((exactGuard cov).sorted.bound get)
      (valid.1 _ _ _ hit) gr
    cases use <;> simp only [action,get,Option.map_some,Option.getD_some] <;> apply ef
    all_goals intro j; simp [vals,List.count_cons]; omega
  | @copy hist pr tail ops v =>
    have eq := same rfl; subst t
    simp only [action,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_cons_zero,beq_self_eq_true,ite_true]
    apply onCopy h (slots ⟨reuse,v⟩ (by simp)) _ rfl
    intro j ptr; rw [size]; apply valid.2; simp [vals]; grind
  | drop =>
    have eq := same rfl; subst t
    simp only [action,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_cons_zero,Option.map_some,Option.getD_some]
    apply onDrop h cov (by simp [vals])
    intro j; simp [vals,List.count_cons]; omega
  | move =>
    have eq := same rfl; subst t
    simp [action,linear,reuse]
    apply transfer h
    intro j; cases ‹Value› <;> simp [vals,List.count_cons,tomb] <;> omega
  | _ =>
    have eq := same rfl; subst t
    apply transfer h
    intro j; simp [vals,List.count_cons] <;> omega

def Allowed (share : Nat → Prop) (b : Bits) := ∀ i ∈ b, share i

theorem noRead (cov : Sound d s) (z : weight i d.stack s = 0) : ¬Visible d i := by
  have g := exactGuard cov
  intro read
  obtain ⟨a,stack,ops⟩ := d
  unfold weight at z
  simp only [Visible] at read
  cases read with
  | root m =>
    have := List.count_pos_iff.mpr m
    dsimp only at z
    omega
  | field path hit m =>
    obtain ⟨x,get,e,_⟩ := g.lookup _ path
    cases Option.some.inj (e.symm.trans hit)
    have h := fieldLe get i
    have := List.count_pos_iff.mpr m
    dsimp only at h
    omega

theorem borrow (ef : Effect share b d.stack s u)
    (auth : Allowed share b) (sh : ∀ i, u.1 = some i → share i) :
    Unique (u.2.foldr mark b) d.stack s ∧ Allowed share (u.2.foldr mark b) := by
  constructor
  · intro j hj
    have no : Value.ptr j ∉ u.2 := by
      intro m
      rcases hj with ⟨_,z⟩|lt
      · exact z (markIff.mpr (.inr m))
      · exact (Nat.not_lt.mpr lt) (ef.low j m)
    have prev := ef.bound j (hj.imp_left fun h => ⟨h.1,fun m => h.2 (markIff.mpr (.inl m))⟩)
    rw [List.count_eq_zero_of_not_mem no] at prev
    omega
  · intro j m
    exact (markIff.mp m).elim (auth _) (ef.grant sh _)

theorem retire (ef : Effect share b d.stack s u)
    (cov : Sound d s) (target : u.1 = some i) (free : i ∉ b) :
    Sound d (Live.release s i) ∧ Unique b d.stack (Live.release s i) ∧
      ∀ j, Has (Live.release s i) j ↔ j ≠ i ∧ Has s j := by
  have ord := (exactGuard cov).sorted
  obtain ⟨x,get,le,no⟩ := ef.origin _ target
  have empty : weight i d.stack s = 0 := by
    have z := ef.bound i (.inl ⟨⟨x,get⟩,free⟩)
    simp [target,List.count_eq_zero_of_not_mem no,budget,ord.bound get] at z
    exact z
  refine ⟨(releaseIff cov).mpr (noRead cov empty),?_,fun _ => hasAfter ord⟩
  intro j hj
  have z := ef.bound j (hj.imp_left fun h => ⟨((hasAfter ord).mp h.1).2,h.2⟩)
  unfold weight at z
  rw [unlink get] at z
  have h := le j
  change (vals d.stack).count (.ptr j) + edges j (Live.remove i s.rows) ≤ budget s j
  omega

theorem safe (ef : Effect share b d.stack s u) (auth : Allowed share b)
    (cov : Sound d s) (own : OwnedStore s) :
    let q := applyAction u s b
    Sound d q.1 ∧ OwnedStore q.1 ∧ Unique q.2 d.stack q.1 ∧ Allowed share q.2 := by
  unfold applyAction
  split
  · rename_i i eq
    split
    · rename_i m
      exact ⟨cov,own,borrow ef auth (fun j z => by rw [eq] at z; cases z; exact auth i m)⟩
    · rename_i no
      obtain ⟨sound,h,sub⟩ := retire ef cov eq no
      exact ⟨sound,returnRegion own (fun j k => ((sub j).mp k).2),h,auth⟩
  · rename_i eq
    exact ⟨cov,own,borrow ef auth (by simp [eq])⟩

-- Region returns only need to discard metadata at the same boundary.
-- Inspect at most the first two list constructors. A singleton region
-- may have lost older rows as well as the newest prefix.
def within (rows : Rows) (limit i : Nat) : Bool :=
  match rows with
  | [] => false
  | [(k,_)] => i == k
  | _ => decide (i < limit)

theorem withinOk {rows : Rows} (ord : Sorted n rows) (hit : Pop.get rows i = some x) :
    within rows n i = true := by
  have lt := ord.bound hit
  unfold within
  split
  · contradiction
  · simp [Pop.get] at hit; grind
  · simp [lt]

def trim (b : Bits) (s : Store) (xs : List Slot) : Bits :=
  match xs with
  | [] => []
  | [x] => b.filter (within s.rows (limit x.val))
  | _ => b

theorem popLe (rs : Rows) (k i : Nat) : edges i (pop k rs) ≤ edges i rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons a rs ih =>
    obtain ⟨j,x⟩ := a
    rw [pop]
    split
    · exact Nat.le_refl _
    · rw [edges]; omega

theorem returned (h : Unique b xs s) (auth : Allowed share b) (ord : Sorted s.next s.rows) :
    let t := reclaim s xs
    Unique (trim b t xs) xs t ∧ Allowed share (trim b t xs) := by
  cases xs with
  | nil => exact ⟨by simp [Unique,weight,edges,vals,reclaim],by simp [Allowed,trim]⟩
  | cons x xs =>
    cases xs with
    | cons => exact ⟨h,auth⟩
    | nil =>
      let t := reclaim s [x]
      have facts : t.next = s.next ∧ ∀ j, edges j t.rows ≤ edges j s.rows := by
        unfold t reclaim leaf
        split
        · split
          · exact ⟨rfl,by simp [edges,vals]⟩
          · exact ⟨rfl,popLe _ _⟩
        · exact ⟨rfl,popLe _ _⟩
      refine ⟨fun j hj => ?_,fun i m => auth i (List.mem_filter.mp m).1⟩
      have old : Has s j ∧ j ∉ b ∨ s.next ≤ j := by
        rcases hj with ⟨mem,no⟩|le
        · refine .inl ⟨Owner.subset ord _ _ mem,fun m => no (List.mem_filter.mpr ⟨m,?_⟩)⟩
          obtain ⟨_,hit⟩ := mem
          have cap := leafSorted (s := ⟨s.next,pop (limit x.val) s.rows⟩) (ord.cut (limit x.val)) x.val
          exact withinOk cap hit
        · exact .inr (facts.1 ▸ le)
      have z := h j old
      change weight j [x] t ≤ budget t j
      simp only [weight,budget,facts.1] at z ⊢
      exact Nat.le_trans (Nat.add_le_add_left (facts.2 j) _) z

abbrev State := Store × Bits

def step (bs : Blocks) (f : Arena.Frame State) : Option (Arena.Frame State) := do
  let g ← dispatch sparse bs ⟨f.store.1,f.stack,f.code⟩
  let (s,b) := applyAction (action f.code f.stack g.store) g.store f.store.2
  let t := reclaim s g.stack
  return ⟨(t,trim b t g.stack),g.stack,g.code⟩

def loop (bs : Blocks) (f : Arena.Frame State) : Nat → Option (Arena.Frame State)
  | 0 => some f
  | n+1 => if f.code.isEmpty then some f else do loop bs (← step bs f) n

def evaluate (p : Program) (n : Nat) : Option (Store × Value) := do
  let ⟨(s,_),[x],[]⟩ ← loop p.blocks ⟨(⟨0,[]⟩,[]),[],p.entry⟩ n | none
  return (reclaim s [x],x.val)

def atState (s : Store) (b : Bits) (c : Config) : Arena.Frame State := ⟨(s,b),c.stack,c.code⟩

-- The unrestricted Rule.drop permits an arbitrary value at .index.
-- From the actual empty entry every such slot is a tombstone.
def Clean (xs : List Slot) := ∀ i, Slot.mk .index (.ptr i) ∉ xs
def CleanAt (c : Config) := Clean c.stack ∧ ∀ (i : Nat) (k : Kind) fs, c.history[i]? = some (k,fs) → Clean fs

@[simp] theorem cleanCons {m v} :
    Clean (⟨m,v⟩::xs) ↔ (m = .index → ∀ i, v ≠ .ptr i) ∧ Clean xs := by
  simp [Clean,not_or,forall_and]; grind

@[simp] theorem cleanAppend {ys} :
    Clean (xs ++ ys) ↔ Clean xs ∧ Clean ys := by simp [Clean,not_or,forall_and]

theorem painted {ms : List YutaUsage.Grant} :
    Clean (paint (ms.filter YutaUsage.Grant.live) xs) := by
  induction ms generalizing xs with
  | nil => simp [paint,Clean]
  | cons m ms ih =>
    rw [List.filter_cons]
    split
    · rename_i live
      have ne : m ≠ .index := by intro eq; subst m; contradiction
      cases xs with
      | nil => simp [paint,Clean]
      | cons x xs => exact cleanCons.mpr ⟨fun eq => (ne eq).elim,ih⟩
    · exact ih

theorem cleanStep (r : Rule bs c d) (h : CleanAt c) : CleanAt d := by
  obtain ⟨st,rows⟩ := h
  cases r with
  | @new op k ms args hist tail ops _ _ _ =>
    refine ⟨cleanCons.mpr ⟨by simp [linear],(cleanAppend.mp st).2⟩,?_⟩
    intro i l fs hit
    dsimp only at hit
    by_cases lt : i < hist.length
    · rw [List.getElem?_append_left lt] at hit
      exact rows _ _ _ hit
    · rw [List.getElem?_append_right (by omega)] at hit
      generalize i - hist.length = n at hit
      cases n <;> simp at hit
      exact hit.2 ▸ painted
  | openBox hit use =>
    have ok := rows _ _ _ hit
    cases use <;> refine ⟨?_,rows⟩ <;> simp [linear] at st ⊢ <;> grind [YutaUsage.Grant.live]
  | move =>
    refine ⟨?_,rows⟩
    cases ‹Value› <;> simp [linear,tomb] at st ⊢ <;> grind
  | swap => exact ⟨fun i m => st i (by simp at m ⊢; grind),rows⟩
  | _ => refine ⟨?_,rows⟩ <;> simp [linear,reuse] at st ⊢ <;> grind [YutaUsage.Grant.live]

open Arena.Flow
variable {f : Nat → List Nat}

theorem dropEmpty {m v} (h : m = reuse ∨ m = .index)
    (clean : Clean c.stack) (slots : SlotsOK share c.stack) (law : Law share a f)
    (mem : Slot.mk m v ∈ c.stack) :
    part f v = [] ∧ ∀ i, (take v).1 = some i → share i := by
  cases v with
  | ptr j =>
    rcases h with rfl|rfl
    · have yes := slots _ mem rfl j rfl
      exact ⟨law.shared j yes,by simp [take]; exact yes⟩
    · exact (clean j mem).elim
  | _ => simp [part,take]

theorem erasure (r : Rule bs c d) (clean : Clean c.stack)
    (slots : SlotsOK share c.stack) (law : Law share a f) (s : Store) :
    i ∈ spend share f c ↔ ¬ share i ∧ (action c.code c.stack s).1 = some i := by
  cases r with
  | @drop m hist pr tail ops v h =>
    have mem : Slot.mk m v ∈ pr ++ Slot.mk m v :: tail := by simp
    obtain ⟨z,q⟩ := dropEmpty h clean slots law mem
    simp [spend,action,z]
    exact fun no hit => no (q i hit)
  | new build _ _ => cases build <;> simp [spend,action]
  | openBox hit use =>
    cases use <;> simp [spend,action,token] <;> grind
  | _ => simp [spend,action,linear,reuse]

theorem removedIff (ord : Sorted s.next s.rows) :
    Has s i ∧ ¬ Has (applyAction u s b).1 i ↔ Has s i ∧ u.1 = some i ∧ i ∉ b := by
  unfold applyAction
  split
  · split
    · simp; grind
    · simp [hasAfter ord]; grind
  · simp; grind

-- The private part of the physical return is exactly the logical spend.
-- This is before independent, whole-region reclamation.
theorem exactSpend (clean : CleanAt c) (r : Rule bs c d)
    (slots : SlotsOK share c.stack) (law : Law share a f) (auth : Allowed share b)
    (cov : Sound d s) (ef : Effect share b d.stack s (action c.code c.stack s)) :
    let u := action c.code c.stack s
    i ∈ spend share f c ↔ ¬share i ∧ Has s i ∧ ¬Has (applyAction u s b).1 i := by
  dsimp only
  rw [erasure r clean.1 slots law s,removedIff (exactGuard cov).sorted]
  constructor
  · rintro ⟨priv,eq⟩
    obtain ⟨_,hit,_⟩ := ef.origin _ eq
    exact ⟨priv,⟨_,hit⟩,eq,fun m => priv (auth _ m)⟩
  · exact fun h => ⟨h.1,h.2.2.1⟩

-- A certificate for the actual steps, including the intermediate store
-- after dispatch and before the independent bulk return.
inductive Exact (share : Nat → Prop) (f : Nat → List Nat) (bs : Blocks) :
    Config → Store → Bits → Config → Store → Prop where
  | done {c : Config} {s : Store} {b : Bits} : Exact share f bs c s b c s
  | next {c d e : Config} {s t mid last : Store} {b marks : Bits} :
      Rule bs c d →
      dispatch sparse bs (Pop.frame s c) = some (Pop.frame mid d) →
      (∀ i, i ∈ spend share f c ↔ ¬share i ∧ Has mid i ∧
        ¬Has (applyAction (action c.code c.stack mid) mid b).1 i) →
      step bs (atState s b c) = some (atState t marks d) →
      Exact share f bs d t marks e last →
      Exact share f bs c s b e last

theorem complete (rec : Records share p w e.history) (q : Path share p.blocks c e)
    (slots : SlotsOK share c.stack) (ok : Valid c) (cov : Sound c s) (owned : OwnedStore s)
    (law : Law share e.history f) (clean : CleanAt c)
    (h : Unique b c.stack s) (auth : Allowed share b) (stop : e.code = []) :
    ∃ n t marks, Sound e t ∧ OwnedStore t ∧ Exact share f p.blocks c s b e t ∧ ∀ m ≥ n,
      loop p.blocks (atState s b c) m = some (atState t marks e) := by
  induction q generalizing s b with
  | nil =>
    refine ⟨0,s,b,cov,owned,.done,fun m _ => ?_⟩
    cases m <;> simp [loop,atState,stop]
  | @cons c d e r valid rest ih =>
    obtain ⟨t,change,g,post⟩ := Live.advance r cov
    have ef := project rec r rest.grows ok slots cov h change g post
    have good := preserve r ok
    have nextOwn := owned.advance (exactGuard cov).sorted change
    let u := applyAction (action c.code c.stack t) t b
    obtain ⟨kept,o,uniq,allowed⟩ := safe ef auth post nextOwn
    have ord := (exactGuard kept).sorted
    obtain ⟨ready,legal⟩ := returned uniq allowed ord
    obtain ⟨n,v,marks,q,own,audit,run⟩ := ih rec valid good (reclaimSafe kept good)
      (returnRegion o (Owner.subset ord _)) law (cleanStep r clean) ready legal stop
    have more : c.code.isEmpty = false := by cases r <;> rfl
    let l := reclaim u.1 d.stack
    have z : step p.blocks (atState s b c) = some (atState l (trim u.2 l d.stack) d) := by
      unfold Pop.frame at g
      simp [step,atState,g]; exact ⟨rfl,rfl⟩
    have cert := Exact.next r g (fun _ => exactSpend clean r slots law auth post ef) z audit
    refine ⟨n+1,v,marks,q,own,cert,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      rw [loop,show (atState s b c).code.isEmpty = false from more]
      exact (by simpa [z] using run m (by omega))

theorem stable {p n x} (hit : evaluate p n = some x) (k : Nat) :
    evaluate p (n+k) = some x := by
  have extend {f g : Arena.Frame State} (z : loop p.blocks f n = some g)
      (done : g.code = []) : loop p.blocks f (n+k) = some g := by
    exact Pop.extendFuel (loop p.blocks) (step p.blocks) (fun x => x.code)
      (fun _ => rfl) (fun _ _ => rfl) z done k
  unfold evaluate at *
  cases e : loop p.blocks ⟨(⟨0,[]⟩,[]),[],p.entry⟩ n with
  | none => simp [e] at hit
  | some g =>
    obtain ⟨⟨s,b⟩,xs,ops⟩ := g
    cases ops with
    | nil => rw [extend e rfl]; rw [e] at hit; exact hit
    | cons => simp [e] at hit

def Certificate (sig : Param.Sig) (p : Program) (v : Value) (s : Store) :=
  ∃ w terms ty a f t,
    TypedWorld sig w terms ty ∧ Records (shareAt sig ty) p w a ∧
    Law (shareAt sig ty) a f ∧
    Exact (shareAt sig ty) f p.blocks (start p) ⟨0,[]⟩ [] ⟨a,[⟨linear,v⟩],[]⟩ t ∧
    s = reclaim t [⟨linear,v⟩]

def Correct (d : Surface.Kernel) (t : UK2.Expr) (r : Tree) : Prop :=
    let p := r.lower.program
    ∃ s v w nf,
      (∃ n, ∀ m ≥ n, evaluate p m = some (s,v)) ∧
      Sorted (limit v) s.rows ∧ OwnedStore s ∧
      ResultOf d.fams.sig p s v w ∧ Certificate d.fams.sig p v s ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf)

theorem checked {d t ty r} (gen : Prepared d t ty r) : Correct d t r := by
  obtain ⟨a,v,w,nf,_,_,_,base,red,last,comp,tr,world,terms,τ,typed,rec,path⟩ := Arena.checkedFrom gen
  let init : Store := ⟨0,[]⟩
  have initOk : Sound (start r.lower.program) init :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Holds,start,vals]⟩
  have valid : Valid (start r.lower.program) := by simp [Valid,start,Ordered,Below,vals]
  have own : OwnedStore init := Pop.OwnedStore.empty
  have fin := invariant tr valid
  obtain ⟨f,law⟩ := derive fin.1 rec
  obtain ⟨n,s,b,cov,o,audit,done⟩ := complete (b := []) rec path (by simp [SlotsOK,start]) valid initOk own law
    (by simp [CleanAt,Clean,start])
    (by simp [Unique,start,weight,vals,edges,init]) (by simp [Allowed]) rfl
  have ord := (exactGuard cov).sorted
  have cap := leafSorted (s := ⟨s.next,pop (limit v) s.rows⟩) (ord.cut (limit v)) v
  refine ⟨reclaim s [⟨linear,v⟩],v,w,nf,⟨n,?_⟩,cap,returnRegion o (Owner.subset ord _),
    ⟨a,reclaimSafe cov fin,base⟩,⟨world,terms,τ,a,f,s,typed,rec,law,audit,rfl⟩,red,last,comp⟩
  intro m ge
  unfold evaluate
  have eq := done m ge
  simp only [atState,init,start] at eq
  rw [eq]
  rfl

def execute (d : Surface.Kernel) (t ty : UK2.Expr) (n : Nat) (passes := 1) :
    Option (Store × Value) := do
  let r ← Residual.compile d t ty passes
  evaluate r.lower.program n

theorem success {d t ty n passes s v} (hit : Transfer.execute d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Residual.compile d t ty passes = some r ∧
      ResultOf d.fams.sig r.lower.program s v w ∧ Certificate d.fams.sig r.lower.program v s ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) := by
  unfold Transfer.execute at hit
  cases g : Residual.compile d t ty passes with
  | none => simp [g] at hit
  | some r =>
    simp only [g] at hit
    obtain ⟨_,_,w,nf,⟨k,done⟩,_,own,rep,cert,red,last,norm⟩ := Transfer.checked (Residual.prepared g)
    have eq := Transfer.stable hit k
    rw [done (n+k) (by omega)] at eq
    cases eq
    exact ⟨own,r,w,nf,rfl,rep,cert,red,last,norm⟩

theorem terminates (d : Surface.Kernel) (t ty : UK2.Expr) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, Transfer.execute d t ty m passes = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts t ty = true := by
  rw [← Generate.accepted,← Residual.accepted d t ty passes]
  unfold Transfer.execute
  cases g : Residual.compile d t ty passes with
  | none =>
    constructor
    · rintro ⟨s,v,n,all⟩
      exact (by simpa using all n (Nat.le_refl _))
    · intro h; contradiction
  | some r =>
    obtain ⟨s,v,_,_,⟨n,done⟩,_⟩ := Transfer.checked (Residual.prepared g)
    exact ⟨fun _ => rfl,fun _ => ⟨s,v,n,done⟩⟩

#print axioms terminates

#print axioms exactSpend
#print axioms project
#print axioms safe
#print axioms success
end Arena.Transfer
