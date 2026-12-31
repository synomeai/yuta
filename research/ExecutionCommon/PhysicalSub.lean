import ContextPlace

/-! A single unsorted store. A placement is the variable-to-variable
fragment of simultaneous substitution. Logical histories are proof-only. -/
namespace PhysicalSub
open UK2 UK3 Yuta.Memory Yuta.Memory.Model Arena Arena.Pop
open Arena.Live (Visible Holds)
open ContextPlace (atAddr)

abbrev Map := Nat → Nat
def rename (ρ : Map) : UK3.Sub := Expr.var ∘ ρ

theorem compose (ρ : Map) (σ : UK3.Sub) (t : Expr) :
    UK3.run σ (UK3.run (rename ρ) t) = UK3.run (σ ∘ ρ) t := by
  rw [UK3.runRun]
  have eq : UK3.run σ ∘ rename ρ = σ ∘ ρ := by funext; simp [rename]
  rw [eq]

theorem binder (ρ : Map) :
    UK3.up (rename ρ) = rename (fun i => Nat.casesOn i 0 (fun j => ρ j + 1)) := by
  funext i
  cases i
  · rfl
  · simp [UK3.up,rename,UK2.lift,UK2.mapVars]

def val (ρ : Map) : Value → Value
  | .ptr i => .ptr (ρ i)
  | .unit => .unit
  | .moved i => .moved (i.map ρ)

def slot (ρ : Map) (x : Slot) : Slot := ⟨x.mode,val ρ x.val⟩
def row (ρ : Map) (x : Arena.Row) : Arena.Row := (x.1,x.2.map (slot ρ))

theorem says {σ : UK3.Sub} {v t} (ρ : Map) :
    Says (σ ∘ ρ) v t ↔ Says σ (val ρ v) t := by
  constructor
  · intro h; cases h <;> constructor
  · intro h; cases v <;> simp only [val] at h <;> cases h <;> constructor

theorem saysRun (σ : UK3.Sub) (ρ : Map) (i : Nat) :
    Says σ (val ρ (.ptr i)) (UK3.run σ (UK3.run (rename ρ) (.var i))) := by
  rw [compose,UK3.runVar]
  exact (says ρ).mp .address

theorem val_comp (ρ τ : Map) (v : Value) :
    val τ (val ρ v) = val (τ ∘ ρ) v := by
  cases v <;> simp [val]

theorem row_comp (ρ τ : Map) (x : Arena.Row) :
    row τ (row ρ x) = row (τ ∘ ρ) x := by
  have eq : slot τ ∘ slot ρ = slot (τ ∘ ρ) := by funext; simp [slot,val_comp]
  simp [row,List.map_map,eq]

variable {ρ : Map} {s t : Store} {c d : Config} {bs : Blocks} {p i : Nat}

def Real (ρ : Map) (c : Config) (s : Store) :=
  ∀ i, Visible c i → ∃ x, c.history[i]? = some x ∧ Pop.get s.rows (ρ i) = some (row ρ x)

def enc (ρ : Map) (c : Config) (s : Store) : Arena.Frame Store :=
  ⟨s,c.stack.map (slot ρ),c.code⟩

def makes : Op → Bool
  | .pack .. | .closure .. | .intro .. => true
  | _ => false

def new (c : Config) := c.code.head?.any makes

def legal (ρ : Map) (c : Config) (s : Store) (p : Nat) :=
  new c = true → p = ρ c.history.length ∧ Pop.get s.rows p = none

def tick (p : Nat) (bs : Blocks) (x : Arena.Frame Store) : Option (Arena.Frame Store) := do
  if x.code.head?.any makes then guard (Pop.get x.store.rows p).isNone
  CommonStep.Machine.step (atAddr p) bs x

@[simp] theorem tomb_val (ρ : Map) (v : Value) : tomb (val ρ v) = val ρ (tomb v) := by
  cases v <;> rfl

theorem paint_map (ρ : Map) (ms : List YutaUsage.Grant) (xs : Stack) :
    paint ms (xs.map (slot ρ)) = (paint ms xs).map (slot ρ) := by
  induction ms generalizing xs with
  | nil => rfl
  | cons m ms ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons _) (ih xs)

open scoped CommonStep.Machine.Rules in
theorem noNew (r : Rule bs c d) (h : new c = false) (real : Real ρ c s) (p : Nat) :
    tick p bs (enc ρ c s) = some (enc ρ d s) := by
  cases r with
  | new b _ _ => cases b <;> contradiction
  | openBox hit use =>
    obtain ⟨x,eq,g⟩ := real _ (.root (List.mem_cons_self ..))
    cases Option.some.inj (eq.symm.trans hit)
    cases use <;> simp [tick,enc,makes,CommonStep.Machine.step_eq,Arena.dispatch,atAddr,
      slot,val,row, *]
  | move | copy | drop =>
    simp [tick,enc,makes,CommonStep.Machine.step_eq,Arena.dispatch,slot,
      linear,reuse,List.eraseIdx_append]
  | _ => rfl

abbrev insert := Arena.Pop.insertAt

open scoped CommonStep.Machine.Rules in
theorem allocation (r : Rule bs c d) (h : new c = true) (choice : legal ρ c s p) :
    ∃ x, d.history = c.history ++ [x] ∧
      tick p bs (enc ρ c s) = some (enc ρ d (insert s p (row ρ x))) := by
  obtain ⟨eq,empty⟩ := choice h
  subst p
  cases r with
  | new b len _ =>
    refine ⟨_,rfl,?_⟩
    cases b <;> simp [tick,makes,enc,empty,guard,CommonStep.Machine.step_eq,
      Arena.dispatch,Arena.build,atAddr,insert,row,← len,paint_map,
      paint_append (xs := List.map (slot ρ) _) (by simpa using len)] <;> rfl
  | openBox _ use => cases use <;> contradiction
  | _ => contradiction

-- A logical shadow store witnesses reachability only. It is never executed.
def Shadow (c : Config) := ∃ z, Live.Sound c z

theorem shadowStep (r : Rule bs c d) (sh : Shadow c) :
    Shadow d ∧ ∀ i, Visible d i → Visible c i ∨ i = c.history.length := by
  obtain ⟨z,safe⟩ := sh
  obtain ⟨t,_,_,post⟩ := Live.advance r safe
  refine ⟨⟨_,post⟩,fun i read => ?_⟩
  obtain ⟨_,_,get,_⟩ := (Live.exactGuard post).lookup i read
  have low := (List.getElem?_eq_some_iff.mp get).choose
  have bound : d.history.length ≤ c.history.length + 1 := by cases r <;> simp
  by_cases lt : i < c.history.length
  · exact .inl (Classical.byContradiction fun no =>
      Uniqueness.lifetime safe lt no (.cons r .nil) read)
  · exact .inr (by omega)

theorem unchanged (r : Rule bs c d) (h : new c = false) :
    d.history = c.history := by
  cases r with
  | new b _ _ => cases b <;> contradiction
  | _ => rfl

theorem frameInsert {x} (empty : Pop.get s.rows p = none) (ok : Real ρ c s) :
    Real ρ c (insert s p x) := by
  intro i read
  obtain ⟨y,h,g⟩ := ok i read
  have ne : p ≠ ρ i := fun e => by rw [e,g] at empty; contradiction
  exact ⟨_,h,by simp [insert,Pop.get,ne,g]⟩

theorem simulate (r : Rule bs c d) (sh : Shadow c) (ok : Real ρ c s)
    (choice : legal ρ c s p) :
    ∃ t, tick p bs (enc ρ c s) = some (enc ρ d t) ∧ Real ρ d t ∧ Shadow d ∧
      ((new c = false ∧ t = s) ∨ (new c = true ∧ ∃ x, t = insert s p x)) := by
  obtain ⟨post,back⟩ := shadowStep r sh
  cases h : new c with
  | false =>
    refine ⟨_,noNew r h ok p,?_,post,.inl ⟨rfl,rfl⟩⟩
    intro i read
    obtain ⟨_,z⟩ := post
    obtain ⟨_,_,hit,_⟩ := (Live.exactGuard z).lookup i read
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [unchanged r h] at lt ⊢
    exact ok i ((back i read).resolve_right (Nat.ne_of_lt lt))
  | true =>
    obtain ⟨x,grow,go⟩ := allocation r h choice
    refine ⟨_,go,?_,post,.inr ⟨rfl,_,rfl⟩⟩
    intro i read
    rw [grow]
    rcases back i read with old|rfl
    · obtain ⟨y,get,hit⟩ := frameInsert (x := row ρ x) (choice h).2 ok i old
      exact ⟨y,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get],hit⟩
    · exact ⟨x,by simp,by simp [insert,Pop.get,(choice h).1]⟩

-- Unsorted rows. Removing all matching entries cannot resurrect a stale one.
def erase (s : Store) (p : Nat) : Store := {s with rows := s.rows.filter (·.1 != p)}

theorem erased (s : Store) (p i : Nat) :
    Pop.get (erase s p).rows i = if i = p then none else Pop.get s.rows i := by
  rcases s with ⟨n,l⟩
  unfold erase
  simp only
  induction l with
  | nil => simp [Pop.get]
  | cons x l ih =>
    by_cases eq : x.1 = p
    · by_cases e : i = p
      · subst i; simp [eq,ih]
      · simp [eq,Pop.get,ih,e,Ne.symm e]
    · by_cases e : x.1 = i
      · subst i; simp [Pop.get,eq]
      · simp [Pop.get,eq,e,ih]

theorem eraseIff (ok : Real ρ c s) :
    Real ρ c (erase s p) ↔ ∀ i, Visible c i → ρ i ≠ p := by
  constructor
  · intro post i read eq
    obtain ⟨_,_,hit⟩ := post i read
    rw [erased,ite_eq_left eq] at hit
    contradiction
  · intro safe i read
    rw [erased,ite_eq_right (safe i read)]
    exact ok i read

open Research.Ownership (free put)

variable {h : Owner.Memory} {L : Owner.Tickets}

theorem giveBack (track : Owner.Tracks s h L) (mem : Has s p) :
    Owner.Tracks (erase s p) (free h p) (put L p none) := by
  apply Owner.releaseAt track mem
  intro i
  by_cases e : i = p <;> simp [Has,erased,e]

theorem recycle (track : Owner.Tracks s h L) {g} (ticket : L p = some g) (x : Arena.Row) :
    ∃ h' L', Owner.Tracks (insert (erase s p) p x) h' L' ∧
      L' p = some (g+1) ∧ L' p ≠ some g ∧
      ∀ i, i ≠ p → h' i = h i ∧ L' i = L i := by
  obtain ⟨h',L',eq,post,_,frame⟩ := Owner.allocateAt (p := p) (giveBack track ((track.2 p).mpr ⟨_,ticket⟩))
    (by simp [erased]) x
  have next := Research.Ownership.reuse track.1 ticket eq
  exact ⟨_,_,post,next.2.1,next.2.2,fun i ne => by simpa [free,put,ne] using frame i ne⟩

-- All control contexts share this one physical store.
variable {I : Type}
abbrev World (I : Type) := I → Config
abbrev Layout (I : Type) := I → Map
structure Machine (I : Type) where
  mem : Store
  ctrl : I → Stack × List Op

def machine (R : Layout I) (C : World I) (s : Store) : Machine I :=
  ⟨s,fun j => ((C j).stack.map (slot (R j)),(C j).code)⟩

def Safe (R : Layout I) (C : World I) (s : Store) :=
  (∀ j, Shadow (C j) ∧ Real (R j) (C j) s) ∧ ∃ h L, Owner.Tracks s h L

def Absent (R : Layout I) (C : World I) (p : Nat) :=
  ∀ j i, Visible (C j) i → R j i ≠ p

variable {R : Layout I} {C E : World I}
theorem returnIff (ok : Safe R C s) (mem : Has s p) :
    Safe R C (erase s p) ↔ Absent R C p := by
  obtain ⟨all,h,L,track⟩ := ok
  exact ⟨fun post j => (eraseIff (all j).2).mp (post.1 j).2,
    fun dead => ⟨fun j => ⟨(all j).1,(eraseIff (all j).2).mpr (dead j)⟩,_,_,giveBack track mem⟩⟩

inductive Action (I : Type) where
  | next (j : I) (p : Nat)
  | drop (p : Nat)

variable [DecidableEq I]
def set {α : Type} (f : I → α) (j : I) (x : α) := fun k => if k = j then x else f k

def advance (code : I → Blocks) (m : Machine I) : Action I → Option (Machine I)
  | .next j p => do
    let (xs,ops) := m.ctrl j
    let y ← tick p (code j) ⟨m.mem,xs,ops⟩
    return ⟨y.store,set m.ctrl j (y.stack,y.code)⟩
  | .drop p => do
    guard (Pop.get m.mem.rows p).isSome
    return {m with mem := erase m.mem p}

def execute (code : I → Blocks) (m : Machine I) (xs : List (Action I)) :=
  xs.foldlM (advance code) m

variable {code : I → Blocks} {j : I}

def mark (busy : Nat → Prop) (c : Config) (p : Nat) :=
  fun i => (new c = true ∧ p = i) ∨ busy i

theorem one (ok : Safe R C s) (r : Rule (code j) (C j) d) (choice : legal (R j) (C j) s p) :
    ∃ t, advance code (machine R C s) (.next j p) = some (machine R (set C j d) t) ∧
      Safe R (set C j d) t ∧ Has t = mark (Has s) (C j) p := by
  obtain ⟨all,h,L,track⟩ := ok
  obtain ⟨t,eq,real,sh,change⟩ := simulate r (all j).1 (all j).2 choice
  refine ⟨t,?_,?_⟩
  · change (tick p _ (enc (R j) (C j) s)).bind _ = _
    rw [eq]
    simp only [Option.bind_some,Option.pure_def,enc,machine,Option.some.injEq,Machine.mk.injEq,true_and]
    funext k
    by_cases e : k = j <;> simp [set,e]
  · have post : ∀ k, Shadow (set C j d k) ∧ Real (R k) (set C j d k) t := by
      intro k
      by_cases e : k = j
      · subst k; simpa [set] using And.intro sh real
      simp only [set,ite_eq_right e]
      rcases change with ⟨_,rfl⟩|⟨mk,_,rfl⟩
      · exact all k
      · exact ⟨(all k).1,frameInsert (choice mk).2 (all k).2⟩
    rcases change with ⟨mk,rfl⟩|⟨mk,x,rfl⟩
    · exact ⟨⟨post,_,_,track⟩,by funext; simp [mark,mk]⟩
    obtain ⟨_,_,_,tr,_⟩ := Owner.allocateAt track (choice mk).2 x
    refine ⟨⟨post,_,_,tr⟩,?_⟩
    funext i
    by_cases e : p = i <;> simp [mark,mk,Has,insert,Pop.get,e]

-- The premises mention only logical transitions, occupied locations,
-- and the addresses of visible roots and descendants. No physical result.
inductive Allowed (code : I → Blocks) (R : Layout I) :
    World I → (Nat → Prop) → List (Action I) → World I → Prop where
  | nil {C busy} : Allowed code R C busy [] C
  | run {C busy j d p xs E} :
      Rule (code j) (C j) d →
      (new (C j) = true → p = R j (C j).history.length ∧ ¬busy p) →
      Allowed code R (set C j d) (mark busy (C j) p) xs E →
      Allowed code R C busy (.next j p :: xs) E
  | release {C busy p xs E} :
      busy p → Absent R C p → Allowed code R C (fun i => i ≠ p ∧ busy i) xs E →
      Allowed code R C busy (.drop p :: xs) E

variable {xs : List (Action I)}
theorem allOrders (route : Allowed code R C (Has s) xs E) (ok : Safe R C s) :
    (∃ t, execute code (machine R C s) xs = some (machine R E t) ∧ Safe R E t) ∧
    ∀ u v, xs = u ++ v → ∃ D t, execute code (machine R C s) u = some (machine R D t) ∧
      Safe R D t ∧ Allowed code R D (Has t) v E := by
  generalize z : Has s = busy at route
  induction route generalizing s with
  | nil =>
    exact ⟨⟨_,rfl,ok⟩,by rintro (_|u) v e <;> simp at e; subst v; exact ⟨_,_,rfl,ok,.nil⟩⟩
  | @run C busy j d p xs E r choose tail ih =>
    subst busy
    have legal' : legal (R j) (C j) s p := by
      intro mk
      refine ⟨(choose mk).1,?_⟩
      cases h : Pop.get s.rows p with
      | none => rfl
      | some => exact ((choose mk).2 ⟨_,h⟩).elim
    obtain ⟨t,step,good,mark'⟩ := one ok r legal'
    obtain ⟨⟨endS,done,final⟩,pre⟩ := ih good mark'
    refine ⟨⟨endS,by simpa [execute,step] using done,final⟩,?_⟩
    rintro (_|⟨a,u⟩) v eq
    · cases eq; exact ⟨_,_,rfl,ok,.run r choose tail⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain ⟨D,s',go,h,k⟩ := pre u v rfl
    exact ⟨D,s',by simpa [execute,step] using go,h,k⟩
  | @release C busy p xs E mem dead tail ih =>
    subst busy
    have step : advance code (machine R C s) (.drop p) = some (machine R C (erase s p)) := by
      obtain ⟨x,hx⟩ := mem
      simp [advance,machine,hx,guard]
    have good := (returnIff ok mem).mpr dead
    have mark' : Has (erase s p) = (fun i => i ≠ p ∧ Has s i) := by
      funext i
      by_cases e : i = p <;> simp [Has,erased,e]
    obtain ⟨⟨endS,done,final⟩,pre⟩ := ih good mark'
    refine ⟨⟨endS,by simpa [execute,step] using done,final⟩,?_⟩
    rintro (_|⟨a,u⟩) v eq
    · cases eq; exact ⟨_,_,rfl,ok,.release mem dead tail⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain ⟨D,s',go,h,k⟩ := pre u v rfl
    exact ⟨D,s',by simpa [execute,step] using go,h,k⟩

-- Ordered logical steps, without allocator choices.
inductive Order (code : I → Blocks) : World I → List I → World I → Prop where
  | stop {C : World I} : Order code C [] C
  | next {C E : World I} {j : I} {d : Config} {tail : List I} : Rule (code j) (C j) d →
      Order code (set C j d) tail E → Order code C (j::tail) E

omit [DecidableEq I] in
theorem chainZero (h : SharedHeap.Chain bs c d 0) : c = d := by cases h; rfl

omit [DecidableEq I] in
theorem chainNext {n} (h : SharedHeap.Chain bs c d (n+1)) :
    ∃ e, Rule bs c e ∧ SharedHeap.Chain bs e d n := by cases h; exact ⟨_,by assumption,by assumption⟩

theorem extension {len : I → Nat} {w : List (Weave.Event len)}
    (paths : ∀ i, SharedHeap.Chain (code i) (C i) (E i) (len i))
    (linear : Weave.Linear w) : Order code C (w.map Sigma.fst) E := by
  have go : ∀ l : List (Weave.Event len), ∀ D : World I,
      (∀ i, SharedHeap.Chain (code i) (D i) (E i) (Weave.project i l).length) →
      Order code D (l.map Sigma.fst) E := by
    intro l
    induction l with
    | nil =>
      intro D h
      have eq : D = E := by
        funext i
        have q := h i
        simp [Weave.project] at q
        exact chainZero q
      rw [eq]; exact .stop
    | cons a l ih =>
      intro D h
      have q := h a.1
      simp [Weave.project] at q
      obtain ⟨_,r,rest⟩ := chainNext q
      apply Order.next r
      apply ih
      intro i
      by_cases e : i = a.1
      · subst i; simpa [set,Weave.project] using rest
      · simpa [set,e,Weave.project,Ne.symm e] using h i
  exact go w C (fun i => by rw [linear i,List.length_range]; exact paths i)


-- Even a completely empty free list never blocks a finite execution,
-- provided physical addresses are unbounded and occupancy is finite.
def Bounded (busy : Nat → Prop) := ∃ b, ∀ i, busy i → i < b

def Extends (C : World I) (R T : Layout I) := ∀ j i, i < (C j).history.length → R j i = T j i

def selected : Action I → Option I
  | .next k _ => some k
  | .drop _ => none

theorem grow (r : Rule bs c d) :
    d.history.length = c.history.length + (if new c then 1 else 0) := by
  cases r with
  | new b _ _ => cases b <;> simp [new,makes]
  | openBox _ use => cases use <;> simp [new,makes]
  | _ => rfl

theorem plan {ids : List I} {busy} (path : Order code C ids E) (finite : Bounded busy)
    (R : Layout I) :
    ∃ T xs, Extends C R T ∧ Allowed code T C busy xs E ∧ xs.filterMap selected = ids := by
  induction path generalizing R busy with
  | stop => exact ⟨R,[],fun _ _ _ => rfl,.nil,rfl⟩
  | @next C E j d ids rule tail ih =>
    obtain ⟨p,limit⟩ := finite
    let T := set R j (put (R j) (C j).history.length p)
    have bounded : Bounded (mark busy (C j) p) := by
      refine ⟨p+1,?_⟩
      rintro i (⟨_,rfl⟩|h)
      · omega
      · exact Nat.lt_succ_of_lt (limit i h)
    obtain ⟨U,acts,ext,route,sel⟩ := ih bounded T
    refine ⟨U,.next j p::acts,?_,.run rule ?_ route,by simp [selected,sel]⟩
    · intro k i lt
      have low : i < ((set C j d) k).history.length := by
        by_cases e : k = j
        · subst k; simp [set,grow rule]; omega
        · simpa [set,e] using lt
      rw [← ext k i low]
      by_cases e : k = j
      · subst k; simp [T,set,put,Nat.ne_of_lt lt]
      · simp [T,set,e]
    · intro mk
      have low : (C j).history.length < ((set C j d) j).history.length := by
        simp [set,grow rule,mk]
      rw [← ext j _ low]
      exact ⟨by simp [T,set,put],fun h => Nat.lt_irrefl p (limit p h)⟩

theorem bounded (s : Store) : Bounded (Has s) := by
  rcases s with ⟨n,l⟩
  unfold Bounded Has
  simp only
  induction l with
  | nil => exact ⟨0,by simp [Pop.get]⟩
  | cons x l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (x.1+1),?_⟩
    rintro i ⟨v,eq⟩
    by_cases e : x.1 = i
    · omega
    · have := h i ⟨v,by simpa [Pop.get,e] using eq⟩
      omega

-- Pop.image uses the logical counter as its length. Physical offsets may
-- be much larger, so choose a bound from the actual keys for readback.
noncomputable def image (s : Store) : Heap :=
  Pop.image ⟨(bounded s).choose,s.rows⟩

theorem lookup {x} (hit : Pop.get s.rows i = some x) :
    cell (image s) i = some ⟨x.1,x.2,none⟩ := by
  have lt := (bounded s).choose_spec i ⟨x,hit⟩
  simp [cell,image,Pop.image,hit,List.getElem?_eq_getElem
    (show i < (List.range (bounded s).choose).length by simpa)]

theorem read {a : History} {v data}
    (ok : Real ρ ⟨a,[⟨linear,v⟩],[]⟩ s)
    (r : Reads (Arena.image (finish a v).arena) v data) :
    Reads (image s) (val ρ v) data := by
  let P := Flow.ReadsAt a [⟨linear,v⟩]
  have link : ∀ i b, P i → cell (Arena.image (finish a v).arena) i = some b →
      cell (image s) (ρ i) = some ⟨b.kind,b.fields.map (slot ρ),none⟩ ∧ Holds P b.fields := by
    intro i b vis hit
    obtain ⟨x,eq,get⟩ := ok i vis
    change a[i]? = some x at eq
    simp only [cell,Arena.image,finish,List.getElem?_map,List.getElem?_take] at hit
    split at hit <;> simp [eq] at hit
    subst b
    exact ⟨lookup get,fun j mem => .field vis eq mem⟩
  have lift : ∀ u ds, Reads (Arena.image (finish a v).arena) u ds →
      (∀ i, u = .ptr i → P i) → Reads (image s) (val ρ u) ds := by
    intro u ds q
    induction q using Reads.rec
      (motive_2 := fun xs ds _ => Holds P xs → ReadFields (image s) (xs.map (slot ρ)) ds) with
    | pair hit k _ ih =>
      intro owns
      obtain ⟨z,h⟩ := link _ _ (owns _ rfl) hit
      exact .pair z k (ih h)
    | node hit k _ ih =>
      intro owns
      obtain ⟨z,h⟩ := link _ _ (owns _ rfl) hit
      exact .node z k (ih h)
    | nil => exact .nil
    | cons _ _ l r =>
      rename_i owns
      obtain ⟨x,xs⟩ := Live.cons.mp owns
      exact .cons (l x) (r xs)
  exact lift _ _ r (fun i e => .root (by simp [vals,e]))

def blank : Store := ⟨0,[]⟩
def initial (ps : I → Program) : World I := fun k => Arena.start (ps k)

omit [DecidableEq I] in
theorem safeStart (ps : I → Program) (R : Layout I) : Safe R (initial ps) blank := by
  refine ⟨fun j => ?_,Pop.OwnedStore.empty⟩
  have h : Live.Sound (initial ps j) blank :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Holds,initial,Arena.start,vals]⟩
  refine ⟨⟨_,h⟩,fun i seen => ?_⟩
  obtain ⟨_,_,eq,_⟩ := (Live.exactGuard h).lookup i seen
  simp [initial,Arena.start] at eq

theorem forget {busy} (route : Allowed code R C busy xs E) :
    Order code C (xs.filterMap selected) E := by
  induction route with
  | nil => exact .stop
  | run r _ _ ih => exact .next r ih
  | release _ _ _ ih => exact ih

theorem deterministic {ids D} (a : Order code C ids E) (b : Order code C ids D) : E = D := by
  induction a generalizing D with
  | stop => cases b; rfl
  | next r _ ih =>
    cases b with
    | next z more =>
      cases Option.some.inj ((Arena.tickRule r).symm.trans (Arena.tickRule z))
      exact ih more

def Answer (sig : Param.Sig) (p : Program) (t nf : Expr) (e : Config) :=
  ∃ v w, e.stack = [⟨linear,v⟩] ∧ e.code = [] ∧
    Star t w ∧ Star w nf ∧ Represents sig p (Arena.image (finish e.history v).arena) v w

theorem checkedLane {k : Surface.Kernel} {t ty : Expr} {o : Fused.Output}
    (hit : Fused.compile k t ty = some o) :
    ∃ n e, SharedHeap.Chain o.program.blocks (Arena.start o.program) e n ∧
      Answer k.fams.sig o.program (Generate.Entry k t) (o.normalize ()) e := by
  obtain ⟨_,_,a,v,_,_,w,nf,_,_,_,_,_,red,last,⟨m,done⟩,rep,_,path,_⟩ :=
    CommonStep.checked hit
  obtain ⟨n,h⟩ := SharedHeap.chain path rfl
  exact ⟨n,_,h,v,w,rfl,rfl,red,Fused.normalOfCompute hit done ▸ last,rep⟩

def Observed (sig : Param.Sig) (t nf : Expr) (s : Store) (ctrl : Stack × List Op) :=
  ∃ v w, ctrl = ([⟨linear,v⟩],[]) ∧ Star t w ∧ Star w nf ∧
    ∀ data, View sig w data → Reads (image s) v data

theorem observe {sig prog t nf} (answer : Answer sig prog t nf c) (real : Real ρ c s) :
    Observed sig t nf s (c.stack.map (slot ρ),c.code) := by
  obtain ⟨v,w,stk,stop,red,last,rep⟩ := answer
  rcases c with ⟨a,stack,ops⟩
  dsimp only at stk stop
  subst stack ops
  exact ⟨_,w,rfl,red,last,fun _ view => read real (rep.read view)⟩

-- Any number of checked runs use the same allocator. The witness of
-- admissibility has no hypothesis on a physical execution or final value.
theorem checked {k : Surface.Kernel} {t ty : I → Expr} {o : I → Fused.Output}
    (hit : ∀ j, Fused.compile k (t j) (ty j) = some (o j)) :
    let ps := fun j => (o j).program
    let code := fun j => (ps j).blocks
    let begin := initial ps
    ∃ len : I → Nat, ∀ w : List (Weave.Event len), Weave.Linear w →
      (∃ R xs E, xs.filterMap selected = w.map Sigma.fst ∧ Allowed code R begin (Has blank) xs E) ∧
      ∀ R xs E, xs.filterMap selected = w.map Sigma.fst → Allowed code R begin (Has blank) xs E →
        ∃ s, execute code (machine R begin blank) xs = some (machine R E s) ∧ Safe R E s ∧
        ∀ j, Observed k.fams.sig (Generate.Entry k (t j)) ((o j).normalize ()) s
          ((machine R E s).ctrl j) := by
  intro ps blocks begin
  obtain ⟨len,h⟩ := Classical.axiomOfChoice (fun j => checkedLane (hit j))
  obtain ⟨ends,cert⟩ := Classical.axiomOfChoice h
  refine ⟨len,fun w lin => ?_⟩
  have order : Order blocks begin (w.map Sigma.fst) ends :=
    extension (fun j => (cert j).1) lin
  obtain ⟨T,acts,_,route,proj⟩ := plan order (bounded blank) (fun _ => id)
  refine ⟨⟨_,_,_,proj,route⟩,?_⟩
  intro R xs E eq legal'
  have logical := forget legal'
  rw [eq] at logical
  cases deterministic order logical
  obtain ⟨s,go,safe⟩ := (allOrders legal' (safeStart ps R)).1
  exact ⟨s,go,safe,fun j => observe (cert j).2 (safe.1 j).2⟩

theorem shared {base : Store} {init : I → SharedHeap.Local} {len : I → Nat}
    {w : List (Weave.Event len)} (run : SharedHeap.Running base code init C E len)
    (order : Weave.Linear w) (ok : Safe R C s) {D : World I}
    (route : Allowed code R C (Has s) xs D)
    (proj : xs.filterMap selected = w.map Sigma.fst) :
    ∃ t, execute code (machine R C s) xs = some (machine R E t) ∧ Safe R E t := by
  have h := forget route
  rw [proj] at h
  cases deterministic (extension run.steps order) h
  exact (allOrders route ok).1

-- A physical substitution can represent every interpretation exactly
-- when no two observable names with distinct meanings collide.
def Distinct (key : I → Nat → Nat) (R : Layout I) (C : World I) :=
  ∀ j i k l, Visible (C j) i → Visible (C k) l → R j i = R k l → key j i = key k l

omit [DecidableEq I] in
theorem factor_iff (key : I → Nat → Nat) :
    Distinct key R C ↔ ∀ σ : UK3.Sub, ∃ τ : UK3.Sub, ∀ j i, Visible (C j) i →
      UK3.run τ (UK3.run (rename (R j)) (.var i)) = σ (key j i) := by
  classical
  constructor
  · intro inj σ
    let P := fun p (x : I × Nat) => Visible (C x.1) x.2 ∧ R x.1 x.2 = p
    let τ : UK3.Sub := fun p => if h : ∃ x, P p x then
      σ (key h.choose.1 h.choose.2) else .var p
    refine ⟨τ,fun j i hi => ?_⟩
    have ex : ∃ x, P (R j i) x := ⟨(j,i),hi,rfl⟩
    rw [compose,UK3.runVar]
    change τ (R j i) = _
    unfold τ
    rw [dite_eq_left ex,inj _ _ j i ex.choose_spec.1 hi ex.choose_spec.2]
  · intro h j i k l a b eq
    obtain ⟨τ,f⟩ := h Expr.var
    apply Expr.var.inj
    rw [← f j i a,← f k l b,compose,compose,UK3.runVar,UK3.runVar]
    simp [eq]

def Covered (R : Layout I) (C : World I) (busy : Nat → Prop) :=
  ∀ j i, Visible (C j) i → busy (R j i)

theorem names {key : I → Nat → Nat} {busy} (route : Allowed code R C busy xs E)
    (sh : ∀ j, Shadow (C j)) (cov : Covered R C busy) (inj : Distinct key R C) :
    Distinct key R E := by
  induction route with
  | nil => exact inj
  | @release C busy p _ _ _ dead _ ih =>
    exact ih sh (fun j i v => ⟨dead j i v,cov j i v⟩) inj
  | @run C busy j d p _ _ r choose _ ih =>
    have post := shadowStep r (sh j)
    have split : ∀ k i, Visible (set C j d k) i → Visible (C k) i ∨
        (k = j ∧ i = (C j).history.length ∧ R k i = p ∧ ¬busy p ∧ new (C j) = true) := by
      intro k i hi
      by_cases eq : k = j
      · subst k
        simp [set] at hi
        rcases post.2 i hi with old|e
        · exact .inl old
        subst i
        obtain ⟨z,ok⟩ := post.1
        obtain ⟨_,_,hit,_⟩ := (Live.exactGuard ok).lookup _ hi
        have low := (List.getElem?_eq_some_iff.mp hit).choose
        rw [grow r] at low
        have mk : new (C j) = true := by split at low <;> simp_all only <;> omega
        exact .inr ⟨rfl,rfl,(choose mk).1.symm,(choose mk).2,mk⟩
      · exact .inl (by simpa [set,eq] using hi)
    apply ih
    · intro k
      by_cases eq : k = j
      · simpa [set,eq] using post.1
      · simpa [set,eq] using sh k
    · intro k i v
      rcases split k i v with a|⟨_,_,e,_,mk⟩
      · exact .inr (cov k i a)
      · exact .inl ⟨mk,e.symm⟩
    · intro k i m l a b eq
      rcases split k i a with u|⟨rfl,rfl,e,no,_⟩ <;>
        rcases split m l b with v|⟨rfl,rfl,f,free,_⟩
      · exact inj k i m l u v eq
      · exact (free ((eq.trans f) ▸ cov _ _ u)).elim
      · exact (no ((eq.symm.trans e) ▸ cov _ _ v)).elim
      · rfl

theorem interpret {key : I → Nat → Nat} (route : Allowed code R C (Has s) xs E)
    (ok : Safe R C s) (inj : Distinct key R C) (σ : UK3.Sub) :
    ∃ τ : UK3.Sub, ∀ j i, Visible (E j) i →
      Says τ (val (R j) (.ptr i)) (σ (key j i)) := by
  have cov : Covered R C (Has s) := by
    intro j i v
    obtain ⟨_,_,hit⟩ := (ok.1 j).2 i v
    exact ⟨_,hit⟩
  obtain ⟨τ,eq⟩ := (factor_iff key).mp (names route (fun j => (ok.1 j).1) cov inj) σ
  refine ⟨τ,fun j i v => ?_⟩
  rw [← eq j i v]
  exact saysRun τ _ _

theorem closedNames (ps : I → Program) (route : Allowed code R (initial ps) (Has blank) xs E)
    (key : I → Nat → Nat) (σ : UK3.Sub) :
    ∃ τ : UK3.Sub, ∀ j i, Visible (E j) i →
      Says τ (val (R j) (.ptr i)) (σ (key j i)) := by
  have ok := safeStart ps R
  apply interpret route ok _ σ
  intro j i k l v
  obtain ⟨_,_,bad⟩ := (ok.1 j).2 i v
  simp [blank,Pop.get] at bad

omit [DecidableEq I] in
theorem identity (sound : ∀ j, Live.Sound (C j) s) (track : Owner.Tracks s h L) :
    Safe (fun _ => id) C s := by
  have same : slot id = id := by
    funext x
    rcases x with ⟨m,v⟩
    cases v <;> simp [slot,val]
  refine ⟨fun j => ⟨⟨_,sound j⟩,fun i hi => ?_⟩,_,_,track⟩
  obtain ⟨x,a,b,_⟩ := (Live.exactGuard (sound j)).lookup i hi
  exact ⟨x,b,by simpa [row,same] using a⟩

-- Force a specific retired cell to be the very next destination.
theorem reuseNow (ok : Safe R C s) (r : Rule (code j) (C j) d)
    (dest : p = R j (C j).history.length) (mk : new (C j) = true)
    (used : Has s p) (retired : Absent R C p) :
    ∃ t, execute code (machine R C s) [.drop p,.next j p] =
      some (machine R (set C j d) t) ∧ Safe R (set C j d) t ∧ Has t = Has s := by
  obtain ⟨t,step,post,change⟩ := one ((returnIff ok used).mpr retired) r
    (p := p) (fun _ => ⟨dest,by simp [erased]⟩)
  have freeStep : advance code (machine R C s) (.drop p) = some (machine R C (erase s p)) := by
    obtain ⟨x,hx⟩ := used
    simp [advance,machine,hx,guard]
  refine ⟨t,by simpa [execute,freeStep] using step,post,?_⟩
  rw [change]
  funext i
  by_cases eq : i = p
  · subst i; simp [mark,mk,used]
  · simp [mark,mk,Ne.symm eq,Has,erased,eq]

#print axioms PhysicalSub.shared
#print axioms PhysicalSub.checked
#print axioms PhysicalSub.closedNames
#print axioms PhysicalSub.factor_iff
#print axioms PhysicalSub.returnIff
#print axioms PhysicalSub.recycle
#print axioms PhysicalSub.reuseNow
#print axioms PhysicalSub.allOrders
end PhysicalSub
