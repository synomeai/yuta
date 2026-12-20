import research.K79

namespace Research.K710
open K78 K79

-- One service owns both cells. Two authenticated callers may borrow slots
-- subject to a fixed ceiling. The caller does not supply the ledger.
abbrev Policy := Bool → Heap
def empty : Heap := fun _ => 0
structure StoreAt (S : Type) where
  store : S
  gen : Heap
  time : Nat

inductive Phase where
  | idle
  | active (budget : Heap) (rest : Src)
  | ready (budget : Heap) (value : Yuta.K7.Value)

def held : Phase → Heap
  | .idle => empty
  | .active r _ | .ready r _ => r

def Good (g : Heap) : Phase → Prop
  | .active r x => Valid g x ∧ Covers r x
  | _ => True

-- A tick performs one request or computes one K7 return value.
structure Delta (S : Type) where
  after : StoreAt S
  slot : Phase
  reply : Option Bool

def tick (p : Provider S) (a : Permit) (w : StoreAt S) (r : Heap) (x : Src) : Delta S :=
  match x with
  | .ret b => ⟨w,.ready r (payload (p.get w.store b)),none⟩
  | .ask .peek k =>
    let yes := decide (p.get w.store false ≠ 0)
    ⟨w,.active r (k yes),some yes⟩
  | .ask (.put b _) k =>
    if a w.time b then
      ⟨⟨p.inc w.store b,bump w.gen b,w.time+1⟩,.active r (k true),some true⟩
    else ⟨{w with time := w.time+1},.active r (k false),some false⟩

def Tracks (p : Provider S) (base : Heap) (w : StoreAt S) :=
  ∀ b, p.view w.store b = base b + w.gen b

structure Progress (p : Provider S) (base : Heap) (w : StoreAt S)
    (r : Heap) (out : Delta S) : Prop where
  tracks : Tracks p base out.after
  good : Good out.after.gen out.slot
  heldEq : held out.slot = r
  frame : ∀ j, r j < 2 → w.gen j = out.after.gen j ∧
    p.view w.store j = p.view out.after.store j
  clock : w.time ≤ out.after.time

theorem progress (p : Provider S) (a : Permit) (w : StoreAt S) (r : Heap) (x : Src)
    (tr : Tracks p base w) (v : Valid w.gen x) (h : Covers r x) :
    Progress p base w r (tick p a w r x) := by
  cases x with
  | ret => exact ⟨tr,trivial,rfl,fun _ _ => ⟨rfl,rfl⟩,Nat.le_refl _⟩
  | ask c k =>
    change Cmd at c
    cases c with
    | peek =>
      let b := decide (p.get w.store false ≠ 0)
      have cover : Covers r (k b) := by cases b <;> first | exact h.2.2 | exact h.2.1
      exact ⟨tr,⟨v b,cover⟩,rfl,fun _ _ => ⟨rfl,rfl⟩,Nat.le_refl _⟩
    | put b t =>
      erw [tick]
      split
      · refine ⟨?_,⟨v.2.1,h.2.1⟩,rfl,?_,Nat.le_succ _⟩
        · intro j
          simp [p.writes,bump,tr j,Nat.add_assoc]; split <;> simp_all
        · intro j small
          have ne : j ≠ b := fun eq => Nat.not_lt_of_ge h.1 (eq ▸ small)
          simp [bump,p.writes,ne]
      · exact ⟨tr,⟨v.2.2,h.2.2⟩,rfl,fun _ _ => ⟨rfl,rfl⟩,Nat.le_succ _⟩

theorem otherSafe {p : Provider S} {w : StoreAt S} {d : Delta S}
    (h : Progress p base w r d) (safe : Good w.gen other) (sep : Separate r (held other)) :
    Good d.after.gen other := by
  cases other with
  | idle | ready => trivial
  | active f y =>
    refine ⟨recheck y safe.1 ?_,safe.2⟩
    intro b e
    have z := (least ..).mp safe.2 b
    have q : r b + f b ≤ 2 := sep b
    exact (h.frame b (by omega)).1

-- One concrete execution step unrolled at the current cursor. Equivalence
-- of a whole uninterrupted run does not imply schedule independence.
def tailResult (p : Provider S) (a : Permit) (d : Delta S) : Option (List Bool × Obs) :=
  match d.slot,d.reply with
  | .ready _ v,none => some ([],p.view d.after.store,d.after.time,v)
  | .active _ k,some b =>
    (execute p a d.after.store d.after.time k).map (K76.prepend b)
  | _,_ => none

theorem unroll (p : Provider S) (a : Permit) (w : StoreAt S) (r : Heap) (x : Src) :
    tailResult p a (tick p a w r x) = execute p a w.store w.time x := by
  cases x with
  | ret => rfl
  | ask c k =>
    change Cmd at c
    cases c with
    | peek =>
      cases e : decide (p.get w.store false ≠ 0) <;>
        simp only [tailResult,tick,e,execute,build,emitted,emitTree,exec,Option.map_some,Option.bind_some] <;> erw [e] <;> rfl
    | put b _ =>
      cases e : a w.time b <;> simp [tailResult,tick,e,execute,build,emitted,emitTree,exec]

theorem agrees (p : Provider S) (a : Permit) (w : StoreAt S) (r : Heap) (x : Src)
    (ok : Valid w.gen x) :
    tailResult p a (tick p a w r x) =
      K76.run (model a) x ⟨p.view w.store,w.gen,w.time⟩ :=
  (unroll ..).trans (correct p a x _ _ _ ok)
end Research.K710

namespace Research.K710
open K78 K79

structure Machine (S : Type) where
  mem : StoreAt S
  slot : Bool → Phase
  serial : Heap

def init (s : S) : Machine S := ⟨⟨s,empty,0⟩,fun _ => .idle,empty⟩

inductive Action where
  | start (x : Src)
  | advance
  | collect

-- who is the authenticated channel; stamp identifies a command on it.
structure Request where
  who : Bool
  stamp : Nat
  op : Action

inductive Event where
  | blocked
  | reserved
  | stepped (reply : Option Bool)
  | returned (v : Yuta.K7.Value)

structure Change (S : Type) where
  mem : StoreAt S
  slot : Phase
  event : Event

def bounded (r cap : Heap) := ∀ j, r j ≤ cap j
def admit (g cap busy : Heap) (x : Src) : Bool :=
  checkTree g x && [false,true].all fun j =>
    decide (demand x j ≤ cap j ∧ demand x j + busy j ≤ 2)

theorem admitExact (g cap busy : Heap) (x : Src) :
    admit g cap busy x = true ↔
    Valid g x ∧ bounded (demand x) cap ∧ Separate (demand x) busy := by
  simp [admit,checkExact,bounded,Separate,Bool.forall_bool]
  grind

-- Reservation and the conflict check form one transition.
def localStep (p : Provider S) (a : Permit) (w : StoreAt S) (cap busy : Heap) :
    Phase → Action → Option (Change S)
  | .idle,.start x =>
    if admit w.gen cap busy x then some ⟨w,.active (demand x) x,.reserved⟩ else none
  | .active r x,.advance =>
    let d := tick p a w r x
    some ⟨d.after,d.slot,.stepped d.reply⟩
  | .ready _ v,.collect => some ⟨w,.idle,.returned v⟩
  | _,_ => none

structure Safe (p : Provider S) (base : Heap) (pol : Policy) (m : Machine S) : Prop where
  tracks : Tracks p base m.mem
  good : ∀ b, Good m.mem.gen (m.slot b)
  limits : ∀ b, bounded (held (m.slot b)) (pol b)
  apart : ∀ b, Separate (held (m.slot b)) (held (m.slot (!b)))

theorem initial (p : Provider S) (s : S) (pol : Policy) : Safe p (p.view s) pol (init s) :=
  ⟨fun _ => rfl,fun _ => trivial,fun _ _ => Nat.zero_le _,fun _ _ => by exact Nat.zero_le _⟩

structure NextOK (p : Provider S) (base cap : Heap) (other : Phase) (d : Change S) : Prop where
  tracks : Tracks p base d.mem
  good : Good d.mem.gen d.slot
  preserved : Good d.mem.gen other
  limits : bounded (held d.slot) cap
  apart : Separate (held d.slot) (held other)

theorem safeStep (p : Provider S) (a : Permit) (w : StoreAt S)
    (mine other : Phase) (op : Action)
    (tr : Tracks p base w) (v : Good w.gen mine) (f : Good w.gen other)
    (lim : bounded (held mine) cap) (sep : Separate (held mine) (held other))
    (e : localStep p a w cap (held other) mine op = some d) :
    NextOK p base cap other d := by
  cases mine <;> cases op <;> simp only [localStep] at e <;> try contradiction
  · split at e
    · rename_i h
      cases e
      obtain ⟨ok,b,c⟩ := (admitExact ..).mp h
      exact ⟨tr,⟨ok,(least ..).mpr (fun _ => Nat.le_refl _)⟩,f,b,c⟩
    · contradiction
  · cases e
    have prog := progress p a w _ _ tr v.1 v.2
    exact ⟨prog.tracks,prog.good,otherSafe prog f sep,prog.heldEq.symm ▸ lim,prog.heldEq.symm ▸ sep⟩
  · cases e
    exact ⟨tr,trivial,f,fun _ => Nat.zero_le _,fun j => by
      simp only [held,empty,Nat.zero_add]; exact Nat.le_trans (Nat.le_add_left _ _) (sep j)⟩

def install (m : Machine S) (b : Bool) (d : Change S) : Machine S :=
  ⟨d.mem,fun j => if j = b then d.slot else m.slot j,bump m.serial b⟩

theorem installedSafe (inv : Safe p base pol m)
    (h : NextOK p base (pol b) (m.slot (!b)) d) : Safe p base pol (install m b d) := by
  refine ⟨h.tracks,?_,?_,?_⟩
  · intro j
    by_cases e : j = b
    · simpa [install,e] using h.good
    · have ne : j = !b := by cases j <;> cases b <;> simp_all
      simpa [install,ne] using h.preserved
  · intro j
    by_cases e : j = b
    · simpa [install,e] using h.limits
    · simpa [install,e] using inv.limits j
  · intro j k
    have q := h.apart k
    cases b <;> cases j <;> simp [install] at q ⊢ <;> omega

def dispatch (p : Provider S) (pol : Policy) (a : Permit) (m : Machine S) (q : Request) :
    Machine S × Event :=
  if q.stamp = m.serial q.who then
    match localStep p a m.mem (pol q.who) (held (m.slot (!q.who))) (m.slot q.who) q.op with
    | none => (m,.blocked)
    | some d => (install m q.who d,d.event)
  else (m,.blocked)

theorem preserve (inv : Safe p base pol m) (a : Permit) (q : Request) :
    Safe p base pol (dispatch p pol a m q).1 := by
  unfold dispatch
  split
  · split
    · exact inv
    · rename_i e
      exact installedSafe inv (safeStep _ _ _ _ _ _ inv.tracks (inv.good _) (inv.good _)
        (inv.limits _) (inv.apart _) e)
  · exact inv
end Research.K710

namespace Research.K710
open K78 K79

-- No public request imports a snapshot. Rejected requests stutter.
def feed (p : Provider S) (pol : Policy) (a : Permit) (m : Machine S)
    (qs : List Request) : Machine S := qs.foldl (fun n q => (dispatch p pol a n q).1) m

theorem history (p : Provider S) (pol : Policy) (a : Permit) (qs : List Request)
    (h : Safe p base pol m) : Safe p base pol (feed p pol a m qs) := by
  induction qs generalizing m with
  | nil => exact h
  | cons q _ ih => exact ih (preserve h a q)

-- The unallocated shares are held by the service. Each side takes
-- from a different end, so starting/returning one cannot move the other.
def count (m : Machine S) (b j : Bool) := held (m.slot b) j
def pool (m : Machine S) (j : Bool) := 2 - (count m false j + count m true j)
def holder (m : Machine S) (j : Bool) (slot : Fin 2) : Option Bool :=
  if slot.val < count m false j then some false
  else if slot.val + count m true j ≥ 2 then some true else none

theorem conservation (h : Safe p base pol m) (j : Bool) :
    count m false j + count m true j + pool m j = 2 := by
  have e : count m false j + count m true j ≤ 2 := h.apart false j
  unfold pool
  omega

theorem issuedSlots (h : Safe p base pol m) (j : Bool) (u : Fin 2) :
    (holder m j u = some false ↔ u.val < count m false j) ∧
    (holder m j u = some true ↔ 2 ≤ u.val + count m true j) := by
  have e : count m false j + count m true j ≤ 2 := h.apart false j
  unfold holder
  split
  · simp_all; omega
  · split <;> simp_all <;> omega

theorem noDoubleWrite (h : Safe p base pol m) (b j : Bool) (full : count m b j = 2) :
    count m (!b) j = 0 := by
  have e : count m b j + count m (!b) j ≤ 2 := h.apart b j
  omega

theorem ordered (p : Provider S) (pol : Policy) (a : Permit) (q : Request)
    (m : Machine S) (j : Bool) :
    m.serial j ≤ (dispatch p pol a m q).1.serial j := by
  unfold dispatch
  split
  · split
    · exact Nat.le_refl _
    · simp [install,bump]; split <;> omega
  · exact Nat.le_refl _

theorem past (p : Provider S) (pol : Policy) (a : Permit) (q : Request)
    (m : Machine S) (old : q.stamp < m.serial q.who) (qs : List Request) :
    let n := feed p pol a m qs
    dispatch p pol a n q = (n,.blocked) := by
  induction qs generalizing m with
  | nil => simp [feed,dispatch,Nat.ne_of_lt old]
  | cons r _ ih => exact ih _ (Nat.lt_of_lt_of_le old (ordered p pol a r m q.who))

theorem once (p : Provider S) (pol : Policy) (a : Permit) (q : Request)
    (m : Machine S) (ok : (dispatch p pol a m q).2 ≠ .blocked) (qs : List Request) :
    let n := feed p pol a (dispatch p pol a m q).1 qs
    dispatch p pol a n q = (n,.blocked) := by
  apply past
  unfold dispatch at *
  split
  · rename_i e
    split
    · simp_all
    · simp [install,bump,e]
  · simp_all

-- If two checks just read the same snapshot, they can both succeed.
-- Checking on the committed successor blocks the second writer.
theorem conflict (p : Provider S) (pol : Policy) (m : Machine S) (a : Permit)
    (e : count m (!b) j > 0) (write : 2 ≤ demand x j) (n : Nat) :
    dispatch p pol a m ⟨b,n,.start x⟩ = (m,.blocked) := by
  have reject : admit m.mem.gen (pol b) (held (m.slot (!b))) x = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have bound := ((admitExact ..).mp yes).2.2 j
    unfold count at e
    omega
  cases q : m.slot b <;> simp [dispatch,q,localStep,reject]
end Research.K710

namespace Research.K710
open K78

-- Forget private storage only. Keep every reservation, continuation,
-- uncollected result, caller serial and permission cursor.
def abstractMem (p : Provider S) (w : StoreAt S) : StoreAt Heap :=
  ⟨p.view w.store,w.gen,w.time⟩
def project (p : Provider S) (m : Machine S) : Machine Heap :=
  ⟨abstractMem p m.mem,m.slot,m.serial⟩
def abstractDelta (p : Provider S) (d : Delta S) : Delta Heap :=
  ⟨abstractMem p d.after,d.slot,d.reply⟩
def abstractChange (p : Provider S) (d : Change S) : Change Heap :=
  ⟨abstractMem p d.mem,d.slot,d.event⟩

theorem tickSim (p : Provider S) (a : Permit) (w : StoreAt S) (r : Heap) (x : Src) :
    abstractDelta p (tick p a w r x) = tick direct a (abstractMem p w) r x := by
  cases x with
  | ret => simp [tick,abstractDelta,abstractMem,p.reads,direct]
  | ask c k =>
    change Cmd at c
    cases c with
    | peek => erw [tick,tick,p.reads]; rfl
    | put b t =>
      cases e : a w.time b <;> simp [tick,abstractDelta,abstractMem,p.writes,direct,e]

theorem localSim (p : Provider S) (a : Permit) (w : StoreAt S) (r f : Heap)
    (s : Phase) (op : Action) :
    (localStep p a w r f s op).map (abstractChange p) =
      localStep direct a (abstractMem p w) r f s op := by
  cases s <;> cases op <;> simp only [localStep] <;> try rfl
  · simp [abstractMem,abstractChange]; split <;> simp_all
  · rw [← tickSim]; rfl

theorem simulate (p : Provider S) (pol : Policy) (a : Permit) (m : Machine S) (q : Request) :
    let out := dispatch p pol a m q
    (project p out.1,out.2) = dispatch direct pol a (project p m) q := by
  simp only [dispatch,project,← localSim]
  split
  · cases localStep p a m.mem (pol q.who) (held (m.slot (!q.who))) (m.slot q.who) q.op <;> rfl
  · rfl

def trace (p : Provider S) (pol : Policy) (a : Permit) (m : Machine S) :
    List Request → List Event
  | [] => []
  | q :: qs => let d := dispatch p pol a m q; d.2 :: trace p pol a d.1 qs

theorem simulation (p : Provider S) (pol : Policy) (a : Permit) (m : Machine S)
    (qs : List Request) :
    project p (feed p pol a m qs) = feed direct pol a (project p m) qs ∧
    trace p pol a m qs = trace direct pol a (project p m) qs := by
  induction qs generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    have e := simulate p pol a m q
    have tail := ih (dispatch p pol a m q).1
    simp only [trace,feed,List.foldl_cons,← e] at *
    exact ⟨tail.1,congrArg (List.cons _) tail.2⟩

theorem swap {p : Provider S} {d : Provider T} {m : Machine S} {n : Machine T}
    (eq : project p m = project d n) (pol : Policy) (a : Permit) (qs : List Request) :
    project p (feed p pol a m qs) = project d (feed d pol a n qs) ∧
    trace p pol a m qs = trace d pol a n qs := by
  rw [(simulation p pol a m qs).1,(simulation d pol a n qs).1,
    (simulation p pol a m qs).2,(simulation d pol a n qs).2,eq]
  exact ⟨rfl,rfl⟩
end Research.K710

namespace Research.K710
open K78 K79

-- A peer may observe a different environment cursor, but retains its
-- continuation, receipt, command number, cell versions and protected data.
def Stable (p : Provider S) (b : Bool) (m n : Machine S) :=
  n.slot b = m.slot b ∧ n.serial b = m.serial b ∧
  ∀ j, 0 < count m b j →
    m.mem.gen j = n.mem.gen j ∧ p.view m.mem.store j = p.view n.mem.store j

theorem protectedCell (p : Provider S) (a : Permit) (w : StoreAt S)
    (mine : Phase) (op : Action) (cap busy : Heap)
    (tr : Tracks p base w) (v : Good w.gen mine) (sep : Separate (held mine) busy)
    (e : localStep p a w cap busy mine op = some d) (j : Bool) (pos : 0 < busy j) :
    w.gen j = d.mem.gen j ∧ p.view w.store j = p.view d.mem.store j := by
  cases mine <;> cases op <;> simp only [localStep] at e <;> try contradiction
  · split at e <;> cases e
    exact ⟨rfl,rfl⟩
  · cases e
    have z := sep j
    simp only [held] at z
    exact (progress p a w _ _ tr v.1 v.2).frame j (by omega)
  · cases e; exact ⟨rfl,rfl⟩

theorem peer (h : Safe p base pol m) (a : Permit) (q : Request) :
    Stable p (!q.who) m (dispatch p pol a m q).1 := by
  have same : Stable p (!q.who) m m := ⟨rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  unfold dispatch
  split
  · split
    · exact same
    · rename_i e
      refine ⟨by simp [install],by simp [install,bump],?_⟩
      exact protectedCell p a _ _ _ _ _ h.tracks (h.good _) (h.apart _) e
  · exact same

theorem keepsShare (h : Safe p base pol m) (a : Permit) (q : Request) (j : Bool) (u : Fin 2) :
    holder (dispatch p pol a m q).1 j u = some (!q.who) ↔ holder m j u = some (!q.who) := by
  have e := (peer h a q).1
  have old := issuedSlots h j u
  have fresh := issuedSlots (preserve h a q) j u
  cases b : !q.who
  · rw [b] at e
    rw [fresh.1,old.1]; simp only [count,e]
  · rw [b] at e
    rw [fresh.2,old.2]; simp only [count,e]

-- Public trace starts from an initialized service. A live service must
-- keep the same committed successor between requests.
def serve (p : Provider S) (pol : Policy) (a : Permit) (s : S) (qs : List Request) :=
  trace p pol a (init s) qs
end Research.K710
