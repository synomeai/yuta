import Init

/-! Single heap, exclusive whole cells, sequential transitions. Logical
    generations and ownership maps are ghost state. No kernel imports. -/
namespace Research.Ownership

abbrev Addr := Nat
abbrev Gen := Nat
structure Cell where
  gen : Gen
  value : Option Nat
  deriving DecidableEq, Repr

abbrev Heap := Addr → Cell
abbrev Rights := Addr → Option Gen

def put {α : Type} (m : Addr → α) (p : Addr) (v : α) : Addr → α :=
  fun i => if i = p then v else m i

/-- A set of addresses held locally, without choosing their generations. -/
def HoldsAll (a : Rights) (B : Addr → Prop) := ∀ i, B i → ∃ k, a i = some k

theorem HoldsAll.remove {a : Rights} {B C : Addr → Prop} {p : Addr}
    (own : HoldsAll a B) (sub : ∀ i, C i → B i) (away : ¬ C p) :
    HoldsAll (put a p none) C := by
  intro i hit
  have ne : i ≠ p := by rintro rfl; contradiction
  simpa [put,ne] using own i (sub i hit)

def empty : Heap := fun _ => ⟨0,none⟩
def noneHeld : Rights := fun _ => none
def ticket (p : Addr) (g : Gen) := put noneHeld p (some g)
def active (h : Heap) (p : Addr) := (h p).value.map fun _ => (h p).gen

-- Every live address is assigned to exactly one side with the current tag.
def Join (a b out : Rights) : Prop :=
  ∀ p, (a p = none ∧ b p = out p) ∨ (b p = none ∧ a p = out p)

def Valid (h : Heap) (localPart frame : Rights) := Join localPart frame (active h)

section
variable {h : Heap} {a b c f : Rights} {p q : Addr} {g j : Gen} {v w : Nat}

theorem initial : Valid empty noneHeld noneHeld := fun _ => .inl ⟨rfl,rfl⟩

theorem Join.comm (s : Join a b c) : Join b a c := fun i => (s i).symm

theorem Join.exclusive (s : Join a b c) (l : a p = some g) : b p = none ∧ c p = some g := by
  rcases s p with ⟨z,_⟩ | ⟨z,u⟩
  · rw [z] at l; contradiction
  · exact ⟨z,u.symm.trans l⟩

/-- The other side holds the entire remainder at an unclaimed address. -/
theorem Join.remaining (s : Join a b c) (vacant : a p = none) : b p = c p :=
  (s p).elim And.right fun side => side.1.trans (vacant.symm.trans side.2)

theorem Join.absent (s : Join a b c) (empty : c p = none) : a p = none :=
  (s p).elim And.left fun side => side.2.trans empty

/-- A free cell has no ticket on either side of a valid split. -/
theorem Valid.vacant_iff (v : Valid h a f) : (h p).value = none ↔ a p = none ∧ f p = none := by
  exact Option.map_eq_none_iff.symm.trans
    (show active h p = none ↔ _ from
      ⟨fun e => ⟨v.absent e,v.comm.absent e⟩,fun ⟨l,r⟩ => (v.remaining l).symm.trans r⟩)

theorem noDouble (s : Join a b c) (l : a p = some g) (r : b p = some j) : False := by
  rw [(s.exclusive l).1] at r; contradiction

theorem Join.distinct (s : Join a b c) (l : a p = some g) (r : b q = some j) : p ≠ q :=
  fun e => noDouble s l (e.symm ▸ r)

/-- Updating one side at an unclaimed address leaves the other side intact. -/
theorem Join.update (s : Join a b c) (vacant : b p = none) (val : Option Gen) :
    Join (put a p val) b (put c p val) := by
  intro i
  by_cases eq : i = p
  · subst i; exact .inr ⟨vacant,by simp [put]⟩
  · simpa [put,eq] using s i

/-- Move the two disjoint parts of a frame to either side of the same heap. -/
theorem Join.regroup {a b f c total : Rights} (v : Join a b total) (j : Join c f b) :
    ∃ e, Join a f e ∧ Join c e total := by
  refine ⟨fun i => if a i = none then f i else a i,?_,?_⟩
  all_goals
    intro i
    rcases v i with ⟨x,y⟩|⟨x,y⟩ <;> rcases j i with ⟨z,t⟩|⟨z,t⟩ <;> grind

theorem Join.unique {d : Rights} (x : Join a b c) (y : Join a b d) : c = d := by
  funext i
  rcases x i with ⟨z,t⟩|⟨z,t⟩
  · exact t.symm.trans (y.remaining z)
  · exact t.symm.trans (y.comm.remaining z)

theorem Join.assoc {a b c ab bc total : Rights}
    (x : Join a b ab) (y : Join b c bc) (z : Join ab c total) : Join a bc total := by
  obtain ⟨e,j,v⟩ := z.comm.regroup x
  rw [y.unique j.comm]
  exact v

-- A reusable way to mint a ticket in any frame is inconsistent.
theorem noMint (p : Addr) (g : Gen) : ¬ (∀ h f, Valid h noneHeld f →
    Valid h (ticket p g) f) := by
  intro mint
  have s := mint empty noneHeld initial
  have l : ticket p g p = some g := by simp [ticket,put]
  have bad : none = some g := (Join.exclusive s l).2
  contradiction

-- Pure logical separation of two exact fragments.
def Sep (P Q : Rights → Prop) (r : Rights) :=
  ∃ a b, Join a b r ∧ P a ∧ Q b

def Own (p : Addr) (g : Gen) (r : Rights) := r = ticket p g

theorem Sep.tickets (s : Sep (Own p g) (Own q j) a) :
    p ≠ q ∧ a p = some g ∧ a q = some j := by
  obtain ⟨_,_,join,rfl,rfl⟩ := s
  have hp : ticket p g p = some g := by simp [ticket,put]
  have hq : ticket q j q = some j := by simp [ticket,put]
  exact ⟨join.distinct hp hq,(join.exclusive hp).2,(join.comm.exclusive hq).2⟩

def Joinable (a b : Rights) := ∃ c, Join a b c

theorem Joinable.iff_disjoint (a b : Rights) : Joinable a b ↔ ∀ p, a p = none ∨ b p = none := by
  constructor
  · rintro ⟨c,h⟩ p; exact (h p).imp And.left And.left
  · intro h; refine ⟨fun p => if a p = none then b p else a p,?_⟩
    intro p; by_cases e : a p = none
    · exact .inl ⟨e,by simp [e]⟩
    · exact .inr ⟨(h p).resolve_left e,by simp [e]⟩

/-- A single ticket tests precisely the absence of a local owner. -/
theorem Joinable.ticket_iff : Joinable a (ticket p g) ↔ a p = none := by
  rw [Joinable.iff_disjoint]
  constructor
  · intro h; exact (h p).resolve_right (by simp [ticket,put])
  · intro z i; by_cases e : i = p <;> simp [ticket,put,noneHeld,e,z]

-- Generations do not allow two owners at one address.
theorem compatible : (∃ r, Sep (Own p g) (Own q j) r) ↔ p ≠ q := by
  refine ⟨fun ⟨_,s⟩ => s.tickets.1,fun ne => ?_⟩
  have h : Joinable (ticket p g) (ticket q j) :=
    Joinable.ticket_iff.mpr (by simp [ticket,put,noneHeld,Ne.symm ne])
  exact h.imp fun _ s => ⟨_,_,s,rfl,rfl⟩

-- Transfer the whole ticket from one component to another; the heap stays put.
theorem transfer (s : Join a f c) (l : a p = some g) :
    Join (put a p none) (put f p (some g)) c := by
  intro i
  by_cases e : i = p
  · subst i
    exact .inl ⟨by simp [put],by simp [put,(Join.exclusive s l).2]⟩
  · simpa [put,e] using s i

private theorem active_put (h : Heap) (p : Addr) (x : Cell) :
    active (put h p x) = put (active h) p (x.value.map fun _ => x.gen) := by
  funext i
  by_cases e : i = p <;> simp [active,put,e]

-- The allocator inspects the current heap. It never assumes a free address.
def alloc (h : Heap) (a : Rights) (p : Addr) (v : Nat) : Option (Heap × Rights) :=
  if (h p).value.isSome then none
  else some (put h p ⟨(h p).gen,some v⟩, put a p (some (h p).gen))

theorem alloc_iff : alloc h a p v = some (h',b) ↔
    (h p).value = none ∧ put h p ⟨(h p).gen,some v⟩ = h' ∧
      put a p (some (h p).gen) = b := by
  cases e : (h p).value <;> simp [alloc,e]

theorem allocValid (s : Valid h a f) (ok : alloc h a p v = some (h',b)) :
    Valid h' b f ∧ b p = some (h p).gen ∧ (h' p).value = some v ∧
    (∀ i, i ≠ p → h' i = h i ∧ b i = a i) := by
  obtain ⟨hv,rfl,rfl⟩ := alloc_iff.mp ok
  refine ⟨?_,by simp [put],by simp [put],fun i e => by simp [put,e]⟩
  rw [Valid,active_put]
  exact s.update (s.vacant_iff.mp hv).2 _

theorem noReissue (ok : alloc h a p v = some (h',b)) : alloc h' b p w = none := by
  obtain ⟨_,rfl,rfl⟩ := alloc_iff.mp ok
  simp [alloc,put]

theorem current (s : Valid h a f) (l : a p = some g) :
    (h p).gen = g ∧ ∃ v, (h p).value = some v := by
  have r := (Join.exclusive s l).2
  unfold active at r
  cases hv : (h p).value with
  | none => simp [hv] at r
  | some v => exact ⟨by simpa [hv] using r, v,rfl⟩

-- The caller discharges l from its own part; a frame ticket cannot be used.
def free (h : Heap) (p : Addr) := put h p ⟨(h p).gen + 1,none⟩

theorem release (s : Valid h a f) (l : a p = some g) :
    Valid (free h p) (put a p none) f := by
  rw [Valid,free,active_put]
  exact Join.update s (s.exclusive l).1 _

theorem reuse (s : Valid h a f) (l : a p = some g)
    (ok : alloc (free h p) (put a p none) p v = some (h',b)) :
    Valid h' b f ∧ b p = some (g+1) ∧ b p ≠ some g := by
  obtain ⟨inv,r,_⟩ := allocValid (release s l) ok
  simp [free,put,(current s l).1] at r
  exact ⟨inv,r,by simp [r]⟩

def write (h : Heap) (p : Addr) (v : Nat) := put h p ⟨(h p).gen,some v⟩

theorem writeValid (s : Valid h a f) (l : a p = some g) (v : Nat) :
    Valid (write h p v) a f := by
  intro i
  by_cases e : i = p
  · subst i
    exact .inr ⟨(Join.exclusive s l).1,by simp [write,put,active,l,(current s l).1]⟩
  · simpa [write,put,e,active] using s i

-- Swap moves only the data, never the generations or authority.
def exchange (h : Heap) (p q : Addr) :=
  put (put h p ⟨(h p).gen,(h q).value⟩) q ⟨(h q).gen,(h p).value⟩

theorem exchangeWrites (s : Valid h a f) (l : a p = some g) (r : a q = some j)
    (ne : p ≠ q) : ∃ v w, exchange h p q = write (write h p w) q v := by
  obtain ⟨_,v,hv⟩ := current s l
  obtain ⟨_,w,hw⟩ := current s r
  exact ⟨v,w,by simp [exchange,write,hv,hw]; simp [put,Ne.symm ne]⟩

theorem swapValid (s : Valid h a f) (l : a p = some g) (r : a q = some j)
    (ne : p ≠ q) :
    Valid (exchange h p q) a f ∧
    (exchange h p q p).value = (h q).value ∧
    (exchange h p q q).value = (h p).value ∧
    (∀ i, i ≠ p → i ≠ q → exchange h p q i = h i) := by
  obtain ⟨v,w,eq⟩ := exchangeWrites s l r ne
  refine ⟨?_,by simp [exchange,put,ne],by simp [exchange,put],
    fun i x y => by simp [exchange,put,x,y]⟩
  rw [eq]
  exact writeValid (writeValid s l w) r v

-- Use a separating precondition to discharge aliasing without an extra
-- user-facing inequality. The rest of the heap can be arbitrary.
theorem swapSeparated (s : Valid h a f) (pre : Sep (Own p g) (Own q j) a) :
    Valid (exchange h p q) a f ∧ (exchange h p q p).value = (h q).value ∧
    (exchange h p q q).value = (h p).value ∧
    (∀ i, i ≠ p → i ≠ q → exchange h p q i = h i) := by
  obtain ⟨ne,l,r⟩ := pre.tickets
  exact swapValid s l r ne

-- The two results of replaying the same snapshot each validate in isolation.
-- They cannot both be used as fragments of a single valid world.
theorem replay (p : Addr) (v : Nat) :
    ∃ h a, alloc empty noneHeld p v = some (h,a) ∧ Valid h a noneHeld ∧
      (∀ b, ¬ Join a a b) := by
  have ok : alloc empty noneHeld p v =
      some (put empty p ⟨0,some v⟩,ticket p 0) := rfl
  obtain ⟨inv,l,_⟩ := allocValid initial ok
  exact ⟨_,_,ok,inv,fun _ j => noDouble j l l⟩

end

-- Legal transitions of a client with fixed external frame. Transfers between
-- clients are handled separately by transfer, since they change that split.
inductive Step : Heap → Rights → Heap → Rights → Prop where
  | issue : alloc h a p v = some (h',b) → Step h a h' b
  | store : a p = some g → Step h a (write h p v) a
  | dispose : a p = some g → Step h a (free h p) (put a p none)
  | swap : a p = some g → a q = some j → p ≠ q → Step h a (exchange h p q) a

inductive Trace : Heap → Rights → Heap → Rights → Prop where
  | done : Trace h a h a
  | more : Step h a h' b → Trace h' b h'' c → Trace h a h'' c

variable {h : Heap} {a b f : Rights} {p : Addr} {g : Gen}
theorem preserves (one : Step h a h' b) (s : Valid h a f) :
    Valid h' b f ∧ (∀ i k, f i = some k → h' i = h i) ∧
    (∀ i, (h i).gen ≤ (h' i).gen) := by
  cases one with
  | @issue _ _ p _ _ _ ok =>
    obtain ⟨inv,l,_,rest⟩ := allocValid s ok
    refine ⟨inv,fun i k r => (rest i (inv.comm.distinct r l)).1,?_⟩
    intro i
    by_cases e : i = p
    · subst i; exact Nat.le_of_eq (current inv l).1.symm
    · rw [(rest i e).1]; exact Nat.le_refl _
  | @store _ _ _ p _ l | @dispose _ _ _ p l =>
    refine ⟨by first | exact writeValid s l _ | exact release s l,?_,?_⟩
    · intro i k r
      simp [write,free,put,s.comm.distinct r l]
    · intro i; by_cases e : i = p <;> simp [write,free,put,e]
  | @swap _ _ _ p q _ l r ne =>
    obtain ⟨inv,_,_,rest⟩ := swapValid s l r ne
    refine ⟨inv,fun i _ t => rest i (s.comm.distinct t l) (s.comm.distinct t r),?_⟩
    intro i
    by_cases ip : i = p <;> by_cases iq : i = q <;> simp [exchange,put,ip,iq,ne]

theorem traceValid (run : Trace h a h' b) (s : Valid h a f) :
    Valid h' b f ∧ (∀ i k, f i = some k → h' i = h i) ∧
    (∀ i, (h i).gen ≤ (h' i).gen) := by
  induction run with
  | done => exact ⟨s,fun _ _ _ => rfl,fun _ => Nat.le_refl _⟩
  | more one _ ih =>
    obtain ⟨inv,untouched,mono⟩ := preserves one s
    obtain ⟨final,still,later⟩ := ih inv
    exact ⟨final,fun i k r => (still i k r).trans (untouched i k r),
      fun i => Nat.le_trans (mono i) (later i)⟩

/-- If a generation agrees at both ends, it agrees at every intermediate cut. -/
theorem Trace.genBetween {mid last : Heap} {c : Rights}
    (pre : Trace h a mid b) (post : Trace mid b last c) (s : Valid h a f)
    (same : (last p).gen = (h p).gen) : (mid p).gen = (h p).gen := by
  obtain ⟨ok,_,lo⟩ := traceValid pre s
  exact Nat.le_antisymm (Nat.le_trans ((traceValid post ok).2.2 p) (Nat.le_of_eq same)) (lo p)

theorem neverRevived (s : Valid h a f) (l : a p = some g)
    (run : Trace (free h p) (put a p none) h' b) :
    active h' p ≠ some g := by
  have later := (traceValid run (release s l)).2.2 p
  simp [free,put,(current s l).1] at later
  unfold active
  cases (h' p).value <;> simp
  exact Nat.ne_of_gt later

end Research.Ownership
