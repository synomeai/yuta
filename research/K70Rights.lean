import Init

namespace Research.K70.Rights

structure Key where
  world : Nat
  address : Nat
  generation : Nat
  epoch : Nat
  deriving DecidableEq

def next (k : Key) := { k with epoch := k.epoch + 1 }

inductive Role | owner | left | right deriving DecidableEq
structure Ticket where
  key : Key
  role : Role
  deriving DecidableEq

def weight (t : Ticket) : Nat := if t.role = .owner then 2 else 1
def fits (held outside : Nat) := held + outside ≤ 2

theorem exclusive (t : Ticket) (k : Key) (frame : Nat) :
    ¬ fits (weight ⟨k,.owner⟩ + weight t) frame := by
  simp [fits,weight]; split <;> omega

structure Cell where
  key : Key
  lent : Bool
  value : Nat

def start (c : Cell) (o : Ticket) : Option (Cell × Ticket × Ticket) :=
  if !c.lent && decide (o = ⟨c.key,.owner⟩) then
    some ({ c with lent := true }, ⟨c.key,.left⟩, ⟨c.key,.right⟩)
  else none

def read (c : Cell) (t : Ticket) : Option (Nat × Ticket) :=
  if c.lent ∧ t.key = c.key ∧ t.role ≠ .owner then some (c.value,t) else none

def write (c : Cell) (o : Ticket) (v : Nat) : Option Cell :=
  if !c.lent && decide (o = ⟨c.key,.owner⟩) then some { c with value := v } else none

def finish (c : Cell) (l r : Ticket) : Option (Cell × Ticket) :=
  if c.lent ∧ l = ⟨c.key,.left⟩ ∧ r = ⟨c.key,.right⟩ then
    some (⟨next c.key,false,c.value⟩,⟨next c.key,.owner⟩)
  else none

theorem cycle (k : Key) (v w frame : Nat) :
    let o : Ticket := ⟨k,.owner⟩
    let l : Ticket := ⟨k,.left⟩
    let r : Ticket := ⟨k,.right⟩
    let c : Cell := ⟨k,true,v⟩
    start ⟨k,false,v⟩ o = some (c,l,r) ∧
    read c l = some (v,l) ∧ read c r = some (v,r) ∧
    (∀ t, write c t w = none) ∧
    (fits (weight o) frame ↔ fits (weight l + weight r) frame) ∧
    finish c l r = some (⟨next k,false,v⟩,⟨next k,.owner⟩) ∧
    write ⟨next k,false,v⟩ ⟨next k,.owner⟩ w = some ⟨next k,false,w⟩ := by
  simp [start,read,write,weight,finish]

theorem matching {c : Cell} {l r : Ticket} {out}
    (ok : finish c l r = some out) :
    l.key = c.key ∧ r.key = c.key ∧ l ≠ r := by
  unfold finish at ok
  split at ok
  · rename_i h
    simp [h.2.1,h.2.2]
  · contradiction

-- A sum check alone cannot authenticate two fragments.
example (k : Key) (v : Nat) :
    let l : Ticket := ⟨k,.left⟩
    fits (weight l + weight l) 0 ∧ finish ⟨k,true,v⟩ l l = none := by
  simp [fits,weight,finish]

theorem stale (k : Key) (v : Nat) :
    (next k).address = k.address ∧ (next k).generation = k.generation ∧
    read ⟨next k,true,v⟩ ⟨k,.left⟩ = none ∧
    finish ⟨next k,true,v⟩ ⟨k,.left⟩ ⟨next k,.right⟩ = none := by
  have h : k ≠ next k := by
    intro e
    have q := congrArg Key.epoch e
    simp [next] at q
  simp [read,finish,h]; try exact ⟨rfl,rfl⟩

-- Independent writable regions within one allocation.
structure Region where
  key : Key
  lo : Nat
  hi : Nat
  deriving DecidableEq

def inside (a : Region) (i : Nat) := a.lo ≤ i ∧ i < a.hi
def splitAt (a : Region) (m : Nat) : Option (Region × Region) :=
  if a.lo ≤ m ∧ m ≤ a.hi then some ({ a with hi := m },{ a with lo := m }) else none

def stitch (l r : Region) : Option Region :=
  if l.key = r.key ∧ l.lo ≤ l.hi ∧ l.hi = r.lo ∧ r.lo ≤ r.hi then
    some { l with hi := r.hi } else none

theorem partition {a l r : Region} {m : Nat} (h : splitAt a m = some (l,r)) :
    stitch l r = some a ∧
    ∀ i, (inside a i ↔ inside l i ∨ inside r i) ∧ ¬ (inside l i ∧ inside r i) := by
  unfold splitAt at h
  split at h
  · cases h
    rename_i h
    constructor
    · simp [stitch,h.1,h.2]
    · intro i; simp only [inside]; omega
  · contradiction

def store (heap : Nat → Nat) (i v : Nat) := fun j => if j = i then v else heap j

theorem independent {a l r : Region} {m i j : Nat} (h : splitAt a m = some (l,r))
    (left : inside l i) (right : inside r j) (heap : Nat → Nat) (v w : Nat) :
    store heap i v j = heap j ∧
    store (store heap i v) j w = store (store heap j w) i v := by
  have ne : j ≠ i := by
    rintro rfl
    exact ((partition h).2 _).2 ⟨left,right⟩
  constructor
  · simp [store,ne]
  · funext x
    unfold store
    split <;> split <;> first | rfl | omega

theorem rejectOverlap (l r : Region) (h : r.lo < l.hi) : stitch l r = none := by
  simp [stitch, Nat.ne_of_gt h]

theorem rejectForeign (l r : Region) (h : l.key ≠ r.key) : stitch l r = none := by
  simp [stitch,h]

-- A closed inventory for one cell; two clients can each hold one reader.
-- Only successful transitions of the protocol can change this inventory.
def inventory (c : Cell) : List Ticket :=
  if c.lent then [⟨c.key,.left⟩,⟨c.key,.right⟩] else [⟨c.key,.owner⟩]

inductive Step : Cell → Cell → Prop
  | lend : start c o = some (d,l,r) → Step c d
  | observe : read c t = some (v,u) → Step c c
  | update : write c o v = some d → Step c d
  | close : finish c l r = some (d,o) → Step c d

theorem validStep {c d : Cell} (h : Step c d) :
    d.key.world = c.key.world ∧ d.key.address = c.key.address ∧
    d.key.generation = c.key.generation ∧ c.key.epoch ≤ d.key.epoch ∧
    (c.lent = true → c.value = d.value) := by
  cases h with
  | observe => simp
  | lend e =>
    unfold start at e
    split at e <;> cases e
    simp
  | update e =>
    unfold write at e
    split at e
    · cases e
      rename_i h
      simp at h
      simp [h.1]
    · contradiction
  | close e =>
    unfold finish at e
    split at e <;> cases e
    simp [next]

theorem cannotReadAndWrite (c : Cell) (r o : Ticket) (v : Nat) :
    read c r = none ∨ write c o v = none := by
  cases h : c.lent <;> simp [h,read,write]

theorem inventoryExact (c : Cell) :
    (inventory c).Nodup ∧ ((inventory c).map weight).sum = 2 ∧
    (∀ t ∈ inventory c, t.key = c.key) := by
  cases h : c.lent <;> simp [inventory,h,weight]

end Research.K70.Rights
