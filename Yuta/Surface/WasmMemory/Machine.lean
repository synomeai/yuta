import Yuta.Surface.Wasm

namespace Surface.Wasm.Memory

abbrev limit : Nat := 4294967296
abbrev page : Nat := 65536
abbrev modulus : Nat := 18446744073709551616
abbrev Word := Fin modulus
def word (v : Nat) : Word := ⟨v % modulus, Nat.mod_lt _ (by decide)⟩
-- Wasm.lean:498,573,601. Only the base is wrapped, before the static offset.
def addr (p i : Nat) := p % limit + 8*i

def put (f : Nat → α) (p : Nat) (v : α) := fun q => if q = p then v else f q

-- Byte addresses of aligned i64 slots. The last four fields are ghost state.
structure Heap where
  start : Nat
  base : Nat
  top : Nat
  entry : Nat
  pages : Nat
  sizes : List Nat
  mem : Nat → Word
  head : Nat → Nat
  width : Nat → Nat
  free : Nat → List Nat
  outside : Nat → Bool
  epoch : Nat → Nat

-- Wasm.lean:43,881-886,901,942-950. Image includes the packed table words.
def initial (count bytes : Nat) (sizes : List Nat) (image : Nat → Word) : Heap :=
  let d := dataStart count
  let t := (d + bytes + 7) / 8 * 8
  ⟨d,t,t,t,t/page+2,sizes,image,fun _ => 0,fun _ => 0,fun _ => [],
    fun _ => false,fun _ => 0⟩

-- Wasm.lean:699,707. Globals 1,2,4,5 belong to the row helpers.
def enter (s : Heap) := {s with entry := s.top}

inductive Fault where
  | empty | bounds | doubleFree | freedRead | freedWrite | borrowed | overflow
  | badSize | badHead | stale
  deriving BEq, Repr

inductive Result where
  | ok (heap : Heap) (value : Nat)
  | trap (heap : Heap)
  | violation (why : Fault)

-- Wasm.lean:721-736. The two grow attempts may fail independently.
structure Grow where
  extra : Bool := true
  exact : Bool := true

def capacity (g : Grow) (pages endPos : Nat) : Option Nat :=
  if endPos ≤ pages * page then some pages
  else if limit < endPos then none
  else
    let need := (endPos + 65535) / page
    let more := need + pages / 4
    if g.extra && more ≤ 65536 then some more
    else if g.exact then some need else none

def bump (s : Heap) (n pages : Nat) : Heap :=
  {s with top := s.top + 8*n, pages, width := put s.width s.top n}

-- n counts words. Monitor both the constant and the unsigned add.
def alloc (s : Heap) (n : Nat) (g : Grow := {}) : Result :=
  let e := s.top + 8*n
  if modulus ≤ e then .violation .overflow
  else if n = 0 then .violation .badSize
  else match capacity g s.pages e with
    | none => .trap {s with top := e}
    | some k => .ok (bump s n k) s.top

def valid (s : Heap) (p n : Nat) : Bool :=
  decide (0 < n ∧ s.width p = n ∧ s.base ≤ p ∧ p + 8*n ≤ s.top ∧
    p + 8*n ≤ s.pages*page ∧ p + 8*n ≤ limit ∧ p % 8 = 0)

-- Wasm.lean:533,537-540. Heads are indexed by registered width.
def push (s : Heap) (p n : Nat) : Heap :=
  {s with mem := put s.mem (addr p 0) (word (s.head n)), head := put s.head n p, free := put s.free n (p :: s.free n)}

def park (s : Heap) (p n : Nat) : Result :=
  if n ∉ s.sizes then .violation .badSize
  else if !valid s p n then .violation .bounds
  else if s.outside p then .violation .borrowed
  else if p ∈ s.free n then .violation .doubleFree
  else .ok (push s p n) p

-- Wasm.lean:546-547. Load the actual successor, not the ghost tail.
def takeHead (s : Heap) (n p : Nat) : Heap :=
  {s with head := put s.head n (s.mem (addr p 0)).val, free := put s.free n (s.free n).tail, epoch := put s.epoch p (s.epoch p + 1)}

def pop (s : Heap) (n : Nat) : Result :=
  let p := s.head n
  if n ∉ s.sizes then .violation .badSize
  else if p = 0 then .violation .empty
  else if !valid s p n then .violation .bounds
  else if (s.free n).head? ≠ some p then .violation .badHead
  else .ok (takeHead s n p) p

-- Wasm.lean:542-548. An empty list is normal here.
def spend (s : Heap) (n : Nat) (g : Grow := {}) : Result :=
  if n ∉ s.sizes then .violation .badSize
  else if s.head n = 0 then alloc s n g else pop s n

-- Wasm.lean:573,576. An access carries its ghost allocation epoch.
def load (s : Heap) (p i gen : Nat) : Result :=
  let n := s.width p
  if !valid s p n || i ≥ n then .violation .bounds
  else if p ∈ s.free n then .violation .freedRead
  else if gen ≠ s.epoch p then .violation .stale
  else .ok s (s.mem (addr p i)).val

-- Wasm.lean:601. Each store has its own address and i64 truncation.
def stores (m : Nat → Word) (p i : Nat) : List Nat → Nat → Word
  | [] => m
  | x::xs => stores (put m (addr p i) (word x)) p (i+1) xs

def write (s : Heap) (p gen : Nat) (xs : List Nat) : Result :=
  if !valid s p xs.length then .violation .bounds
  else if p ∈ s.free xs.length then .violation .freedWrite
  else if s.outside p then .violation .borrowed
  else if gen ≠ s.epoch p then .violation .stale
  else .ok {s with mem := stores s.mem p 0 xs} p

-- Wasm.lean:590-596,601. eligible combines slot, deep and pool.
def make (s : Heap) (eligible : Bool) (xs : List Nat) (g : Grow := {}) : Result :=
  match (if eligible && xs.length ∈ s.sizes then spend s xs.length g else alloc s xs.length g) with
  | .ok t p => write t p (t.epoch p) xs
  | r => r

-- Wasm.lean:580-589,648-653. Site matching is performed by the caller.
def reclaim (s : Heap) (p : Nat) (w : Option Nat) : Result :=
  if p < s.entry then .ok s p else
    match w with
    | some n => park s p n
    | none => .ok s p

def tagWidth (ws : List Nat) (j : Nat) : Option Nat :=
  match (ws.filter (· > 0)).eraseDups with
  | [n] => some n
  | _ => ws[j]?.filter (· > 0)

def tag (s : Heap) (p gen : Nat) (ws : List Nat) : Result :=
  match (if p < s.start then Result.ok s p else load s p 0 gen) with
  | .ok _ j =>
    match reclaim s p (tagWidth ws j) with
    | .ok t _ => .ok t j
    | r => r
  | r => r

-- Wasm.lean:648-653 after a successful call. Lines 666-668 have no park.
def callPtr (s : Heap) (p : Nat) (ws : List Nat) :=
  reclaim s p (match ws with | [n] => some n | _ => none)

-- Wasm.lean:708-709. Local zero is the frame, not the null pointer.
def resume (s : Heap) (localZero n : Nat) := park s localZero n

end Surface.Wasm.Memory
