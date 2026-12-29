import Yuta.Surface.WasmMemory.Reset
import Yuta.Surface.Pool

namespace Surface.Wasm.Memory.Path

-- A slot number is in words. The snapshot is only used in proofs.
structure Ticket where
  tag : Nat
  root : Nat
  arm : Nat
  ptr : Nat
  gen : Nat
  before : Nat → Word
  fields : Option (List (Nat × Nat)) := none

structure State where
  heap : Heap
  val : Nat → Nat := fun _ => 0
  gen : Nat → Nat := fun _ => 0
  tickets : List Ticket := []

def barrier (s : State) : State := {s with tickets := []}

-- Pool.arm: only the matching switch may activate a pending ticket.
def slots (info : IR.Info) (tag j : Nat) :=
  info.fields.filterMap fun (v,t,a,i) =>
    if t == tag && a == j then some (v,i+1) else none

def activate (info : IR.Info) (tag j : Nat) (x : Ticket) : Ticket :=
  if x.fields.isNone && x.tag == tag && x.arm == j then
    {x with fields := some (slots info tag j)}
  else x

def arm (info : IR.Info) (s : State) (w : Operand) (j : Nat) : State :=
  match w with
  | .const _ => s
  | .var v => {s with tickets := s.tickets.map (activate info v j)}

def allows (x : Ticket) (v root p gen i : Nat) : Bool :=
  x.root == root && x.ptr == p && x.gen == gen && 0 < i &&
    x.fields.any (·.contains (v,i))

-- Only the freedRead branch can use an arm. Check the old epoch again:
-- the ordinary load reports a freed cell before checking its generation.
def read (s : State) (v root i : Nat) : Result :=
  let p := s.val root
  let g := s.gen root
  match load s.heap p i g with
  | .violation .freedRead =>
    if g ≠ s.heap.epoch p then .violation .stale
    else if s.tickets.any (fun x => allows x v root p g i) then
      .ok s.heap (s.heap.mem (addr p i)).val
    else .violation .freedRead
  | r => r

def bind (s : State) (v value gen : Nat) :=
  {s with val := put s.val v value, gen := put s.gen v gen}

-- Only a successful tag that actually parked a box issues a ticket.
def afterTag (s : State) (t : Heap) (v root j : Nat) (ws : List Nat) : State :=
  let p := s.val root
  let x : Ticket := ⟨v,root,j,p,s.gen root,s.heap.mem,none⟩
  let issue := decide (s.heap.entry ≤ p) && (tagWidth ws j).isSome
  bind {s with heap := t, tickets := if issue then x :: s.tickets else s.tickets} v j 0

inductive Stop where
  | trap (heap : Heap)
  | violation (fault : Fault)
  | fuel
  | unsupported

abbrev RunM := Except Stop

def next (r : Result) (f : Heap → Nat → State) : RunM State :=
  match r with
  | .ok t v => .ok (f t v)
  | .trap t => .error (.trap t)
  | .violation e => .error (.violation e)

def openTag (s : State) (v root : Nat) (ws : List Nat) :=
  next (tag s.heap (s.val root) (s.gen root) ws) fun t j => afterTag s t v root j ws

def build (s : State) (v : Nat) (xs : List Nat) (g : Grow) :=
  next (make s.heap true xs g) fun t p =>
    bind {barrier s with heap := t} v p (t.epoch p)

end Surface.Wasm.Memory.Path
