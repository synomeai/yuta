import Yuta.Kernel_Walk

/-! An erased stack machine. Blocks share the stack with their caller.
The suffix below a block's operands holds the roots of its continuation.
Only live operands are emitted, in field order from the top of the stack. -/
namespace Yuta.Memory

inductive Value where
  | unit
  | ptr (addr : Nat)
  /-- A moved slot remembers its former address for diagnostics only. -/
  | moved (addr : Option Nat)
  deriving DecidableEq, Repr

abbrev linear := YutaUsage.Grant.linear
abbrev reuse := YutaUsage.Grant.reuse

@[simp] theorem index_ne_reuse : YutaUsage.Grant.index ≠ YutaUsage.Grant.reuse := by decide
@[simp] theorem linear_ne_index : YutaUsage.Grant.linear ≠ YutaUsage.Grant.index := by decide
@[simp] theorem mixed_ne_index : YutaUsage.Grant.mixed ≠ YutaUsage.Grant.index := by decide
@[simp] theorem reuse_ne_index : YutaUsage.Grant.reuse ≠ YutaUsage.Grant.index := by decide
@[simp] theorem linear_ne_reuse : YutaUsage.Grant.linear ≠ YutaUsage.Grant.reuse := by decide

structure Slot where
  mode : YutaUsage.Grant
  val : Value
  deriving DecidableEq, Repr

inductive Kind where
  | fn (param : YutaUsage.Grant) (body : Nat)
  | pair
  | node (family : String) (tag : Nat)
  deriving DecidableEq, Repr

structure Box where
  kind : Kind
  fields : List Slot
  /-- None means exclusive. A shared box records its outstanding references. -/
  refs : Option Nat := none
  deriving DecidableEq, Repr

abbrev Heap := List (Option Box)

inductive Fault where
  | freedRead (addr : Nat)
  | doubleFree (addr : Nat)
  | bounds
  | wrongKind
  | badMode
  deriving DecidableEq, Repr

inductive Op where
  | unit
  | swap
  /-- Move a linear slot or retain a reusable one. -/
  | load (index : Nat)
  | drop (index : Nat)
  | bind (mode : YutaUsage.Grant)
  | closure (param : YutaUsage.Grant) (body : Nat) (captures : List YutaUsage.Grant)
  | pack (left right : YutaUsage.Grant)
  | intro (family : String) (tag : Nat) (fields : List YutaUsage.Grant)
  | app
  | split (left right : YutaUsage.Grant)
  /-- Each arm gives a block and its live arity. Recursion dispatches on a child. -/
  | elim (family : String) (arms : List (Nat × Nat))
  deriving Repr

structure Program where
  entry : List Op
  blocks : List (List Op) := []

structure Frame where
  blocks : List (List Op)
  code : List Op
  stack : List Slot := []
  heap : Heap := []
  pending : List Value := []

inductive State where
  | active (frame : Frame)
  | done (heap : Heap) (result : Value)
  | failed (error : Fault)

def init (p : Program) : State := .active { blocks := p.blocks, code := p.entry }

abbrev Result := Except Fault

def read (h : Heap) (i : Nat) : Result Box :=
  match h[i]? with
  | none => .error .bounds
  | some none => .error (.freedRead i)
  | some (some b) => .ok b

def retain (h : Heap) : Value → Result Heap
  | .unit | .moved _ => .ok h
  | .ptr i => do
    let b ← read h i
    return h.set i (some { b with refs := some (b.refs.getD 1 + 1) })

/-- Remove one edge. Only the last edge transfers the contents. -/
def release (h : Heap) (i : Nat) : Result (Heap × Bool) := do
  match h[i]? with
  | none => throw .bounds
  | some none => throw (.doubleFree i)
  | some (some b) =>
    match b.refs with
    | none | some 1 => return (h.set i none, true)
    | some 0 => throw (.doubleFree i)
    | some (n+2) => return (h.set i (some { b with refs := some (n+1) }), false)

/-- Opening a shared box leaves the other owners' field edges in place. -/
abbrev Free := Nat → Result (Heap × Bool)

def unpackWith (free : Free) (h : Heap) (v : Value) : Result (Heap × Box) := do
  let .ptr i := v | throw .wrongKind
  let b ← read h i
  let (h,last) ← free i
  if last then return (h,b)
  return (← b.fields.foldlM (fun acc x => retain acc x.val) h, b)

def unpack (h : Heap) := unpackWith (release h) h

def alloc (s : Frame) (kind : Kind) (modes : List YutaUsage.Grant) : Result Frame := do
  let ms := modes.filter YutaUsage.Grant.live
  if s.stack.length < ms.length then throw .bounds
  let fields := ms.zipWith (fun m x => Slot.mk m x.val) s.stack
  return { s with
    heap := s.heap ++ [some ⟨kind,fields,none⟩]
    stack := ⟨linear,.ptr s.heap.length⟩ :: s.stack.drop ms.length }

def enter (s : Frame) (id : Nat) : Result Frame := do
  let some body := s.blocks[id]? | throw .bounds
  return { s with code := body ++ s.code }

def tomb : Value → Value
  | .ptr i => .moved (some i)
  | _ => .moved none

def executeWith (openBox : Value → Result (Heap × Box)) (s : Frame) (op : Op) : Result Frame := do
  match op with
  | .unit => return { s with stack := ⟨linear,.unit⟩ :: s.stack }
  | .swap =>
    let x::y::xs := s.stack | throw .bounds
    return { s with stack := y::x::xs }
  | .load i =>
    let some x := s.stack[i]? | throw .bounds
    let top := Slot.mk linear x.val
    if x.mode == reuse then
      return { s with heap := ← retain s.heap x.val, stack := top :: s.stack }
    if x.mode.runtime != .once then
      if let .moved (some j) := x.val then
        let _ ← read s.heap j
      throw .badMode
    return { s with stack := top :: s.stack.set i ⟨.index,tomb x.val⟩ }
  | .drop i =>
    let some x := s.stack[i]? | throw .bounds
    if x.mode != reuse && x.mode != .index then throw .badMode
    return { s with stack := s.stack.eraseIdx i, pending := x.val :: s.pending }
  | .bind m =>
    if !m.live then throw .badMode
    let x::xs := s.stack | throw .bounds
    return { s with stack := ⟨m,x.val⟩ :: xs }
  | .closure m id ms => alloc s (.fn m id) ms
  | .pack b c => alloc s .pair [b,c]
  | .intro k j ms => alloc s (.node k j) ms
  | .app | .split .. | .elim .. =>
    let x::xs := s.stack | throw .bounds
    let (heap,b) ← openBox x.val
    let next := { s with heap, stack := b.fields ++ xs }
    match op,b.kind with
    | .app,.fn m id =>
      if !m.live then return ← enter next id
      let arg::rest := xs | throw .bounds
      enter { next with stack := ⟨m,arg.val⟩ :: (b.fields ++ rest) } id
    | .split l r,.pair =>
      if b.fields.length != ([l,r].filter YutaUsage.Grant.live).length then throw .bounds
      return next
    | .elim k arms,.node l j =>
      if k != l then throw .wrongKind
      let some (id,arity) := arms[j]? | throw .bounds
      if b.fields.length != arity then throw .bounds
      enter next id
    | _,_ => throw .wrongKind

def execute (s : Frame) := executeWith (unpack s.heap) s

/-- Process one discarded edge before resuming the instruction stream. -/
def advanceWith (free : Free) (exec : Frame → Op → Result Frame) (s : Frame) : Result State := do
  match s.pending with
  | .unit :: rest | .moved _ :: rest => return .active { s with pending := rest }
  | .ptr i :: rest =>
    let (heap,last) ← free i
    let pending ← if last then do
        let b ← read s.heap i
        pure (b.fields.map Slot.val ++ rest)
      else pure rest
    return .active { s with heap, pending }
  | [] =>
    match s.code with
    | op::ops => return .active (← exec { s with code := ops } op)
    | [] =>
      let [x] := s.stack | throw .bounds
      return .done s.heap x.val

def advance (s : Frame) := advanceWith (release s.heap) execute s

def step : State → State
  | .active s => match advance s with
    | .ok t => t
    | .error e => .failed e
  | t => t

def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (step s)

end Yuta.Memory
