import Yuta.Kernel.OneContext.Walk

/-! An erased stack machine. Blocks share the stack with their caller.
The suffix below a block's operands holds the roots of its continuation.
Only live operands are emitted, in field order from the top of the stack. -/
namespace Yuta.Memory
open YutaUsage (Mode)

inductive Value where
  | unit
  | ptr (addr : Nat)
  /-- A moved slot remembers its former address for diagnostics only. -/
  | moved (addr : Option Nat)
  deriving DecidableEq, Repr

abbrev linear := Mode.pass .linear
abbrev reuse := Mode.pass .reuse

structure Slot where
  mode : Mode
  val : Value
  deriving DecidableEq, Repr

inductive Kind where
  | fn (param : Mode) (body : Nat)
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
  | bind (mode : Mode)
  | closure (param : Mode) (body : Nat) (captures : List Mode)
  | pack (left right : Mode)
  | intro (family : String) (tag : Nat) (fields : List Mode)
  | app
  | split (left right : Mode)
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

def alloc (s : Frame) (kind : Kind) (modes : List Mode) : Result Frame := do
  let ms := modes.filter Mode.live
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
    if x.mode != linear then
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
      if b.fields.length != ([l,r].filter Mode.live).length then throw .bounds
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

namespace Examples

-- A pair with an erased left field contains just the right-hand closure.
private def tiny : Program :=
  ⟨[.closure .index 0 [], .pack .index linear, .split .index linear, .app,
    .elim "Bit" [(1,0)]], [[.intro "Bit" 0 []], [.unit]]⟩

#guard match run 2 (init tiny) with
  | .active s => s.heap[1]? == some (some ⟨.pair,[⟨linear,.ptr 0⟩],none⟩)
  | _ => false
#guard match run 3 (init tiny) with
  | .active s => s.heap[1]? == some none && s.stack == [⟨linear,.ptr 0⟩]
  | _ => false
#guard match run 8 (init tiny) with
  | .done [none,none,none] .unit => true
  | _ => false

-- A linear argument and its reusable source both point to the same box.
private def aliasing : Program :=
  ⟨[.closure .index 0 [], .bind reuse, .load 0, .closure linear 1 [], .app,
    .app, .drop 1], [[.unit], []]⟩
#guard match run 5 (init aliasing) with
  | .active s => s.stack == [⟨linear,.ptr 0⟩,⟨reuse,.ptr 0⟩] &&
      (s.heap[0]?.join.bind Box.refs) == some 2
  | _ => false
#guard match run 10 (init aliasing) with
  | .done [none,none] .unit => true
  | _ => false

-- Give two linear consumers the same exclusive slot without retaining it.
private def duplicated : Frame :=
  { blocks := [[]], code := [.app,.app], heap := [some ⟨.fn .index 0,[],none⟩],
    stack := [⟨linear,.ptr 0⟩,⟨linear,.ptr 0⟩] }
#guard match run 2 (.active duplicated) with
  | .failed (.freedRead 0) => true
  | _ => false
#guard match run 2 (.active { duplicated with pending := [.ptr 0,.ptr 0] }) with
  | .failed (.doubleFree 0) => true
  | _ => false
#guard match run 2 (init ⟨[.unit,.split linear linear],[]⟩) with
  | .failed .wrongKind => true
  | _ => false
#guard match run 2 (init ⟨[.pack .index .index,.split linear linear],[]⟩) with
  | .failed .bounds => true
  | _ => false

-- Dropping an unused reusable closure also releases its capture.
#guard match run 8 (init ⟨[.intro "Bit" 0 [], .closure .index 0 [reuse],
    .bind reuse, .drop 0, .unit], [[]]⟩) with
  | .done [none,none] .unit => true
  | _ => false

-- Exercise the actual kernel decision on well-typed lambda bodies.
open UK2 OneContext
private def empty : Fams := { sig := {} }
private def accepts (m : Module empty) (t a : Expr) : Bool :=
  @decide _ (termR Param.Declared.nil.ready m.known t a)
private def identTy := Expr.pi .once linear (.univ 1) (.univ 1)
private def ident := Expr.lam .once linear (.univ 1) (.var 0)
private def twice (a : Expr) := Expr.sigma linear linear a a
private def dup (a : Expr) := Expr.pack (twice a) (.var 0) (.var 0)

#guard accepts .empty ident identTy
#guard !accepts .empty (.lam .once linear (.univ 1) (.univ 0)) identTy
#guard !accepts .empty (.lam .once linear (.univ 1) (dup (.univ 1)))
  (.pi .once linear (.univ 1) (twice (.univ 1)))
#guard accepts .empty (.lam .once reuse (.univ 1) (.univ 0))
  (.pi .once reuse (.univ 1) (.univ 1))
#guard accepts .empty (.lam .once reuse (.univ 1) (dup (.univ 1)))
  (.pi .once reuse (.univ 1) (twice (.univ 1)))

-- A definition is substituted at each use, even at a non-copyable type.
#guard match (Module.empty (D := empty)).push Param.Declared.nil.ready
    ⟨reuse,identTy,some ident⟩ with
  | some m => accepts m (dup identTy) (twice identTy)
  | none => false

end Examples
end Yuta.Memory
