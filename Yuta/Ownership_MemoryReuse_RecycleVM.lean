import Yuta.Ownership_MemoryReuse_Store
import Yuta.Ownership_MemoryReuse_Transfer

namespace Yuta.Memory.Recycling
open Model
abbrev Pool := {s : Store // s.Valid}
def Pool.view (s : Pool) := s.val.view
def Pool.get (s : Pool) (i : Nat) : Option (Option Box) :=
  if i < s.val.next then some (Store.lookup i s.val.slots) else none
def Pool.set (s : Pool) (i : Nat) (b : Option Box) : Pool :=
  ⟨s.val.put i b, Store.valid_put s.property i b⟩
def Pool.push (s : Pool) (b : Box) : Pool :=
  ⟨s.val.push b, Store.valid_push s.property b⟩
def emptyPool : Pool := ⟨⟨0,[]⟩,Store.empty_valid⟩

theorem get_eq (s : Pool) (i : Nat) : s.view[i]? = s.get i := by
  by_cases h : i < s.val.next
  · rw [List.getElem?_eq_getElem (by simpa [Pool.view] using h)]
    simp [Pool.get,h,Pool.view,Store.view]
  · rw [List.getElem?_eq_none (by simpa [Pool.view] using Nat.le_of_not_gt h)]
    simp [Pool.get,h]

theorem set_eq {s : Pool} {i old} (hit : s.get i = some (some old)) (x : Option Box) :
    (s.set i x).view = s.view.set i x :=
  Store.view_put (s := s.val) (i := i) (old := old)
    (by change cell s.view i = _; simp [cell,get_eq,hit]) x

theorem push_eq (s : Pool) (b : Box) : (s.push b).view = s.view ++ [some b] :=
  Store.view_push s.property b

end Yuta.Memory.Recycling

namespace Yuta.Memory.Pooled
open Model

/-- Pool operations are observed through logical addresses. A write needs a
live cell, while allocation always creates a fresh logical address. -/
class Storage (P : Type) where
  empty : P
  next : P → Nat
  get : P → Nat → Option (Option Box)
  set : P → Nat → Option Box → P
  push : P → Box → P
  view : P → Heap
  empty_eq : view empty = []
  length_view : ∀ s, (view s).length = next s
  get_eq : ∀ s i, (view s)[i]? = get s i
  set_eq : ∀ {s i old}, get s i = some (some old) → ∀ x, view (set s i x) = (view s).set i x
  push_eq : ∀ s b, view (push s b) = view s ++ [some b]

open Storage (get_eq set_eq push_eq length_view)
variable {P : Type} [Storage P]

structure RFrame (P : Type) where
  blocks : List (List Op)
  code : List Op
  stack : List Slot := []
  heap : P
  pending : List Value := []

inductive RState (P : Type) where
  | active (frame : RFrame P)
  | done (heap : P) (result : Value)
  | failed (error : Fault)

def init (p : Program) : RState P := .active { blocks := p.blocks, code := p.entry, heap := Storage.empty }

def read (h : P) (i : Nat) : Result Box :=
  match Storage.get h i with
  | none => .error .bounds
  | some none => .error (.freedRead i)
  | some (some b) => .ok b

def retain (h : P) : Value → Result P
  | .unit | .moved _ => .ok h
  | .ptr i => do
    let b ← read h i
    return Storage.set h i (some { b with refs := some (b.refs.getD 1 + 1) })

/-- Remove one edge. Only the last edge transfers the contents. -/
def release (blind : Tags) (h : P) (i : Nat) : Result (P × Bool) := do
  match Storage.get h i with
  | none => throw .bounds
  | some none => throw (.doubleFree i)
  | some (some b) =>
    if blind i then return (Storage.set h i none,true)
    match b.refs with
    | none | some 1 => return (Storage.set h i none, true)
    | some 0 => throw (.doubleFree i)
    | some (n+2) => return (Storage.set h i (some { b with refs := some (n+1) }), false)

/-- Opening a shared box leaves the other owners' field edges in place. -/
abbrev Free (P : Type) := Nat → Result (P × Bool)

def unpackWith (free : Free P) (h : P) (v : Value) : Result (P × Box) := do
  let .ptr i := v | throw .wrongKind
  let b ← read h i
  let (h,last) ← free i
  if last then return (h,b)
  return (← b.fields.foldlM (fun acc x => retain acc x.val) h, b)

def alloc (s : RFrame P) (kind : Kind) (modes : List YutaUsage.Grant) : Result (RFrame P) := do
  let ms := modes.filter YutaUsage.Grant.live
  if s.stack.length < ms.length then throw .bounds
  let fields := ms.zipWith (fun m x => Slot.mk m x.val) s.stack
  return { s with
    heap := Storage.push s.heap ⟨kind,fields,none⟩
    stack := ⟨linear,.ptr (Storage.next s.heap)⟩ :: s.stack.drop ms.length }

def enter (s : RFrame P) (id : Nat) : Result (RFrame P) := do
  let some body := s.blocks[id]? | throw .bounds
  return { s with code := body ++ s.code }

def executeWith (openBox : Value → Result (P × Box)) (s : RFrame P) (op : Op) : Result (RFrame P) := do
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

/-- Process one discarded edge before resuming the instruction stream. -/
def advanceWith (free : Free P) (exec : RFrame P → Op → Result (RFrame P)) (s : RFrame P) : Result (RState P) := do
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

def advance (blind : Tags) (s : RFrame P) :=
  advanceWith (release blind s.heap) (fun f => executeWith (unpackWith (release blind s.heap) f.heap) f) s

def step (blind : Tags) : RState P → RState P
  | .active s => match advance blind s with
    | .ok t => t
    | .error e => .failed e
  | t => t

def RFrame.view (s : RFrame P) : Frame := ⟨s.blocks,s.code,s.stack,(Storage.view s.heap),s.pending⟩
def RState.view : RState P → State
  | .active s => .active s.view
  | .done h v => .done (Storage.view h) v
  | .failed e => .failed e

def project {A B : Type} (f : A → B) : Result A → Result B
  | .error e => .error e
  | .ok a => .ok (f a)

def first {A : Type} (x : P × A) := (Storage.view x.1,x.2)

theorem read_eq (s : P) (i : Nat) : Yuta.Memory.read (Storage.view s) i = read s i := by
  simp [Yuta.Memory.read,read,get_eq]; rfl

theorem retain_eq (s : P) (v : Value) :
    Yuta.Memory.retain (Storage.view s) v = project Storage.view (retain s v) := by
  cases v with
  | ptr i =>
    simp only [Yuta.Memory.retain,retain,read_eq,read]
    cases e : Storage.get s i with
    | none => rfl
    | some x =>
      cases x with
      | none => rfl
      | some b => simp [bind,Except.bind,pure,Except.pure,project,set_eq e]
  | _ => rfl

theorem release_eq (blind : Tags) (s : P) (i : Nat) :
    freeAt blind (Storage.view s) i = project first (release blind s i) := by
  simp only [freeAt,direct,Yuta.Memory.release,release,get_eq]
  cases e : Storage.get s i with
  | none => cases blind i <;> rfl
  | some x =>
    cases x with
    | none => cases blind i <;> rfl
    | some b =>
      cases z : blind i
      · match hr : b.refs with
        | none | some 1 | some 0 | some (_+2) =>
          simp [hr,project,first,pure,Except.pure,set_eq e] <;> rfl
      · simp [project,first,pure,Except.pure,set_eq e]

theorem retains (xs : List Slot) (s : P) :
    xs.foldlM (fun a x => Yuta.Memory.retain a x.val) (Storage.view s) =
    project Storage.view (xs.foldlM (fun a x => retain a x.val) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,retain_eq]
    cases retain s x.val with
    | error => rfl
    | ok u => exact ih u

theorem unpack_eq (blind : Tags) (s : P) (v : Value) :
    Yuta.Memory.unpackWith (freeAt blind (Storage.view s)) (Storage.view s) v =
      project first (unpackWith (release blind s) s v) := by
  cases v with
  | ptr i =>
    simp only [Yuta.Memory.unpackWith,unpackWith,read_eq,release_eq]
    cases read s i with
    | error => rfl
    | ok b =>
      cases release blind s i with
      | error => rfl
      | ok pair =>
        obtain ⟨u,last⟩ := pair
        cases last with
        | true => rfl
        | false =>
          simp only [project,first,bind,Except.bind,Bool.false_eq_true,↓reduceIte,retains]
          cases b.fields.foldlM (fun a x => retain a x.val) u <;> rfl
  | _ => rfl

theorem alloc_eq (s : RFrame P) (k : Kind) (ms : List YutaUsage.Grant) :
    Yuta.Memory.alloc s.view k ms = project RFrame.view (alloc s k ms) := by
  by_cases h : s.stack.length < (ms.filter YutaUsage.Grant.live).length
  · simp [Yuta.Memory.alloc,alloc,RFrame.view,h]; rfl
  · simp [Yuta.Memory.alloc,alloc,RFrame.view,h,project,pure,Except.pure,push_eq,
      length_view]

set_option linter.unusedSimpArgs false in
theorem exec_eq (blind : Tags) (s : RFrame P) (op : Op) :
    Yuta.Memory.executeWith (Yuta.Memory.unpackWith (freeAt blind (Storage.view s.heap)) (Storage.view s.heap)) s.view op =
    project RFrame.view (executeWith (unpackWith (release blind s.heap) s.heap) s op) := by
  cases op with
  | closure | intro | pack => exact alloc_eq s _ _
  | unit => rfl
  | swap =>
    match e : s.stack with
    | [] | [_] | _::_::_ => simp only [Yuta.Memory.executeWith,executeWith,RFrame.view,e]; rfl
  | load i =>
    simp only [Yuta.Memory.executeWith,executeWith,RFrame.view,retain_eq,read_eq]
    cases s.stack[i]? with
    | none => rfl
    | some x =>
      by_cases h : (x.mode == reuse) = true
      · simp only [h,↓reduceIte]
        cases retain s.heap x.val <;> rfl
      · simp only [h,↓reduceIte]
        by_cases ne : (x.mode.runtime != .once) = true
        · simp only [ne,↓reduceIte]
          cases e : x.val with
          | moved a =>
            cases a with
            | none => rfl
            | some i => simp only [Bool.false_eq_true,↓reduceIte]; cases read s.heap i <;> rfl
          | _ => rfl
        · simp only [ne,↓reduceIte]; rfl
  | drop i =>
    simp only [Yuta.Memory.executeWith,executeWith,RFrame.view]
    cases s.stack[i]? with
    | none => rfl
    | some x => dsimp only; cases (x.mode != reuse && x.mode != .index) <;> rfl
  | bind m =>
    simp only [Yuta.Memory.executeWith,executeWith,RFrame.view]
    cases m.live <;> cases s.stack <;> rfl
  | app =>
    simp only [Yuta.Memory.executeWith,executeWith,RFrame.view]
    cases s.stack with
    | nil => rfl
    | cons x xs =>
      simp only [unpack_eq]
      cases unpackWith (release blind s.heap) s.heap x.val with
      | error => rfl
      | ok v =>
        obtain ⟨u,b⟩ := v
        simp only [project,first,bind,Except.bind,Yuta.Memory.enter,enter]
        cases b.kind <;> first | rfl | skip
        rename_i m i
        dsimp only
        cases m.live <;> cases xs <;> cases s.blocks[i]? <;> rfl
  | split =>
    simp only [Yuta.Memory.executeWith,executeWith,RFrame.view]
    cases s.stack with
    | nil => rfl
    | cons x xs =>
      simp only [unpack_eq]
      cases unpackWith (release blind s.heap) s.heap x.val with
      | error => rfl
      | ok v =>
        obtain ⟨u,b⟩ := v
        simp only [project,first,bind,Except.bind,Yuta.Memory.enter,enter]
        cases b.kind <;> first | rfl | skip
        dsimp only
        split <;> rfl
  | elim k arms =>
    simp only [Yuta.Memory.executeWith,executeWith,RFrame.view]
    cases s.stack with
    | nil => rfl
    | cons x xs =>
      simp only [unpack_eq]
      cases unpackWith (release blind s.heap) s.heap x.val with
      | error => rfl
      | ok v =>
        obtain ⟨u,b⟩ := v
        simp only [project,first,bind,Except.bind,Yuta.Memory.enter,enter]
        cases b.kind <;> first | rfl | skip
        rename_i k' j
        dsimp only
        cases e : (k != k') with
        | true => rfl
        | false =>
          cases arms[j]? with
          | none => rfl
          | some pair =>
            obtain ⟨i,n⟩ := pair
            simp only [Bool.false_eq_true,↓reduceIte]
            cases (b.fields.length != n) <;> cases s.blocks[i]? <;> rfl

theorem advance_eq (blind : Tags) (s : RFrame P) :
    fastAdvance blind s.view = project RState.view (advance blind s) := by
  obtain ⟨bs,ops,xs,h,ps⟩ := s
  cases ps with
  | nil =>
    cases ops with
    | nil =>
      match xs with
      | [] | [_] | _::_::_ => rfl
    | cons op tail =>
      let rest : RFrame P := ⟨bs,tail,xs,h,[]⟩
      have eq := exec_eq blind rest op
      simp only [fastAdvance,Yuta.Memory.advanceWith,advance,advanceWith,RFrame.view] at *
      rw [eq]
      cases executeWith (unpackWith (release blind h) h) ⟨bs,tail,xs,h,[]⟩ op <;> rfl
  | cons x ps =>
    cases x with
    | unit | moved => rfl
    | ptr i =>
      simp only [fastAdvance,Yuta.Memory.advanceWith,advance,advanceWith,RFrame.view,release_eq,read_eq]
      cases release blind h i with
      | error => rfl
      | ok x =>
        obtain ⟨u,last⟩ := x
        cases last <;> cases read h i <;> rfl

theorem step_eq (mask : Tags) (s : RState P) :
    (step mask s).view = fastStep mask s.view := by
  cases s with
  | active f =>
    simp only [step,RState.view,fastStep,advance_eq]
    cases advance mask f <;> rfl
  | _ => rfl

/-- A hit replaces one instruction and at most the remaining `n` steps.
On a miss, execute exactly the next instruction, preserving intermediate states. -/
@[specialize] def accelerate {A : Type} (pick : Nat → RState P → Option A)
    (extra : A → Nat) (result : A → RState P) (s : RState P) (fuel : Nat) : RState P :=
  match fuel with
  | 0 => s
  | n+1 =>
    match pick n s with
    | some a => accelerate pick extra result (result a) (n - extra a)
    | none => accelerate pick extra result (step (fun _ => false) s) n
termination_by fuel

theorem accelerate_eq {A : Type} {pick : Nat → RState P → Option A}
    {extra : A → Nat} {result : A → RState P}
    (sound : ∀ {n s a}, pick n s = some a →
      extra a ≤ n ∧ (result a).view = run (extra a + 1) s.view)
    (s : RState P) (fuel : Nat) :
    (accelerate pick extra result s fuel).view = run fuel s.view := by
  induction s, fuel using accelerate.induct pick extra result with
  | case1 => rw [accelerate]; rfl
  | case2 s n a hit ih =>
    obtain ⟨le,eq⟩ := sound hit
    rw [accelerate,hit]
    simp only [ih,eq,← Model.run_add,show extra a + 1 + (n - extra a) = n + 1 by omega]
  | case3 s n miss ih =>
    rw [accelerate,miss]
    dsimp only
    rw [ih,step_eq,fastStep_eq (by intros; contradiction)]
    rfl

theorem init_eq (p : Program) : (init (P := P) p).view = Yuta.Memory.init p := by
  simp [init,RState.view,RFrame.view,Storage.empty_eq,Yuta.Memory.init]

def runPool (p : Program) : Nat → (RState P) × Tags
  | 0 => (init p,fun _ => false)
  | n+1 =>
    let (s,old) := runPool p n
    let tags := updateTags old s.view
    (step (fun i => !tags i) s,tags)

theorem simulate (p : Program) (n : Nat) :
    ((runPool (P := P) p n).1.view,(runPool (P := P) p n).2) = tagged p n := by
  induction n with
  | zero => simp [runPool,tagged,init_eq]
  | succ n ih =>
    rw [runPool,tagged,← ih]
    simp only [step_eq]

/-- Execute without reconstructing the logical heap, given any sequence of
    masks. Simulation does not depend on which masks are chosen. -/
def continueWith (masks : Nat → Tags) (s : RState P) : Nat → (RState P)
  | 0 => s
  | n+1 => step (masks n) (continueWith masks s n)

theorem continuation {x y : RState P} (eq : x.view = y.view) (masks : Nat → Tags) (n : Nat) :
    (continueWith masks x n).view = (continueWith masks y n).view := by
  induction n with
  | zero => exact eq
  | succ n ih => rw [continueWith,continueWith,step_eq,step_eq,ih]

/-- The continuation only needs the logical view. -/
theorem resume (s : RState P) (n : Nat) :
    (continueWith (fun _ _ => false) s n).view = run n s.view := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [continueWith,step_eq,ih,Model.run_add]
    exact fastStep_eq (by intros; contradiction)

theorem baseline (p : Program) (n : Nat) :
    (continueWith (fun _ _ => false) (init (P := P) p) n).view = run n (Yuta.Memory.init p) := by
  rw [resume,init_eq]

theorem automatic {sig t p} (g : Guarantees sig t p) :
  ∃ names ty, Origin sig t p names ty ∧ ∀ n,
    (runPool (P := P) p n).1.view = run n (Yuta.Memory.init p) ∧
    ∀ i, ¬ shareAt sig ty i →
      updateTags (runPool (P := P) p n).2 (runPool (P := P) p n).1.view i = false := by
  obtain ⟨names,ty,origin,steps⟩ := g.direct
  refine ⟨names,ty,origin,fun n => ?_⟩
  have h := (steps n).2
  rw [← simulate (P := P)] at h
  exact h

def observation (s : State) (d : Data) :=
  ∃ h v, s = .done h v ∧ Reads h v d

/-- Equality of machine states also preserves every readback. -/
theorem observations {exec : RState P → Nat → RState P}
    (eq : ∀ s n, (exec s n).view = run n s.view) (p : Program) (n : Nat) :
    (exec (init p) n).view = run n (Yuta.Memory.init p) ∧
    ∀ d, observation (exec (init p) n).view d ↔ observation (run n (Yuta.Memory.init p)) d := by
  rw [eq,init_eq]
  exact ⟨rfl,fun _ => Iff.rfl⟩

#print axioms automatic
#print axioms baseline
#print axioms continuation
end Yuta.Memory.Pooled

namespace Yuta.Memory.Recycling

instance storage : Pooled.Storage Pool where
  empty := emptyPool
  next := fun s => s.val.next
  get := Pool.get
  set := Pool.set
  push := Pool.push
  view := Pool.view
  empty_eq := rfl
  length_view := fun s => Store.length_view s.val
  get_eq := get_eq
  set_eq := set_eq
  push_eq := push_eq

abbrev RState := Pooled.RState Pool
abbrev init := Pooled.init (P := Pool)
abbrev runPool := Pooled.runPool (P := Pool)
export Pooled (step step_eq observation continueWith resume)

end Yuta.Memory.Recycling
