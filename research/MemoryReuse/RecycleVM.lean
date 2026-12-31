import research.MemoryReuse.Store
import research.MemoryReuse.Transfer

namespace Yuta.Memory.Recycling
open Model
open YutaUsage (Mode)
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
  Store.view_put s.property (i := i) (old := old)
    (by change cell s.view i = _; simp [cell,get_eq,hit]) x

theorem push_eq (s : Pool) (b : Box) : (s.push b).view = s.view ++ [some b] :=
  Store.view_push s.property b

structure RFrame where
  blocks : List (List Op)
  code : List Op
  stack : List Slot := []
  heap : Pool := emptyPool
  pending : List Value := []

inductive RState where
  | active (frame : RFrame)
  | done (heap : Pool) (result : Value)
  | failed (error : Fault)

def init (p : Program) : RState := .active { blocks := p.blocks, code := p.entry }



def read (h : Pool) (i : Nat) : Result Box :=
  match h.get i with
  | none => .error .bounds
  | some none => .error (.freedRead i)
  | some (some b) => .ok b

def retain (h : Pool) : Value → Result Pool
  | .unit | .moved _ => .ok h
  | .ptr i => do
    let b ← read h i
    return h.set i (some { b with refs := some (b.refs.getD 1 + 1) })

/-- Remove one edge. Only the last edge transfers the contents. -/
def release (blind : Tags) (h : Pool) (i : Nat) : Result (Pool × Bool) := do
  match h.get i with
  | none => throw .bounds
  | some none => throw (.doubleFree i)
  | some (some b) =>
    if blind i then return (h.set i none,true)
    match b.refs with
    | none | some 1 => return (h.set i none, true)
    | some 0 => throw (.doubleFree i)
    | some (n+2) => return (h.set i (some { b with refs := some (n+1) }), false)

/-- Opening a shared box leaves the other owners' field edges in place. -/
abbrev Free := Nat → Result (Pool × Bool)

def unpackWith (free : Free) (h : Pool) (v : Value) : Result (Pool × Box) := do
  let .ptr i := v | throw .wrongKind
  let b ← read h i
  let (h,last) ← free i
  if last then return (h,b)
  return (← b.fields.foldlM (fun acc x => retain acc x.val) h, b)



def alloc (s : RFrame) (kind : Kind) (modes : List Mode) : Result RFrame := do
  let ms := modes.filter Mode.live
  if s.stack.length < ms.length then throw .bounds
  let fields := ms.zipWith (fun m x => Slot.mk m x.val) s.stack
  return { s with
    heap := s.heap.push ⟨kind,fields,none⟩
    stack := ⟨linear,.ptr s.heap.val.next⟩ :: s.stack.drop ms.length }

def enter (s : RFrame) (id : Nat) : Result RFrame := do
  let some body := s.blocks[id]? | throw .bounds
  return { s with code := body ++ s.code }



def executeWith (openBox : Value → Result (Pool × Box)) (s : RFrame) (op : Op) : Result RFrame := do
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



/-- Process one discarded edge before resuming the instruction stream. -/
def advanceWith (free : Free) (exec : RFrame → Op → Result RFrame) (s : RFrame) : Result RState := do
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

def advance (blind : Tags) (s : RFrame) :=
  advanceWith (release blind s.heap) (fun f => executeWith (unpackWith (release blind s.heap) f.heap) f) s

def step (blind : Tags) : RState → RState
  | .active s => match advance blind s with
    | .ok t => t
    | .error e => .failed e
  | t => t

def RFrame.view (s : RFrame) : Frame := ⟨s.blocks,s.code,s.stack,s.heap.view,s.pending⟩
def RState.view : RState → State
  | .active s => .active s.view
  | .done h v => .done h.view v
  | .failed e => .failed e

def project {A B : Type} (f : A → B) : Result A → Result B
  | .error e => .error e
  | .ok a => .ok (f a)

def first {A : Type} (x : Pool × A) := (x.1.view,x.2)

theorem read_eq (s : Pool) (i : Nat) : Yuta.Memory.read s.view i = read s i := by
  simp [Yuta.Memory.read,read,get_eq]; rfl

theorem retain_eq (s : Pool) (v : Value) :
    Yuta.Memory.retain s.view v = project Pool.view (retain s v) := by
  cases v with
  | ptr i =>
    simp only [Yuta.Memory.retain,retain,read_eq,read]
    cases e : s.get i with
    | none => rfl
    | some x =>
      cases x with
      | none => rfl
      | some b => simp [bind,Except.bind,pure,Except.pure,project,set_eq e]
  | _ => rfl

theorem release_eq (blind : Tags) (s : Pool) (i : Nat) :
    freeAt blind s.view i = project first (release blind s i) := by
  simp only [freeAt,direct,Yuta.Memory.release,release,get_eq]
  cases e : s.get i with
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

theorem retains (xs : List Slot) (s : Pool) :
    xs.foldlM (fun a x => Yuta.Memory.retain a x.val) s.view =
    project Pool.view (xs.foldlM (fun a x => retain a x.val) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,retain_eq]
    cases retain s x.val with
    | error => rfl
    | ok u => exact ih u

theorem unpack_eq (blind : Tags) (s : Pool) (v : Value) :
    Yuta.Memory.unpackWith (freeAt blind s.view) s.view v =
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

theorem alloc_eq (s : RFrame) (k : Kind) (ms : List Mode) :
    Yuta.Memory.alloc s.view k ms = project RFrame.view (alloc s k ms) := by
  by_cases h : s.stack.length < (ms.filter Mode.live).length
  · simp [Yuta.Memory.alloc,alloc,RFrame.view,h]; rfl
  · simp [Yuta.Memory.alloc,alloc,RFrame.view,h,project,pure,Except.pure,push_eq,
      show s.heap.view.length = s.heap.val.next from Store.length_view _]

set_option linter.unusedSimpArgs false in
theorem exec_eq (blind : Tags) (s : RFrame) (op : Op) :
    Yuta.Memory.executeWith (Yuta.Memory.unpackWith (freeAt blind s.heap.view) s.heap.view) s.view op =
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
        by_cases ne : (x.mode != linear) = true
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

theorem advance_eq (blind : Tags) (s : RFrame) :
    fastAdvance blind s.view = project RState.view (advance blind s) := by
  obtain ⟨bs,ops,xs,h,ps⟩ := s
  cases ps with
  | nil =>
    cases ops with
    | nil =>
      match xs with
      | [] | [_] | _::_::_ => rfl
    | cons op tail =>
      let rest : RFrame := ⟨bs,tail,xs,h,[]⟩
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

theorem step_eq (mask : Tags) (s : RState) :
    (step mask s).view = fastStep mask s.view := by
  cases s with
  | active f =>
    simp only [step,RState.view,fastStep,advance_eq]
    cases advance mask f <;> rfl
  | _ => rfl

/-- Tags use logical addresses. Storage and instruction execution use the pool. -/
def runPool (p : Program) : Nat → RState × Tags
  | 0 => (init p,fun _ => false)
  | n+1 =>
    let (s,old) := runPool p n
    let tags := updateTags old s.view
    (step (fun i => !tags i) s,tags)

theorem simulate (p : Program) (n : Nat) :
    ((runPool p n).1.view,(runPool p n).2) = tagged p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runPool,tagged,← ih]
    simp only [step_eq]

/-- Execute without reconstructing the logical heap, given any sequence of
    masks. Simulation does not depend on which masks are chosen. -/
def continueWith (masks : Nat → Tags) (s : RState) : Nat → RState
  | 0 => s
  | n+1 => step (masks n) (continueWith masks s n)

theorem continuation {x y : RState} (eq : x.view = y.view) (masks : Nat → Tags) (n : Nat) :
    (continueWith masks x n).view = (continueWith masks y n).view := by
  induction n with
  | zero => exact eq
  | succ n ih => rw [continueWith,continueWith,step_eq,step_eq,ih]

theorem baseline (p : Program) (n : Nat) :
    (continueWith (fun _ _ => false) (init p) n).view = run n (Yuta.Memory.init p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [continueWith,step_eq,ih,Model.run_add]
    exact fastStep_eq (by intros; contradiction)

def Agreement (sig : _root_.Yuta.Typing.Sig) (t : Yuta.Term.Expr) (p : Program) :=
  Guarantees sig t p ∧
  ∃ names ty, Origin sig t p names ty ∧ ∀ n,
    (runPool p n).1.view = run n (Yuta.Memory.init p) ∧
    ∀ i, ¬ shareAt sig ty i →
      updateTags (runPool p n).2 (runPool p n).1.view i = false

theorem automatic {sig t p} (g : Guarantees sig t p) : Agreement sig t p := by
  obtain ⟨names,ty,origin,policy⟩ := g.2.2.2.2
  have pol := fun n => (policy n).2.1
  refine ⟨g,names,ty,origin,?_⟩
  intro n
  obtain ⟨eq,_,sub⟩ := taggedAgreement g.2.2.2.1 pol n
  have h := simulate p n
  rw [← h] at eq sub
  refine ⟨eq,?_⟩
  intro i no
  change updateTags (runPool p n).2 (runPool p n).1.view i = false
  change (runPool p n).1.view = _ at eq
  rw [eq]
  exact Bool.eq_false_iff.mpr (fun hit => no (updateTags.sound (pol n) sub i hit))

def observation (s : State) (d : Data) :=
  ∃ h v, s = .done h v ∧ Reads h v d

theorem observes {sig t p} (a : Agreement sig t p) (n : Nat) (d : Data) :
    observation (runPool p n).1.view d ↔ observation (run n (Yuta.Memory.init p)) d := by
  obtain ⟨_,_,_,_,steps⟩ := a
  rw [(steps n).1]

open Yuta.Term Yuta.Admission
open Surface (Kernel)

def Verified (k : Kernel) (t : Expr) :=
  AllResults k.fams.sig ((scope k.module.items).at_ t)
    (Agreement k.fams.sig ((scope k.module.items).at_ t))

theorem accepted {d : Kernel} {t A : Expr}
    (check : d.accepts t A = true) (full : Whole d.module.items) :
    Verified d (d.entry t) :=
  (Surface.Kernel.memory check full).map fun _ g => automatic g

theorem linked {d p out : Kernel} {fills rename act}
    (made : d.link p fills rename act = some out) (whole : Whole out.module.items) :
    ∃ r, Link.Route d p out fills r ∧ ∀ t A, p.accepts t A = true →
      Verified out (Yuta.Metatheory.run r.sub (p.entry t)) := by
  obtain ⟨r,path,all⟩ := Link.linked made whole
  exact ⟨r,path,fun t A ok => AllResults.map (all t A ok) fun _ closed => automatic closed.1⟩

theorem chain {p out : Kernel} {f g t A}
    (path : Link.Chain p out f g) (whole : Whole out.module.items) (ok : p.accepts t A = true) :
    Verified out (f (p.entry t)) :=
  AllResults.map (path.finish whole ok) fun _ closed => automatic closed.1

#print axioms accepted
#print axioms linked
#print axioms chain
#print axioms observes
#print axioms baseline
#print axioms continuation
end Yuta.Memory.Recycling
