import Yuta.Kernel_Recovery_Authority

/-! Stop a client after any number of steps and continue it. What must be kept
is the state, the rest of the client, and the answers it has not returned yet.
From K76Interaction.lean, B57/Pause.lean and B62/State.lean (tag
archive/before-proof-cleanup). -/
namespace Recovery.Pause

structure Interface (I : Type) where
  Cmd : I → Type
  Reply : {i : I} → Cmd i → Type
  next : {i : I} → (c : Cmd i) → Reply c → I

inductive Comp (J : Interface I) (V : I → Type) : I → Type where
  | ret {i} (v : V i) : Comp J V i
  | ask {i} (c : J.Cmd i) (k : (r : J.Reply c) → Comp J V (J.next c r)) : Comp J V i

def bind {i : I} (x : Comp J V i) (f : ∀ j, V j → Comp J U j) : Comp J U i :=
  match x with
  | .ret v => f _ v
  | .ask c k => .ask c fun r => bind (k r) f

variable {I : Type} {J : Interface I} {S V U : I → Type} {i : I}

-- A successful step must supply the resource at precisely the successor
-- index selected by the answer. A blocked request has not consumed it.
abbrev Step (J : Interface I) (S : I → Type) :=
  ∀ {i}, (c : J.Cmd i) → S i → Option (Σ r : J.Reply c, S (J.next c r))

structure Rest (J : Interface I) (S V : I → Type) where
  idx : I
  state : S idx
  task : Comp J V idx
  spare : Nat

def drive (h : Step J S) : Nat → {i : I} → S i → Comp J V i → Rest J S V
  | 0, i,s,p => ⟨i,s,p,0⟩
  | n+1,i,s,.ret v => ⟨i,s,.ret v,n+1⟩
  | n+1,i,s,.ask c k =>
    match h c s with
    | none => ⟨i,s,.ask c k,n+1⟩
    | some ⟨r,t⟩ => drive h n t (k r)

def resume (h : Step J S) (n : Nat) (q : Rest J S V) :=
  drive h (q.spare+n) q.state q.task

theorem split (h : Step J S) (a b : Nat) (s : S i) (p : Comp J V i) :
    resume h b (drive h a s p) = drive h (a+b) s p := by
  induction a generalizing i with
  | zero => simp [drive,resume]
  | succ a ih =>
    cases p with
    | ret => simp [drive,resume,Nat.succ_add]
    | ask c k =>
      cases e : h c s with
      | none => rw [drive,e]; simp [resume,Nat.succ_add,drive,e]
      | some z => obtain ⟨r,t⟩ := z; simpa only [Nat.succ_add,drive,e] using ih t (k r)

def after (h : Step J S) (q : Rest J S V) (f : ∀ j, V j → Comp J U j) : Rest J S U :=
  drive h q.spare q.state (bind q.task f)

theorem sequential (h : Step J S) (a : Nat) (s : S i) (p : Comp J V i)
    (f : ∀ j, V j → Comp J U j) :
    drive h a s (bind p f) = after h (drive h a s p) f := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih =>
    cases p with
    | ret => rfl
    | ask c k =>
      cases e : h c s with
      | none => rw [Pause.bind,drive,e,drive,e]; simp [after,Pause.bind,drive,e]
      | some z => obtain ⟨r,t⟩ := z; simpa only [Pause.bind,drive,e] using ih t (k r)

theorem invariant (h : Step J S) (P : ∀ j, S j → Prop)
    (stable : ∀ j (c : J.Cmd j) (s : S j) r t,
      P j s → h c s = some ⟨r,t⟩ → P (J.next c r) t)
    (n : Nat) (s : S i) (p : Comp J V i) (ok : P i s) :
    let q := drive h n s p
    P q.idx q.state := by
  induction n generalizing i with
  | zero => exact ok
  | succ n ih =>
    cases p with
    | ret => exact ok
    | ask c k =>
      rw [drive]; cases e : h c s with
      | none => simpa [drive,e] using ok
      | some z =>
        obtain ⟨r,t⟩ := z
        simpa only [drive,e] using ih t (k r) (stable _ c s r t ok e)

variable {S C R : Type}

def api (C R : Type) : Interface Unit where
  Cmd := fun _ => C
  Reply := fun _ => R
  next := fun _ _ => ()

def script (cs : List C) (rev : List R) : Comp (api C R) (fun _ => List R) () :=
  match cs with
  | [] => .ret rev.reverse
  | c :: tail => .ask c (fun r => script tail (r :: rev))

variable (step : S → C → S × R)

def handler : Step (api C R) (fun _ => S) :=
  fun c s => some ⟨(step s c).2, (step s c).1⟩

def batch (s : S) : List C → S × List R
  | [] => (s, [])
  | c :: cs =>
    let (t,r) := step s c
    let (u,rs) := batch t cs
    (u,r :: rs)

-- Identify the entire residual task, not just the final state.
theorem cut (s : S) (xs ys : List C) (rev : List R) :
    drive (handler step) xs.length s (script (xs ++ ys) rev) =
      ⟨(), (batch step s xs).1, script ys ((batch step s xs).2.reverse ++ rev), 0⟩ := by
  induction xs generalizing s rev with
  | nil => simp [batch, drive]
  | cons c xs ih =>
    simpa [script, drive, handler, batch, List.reverse_cons] using
      ih (step s c).1 ((step s c).2 :: rev)

theorem finish (s : S) (xs : List C) :
    drive (handler step) xs.length s (script xs []) =
      ⟨(), (batch step s xs).1, .ret (batch step s xs).2, 0⟩ := by
  simpa [script] using cut step s xs [] []

theorem restart (s : S) (xs ys : List C) :
    resume (handler step) ys.length
      (drive (handler step) xs.length s (script (xs ++ ys) [])) =
    ⟨(), (batch step s (xs ++ ys)).1, .ret (batch step s (xs ++ ys)).2, 0⟩ := by
  rw [split, ← List.length_append, finish]

def mass {A : Type} (f : A → Nat) (xs : List A) := (xs.map f).sum

theorem account (stock : S → Nat) (supply : C → Nat) (release : R → Nat)
    (localLaw : ∀ s c, stock s + supply c = stock (step s c).1 + release (step s c).2)
    (s : S) (xs : List C) :
    stock s + mass supply xs =
    stock (batch step s xs).1 + mass release (batch step s xs).2 := by
  induction xs generalizing s with
  | nil => simp [batch,mass]
  | cons c xs ih =>
    have h := ih (step s c).1
    have h' := localLaw s c
    simp [batch,mass] at h ⊢
    omega

namespace Queue
inductive Op (A : Type) where
  | push (a : A)
  | pop
inductive Reply (A : Type) where
  | stored
  | busy (a : A)
  | taken (a : A)
  | vacant
  deriving DecidableEq, Repr

variable {A : Type}

def tick (cap : Nat) : List A → Op A → List A × Reply A
  | s, .push a => if s.length < cap then (s ++ [a], .stored) else (s, .busy a)
  | [], .pop => ([], .vacant)
  | a::s, .pop => (s, .taken a)

def give (w : A → Nat) : Op A → Nat
  | .push a => w a
  | .pop => 0

def out (w : A → Nat) : Reply A → Nat
  | .busy a | .taken a => w a
  | _ => 0

theorem balance (cap : Nat) (w : A → Nat) (s : List A) (xs : List (Op A)) :
    mass w s + mass (give w) xs =
    mass w (batch (tick cap) s xs).1 + mass (out w) (batch (tick cap) s xs).2 := by
  apply account
  intro q c
  cases c with
  | push a => simp [tick]; split <;> simp [mass,give,out]
  | pop => cases q <;> simp [tick,mass,give,out,Nat.add_comm]

-- Busy transfers the item back. Retry only that branch.
def attempt (x : A) : Comp (api (Op A) (Reply A)) (fun _ => List (Reply A)) () :=
  .ask (.push x) fun r => match r with
    | .busy y => .ask .pop fun t => .ask (.push y) fun u => .ret [t,u]
    | other => .ret [other]

#guard (drive (handler (tick 2)) 3 [1,2] (attempt 3)).state == [2,3]
#guard (drive (handler (tick 2)) 3 [1] (attempt 3)).state == [1,3]
#guard (batch (tick 2) [1] [.push 3, .pop, .push 3]).1 == [3,3]
#guard batch (tick 2) [1,2] [.push 3, .pop] == ([2], [.busy 3,.taken 1])
end Queue

open Recovery.Authority
open Recovery.Boundary (Ticket)
variable {C R S : Type}

abbrev Pending (S C R : Type) := Rest (api C R) (fun _ => S) (fun _ => List R)

-- A trusted slot keeps both fields. The caller only names a ticket.
def wake (step : S → C → S × R) (n : Nat) (slot : Cell × Pending S C R)
    (t : Ticket) : Option (Cell × Pending S C R) :=
  (move slot.1 t .resume).map fun z => (z, resume (handler step) n slot.2)

theorem noReplay (step : S → C → S × R) (n m : Nat) (g z : Cell)
    (p q r : Pending S C R) (t : Ticket) (rs : List Request)
    (ok : wake step n (g,p) t = some (z,q)) :
    q = resume (handler step) n p ∧ wake step m (exec z rs,r) t = none := by
  cases h : move g t .resume with
  | none => simp [wake,h] at ok
  | some u =>
    simp [wake,h] at ok
    rcases ok with ⟨rfl,rfl⟩
    exact ⟨rfl, by simp [wake, retired h rfl rs .resume]⟩

namespace Queue
variable {A : Type}

-- A completed return discharges the outstanding liability to the client.
-- A pause still owes the caller the items held by the continuation.
theorem retryOnce (cap : Nat) (w : A → Nat) (s : List A) (x : A) :
    ∃ q rs n, drive (handler (tick cap)) 3 s (attempt x) = ⟨(),q,.ret rs,n⟩ ∧
      mass w q + mass (out w) rs = mass w s + w x := by
  by_cases h : s.length < cap
  · exact ⟨s ++ [x],[.stored],2,by simp [attempt,drive,handler,tick,h,api],by simp [mass,out]⟩
  cases s with
  | nil =>
    obtain rfl : cap = 0 := by simpa using h
    exact ⟨[],[.vacant,.busy x],0,rfl,by simp [mass,out]⟩
  | cons a s =>
    simp only [List.length_cons] at h
    by_cases k : s.length < cap
    · exact ⟨s ++ [x],[.taken a,.stored],0,by simp [attempt,drive,handler,tick,h,k,api],
        by simp [mass,out]; omega⟩
    · exact ⟨s,[.taken a,.busy x],0,by simp [attempt,drive,handler,tick,h,k,api],
        by simp [mass,out]; omega⟩

-- Exact count alone cannot enforce FIFO.
#guard mass id ([1,2] : List Nat) == mass id [2,1]
#guard (tick 2 [1,2] .pop).2 != (tick 2 [2,1] .pop).2
end Queue

namespace Queue

-- At a cut, a return still lives in the task's response buffer.
theorem cutBalance {A : Type} (cap : Nat) (w : A → Nat) (s : List A)
    (xs ys : List (Op A)) :
    ∃ q rs, drive (handler (tick cap)) xs.length s (script (xs ++ ys) []) =
      ⟨(), q, script ys rs, 0⟩ ∧
      mass w s + mass (give w) (xs ++ ys) =
        mass w q + mass (out w) rs + mass (give w) ys := by
  refine ⟨_, _, cut (tick cap) s xs ys [], ?_⟩
  have h := balance cap w s xs
  simp [mass, List.sum_reverse] at h ⊢
  omega

-- Unconditional retry uses a second literal. It does not transfer the first.
#guard batch (tick 2) [1] [.push 3,.pop,.push 3] ==
  ([3,3], [.stored,.taken 1,.stored])
#guard batch (tick 2) [1,2] [.push 3] != batch (tick 2) [1,2] []
#guard (batch (tick 2) [1,2] [.push 3]).1 == (batch (tick 2) [1,2] []).1
end Queue
end Recovery.Pause
