import research.ST.Interaction

namespace StateReview.Trials

-- Prototype of a context judgment. S i is the interpretation of context i.
-- This fragment has deterministic atomic operations; blocked steps use ST4.
variable {I A B F : Type} {S : I → Type} {i j k : I}

inductive Flow (S : I → Type) : I → I → Type → Type 1 where
  | pure {i : I} {A : Type} (a : A) : Flow S i i A
  | op {i j : I} {A : Type} (f : S i → S j × A) : Flow S i j A
  | seq {i j k : I} {A B : Type} (p : Flow S i j A) (q : A → Flow S j k B) : Flow S i k B

def lower : {i j : I} → {A : Type} → Flow S i j A → S i → S j × A
  | _,_,_,.pure a, s => (s,a)
  | _,_,_,.op f, s => f s
  | _,_,_,.seq p q, s => let (t,a) := lower p s; lower (q a) t

-- Independent big-step judgment, with no call to lower.
inductive Runs {I : Type} {S : I → Type} : {i j : I} → {A : Type} → Flow S i j A → S i → S j → A → Prop where
  | pure {i : I} {A : Type} (s : S i) (a : A) : Runs (.pure a) s s a
  | op {i j : I} {A : Type} (s : S i) (f : S i → S j × A) : Runs (.op f) s (f s).1 (f s).2
  | seq {i j k : I} {A B : Type} {p : Flow S i j A} {q : A → Flow S j k B} {s : S i} {t : S j} {u : S k} {a : A} {b : B} :
      Runs p s t a → Runs (q a) t u b → Runs (.seq p q) s u b

theorem sound {p : Flow S i j A} {s t a} (h : Runs p s t a) :
    lower p s = (t,a) := by
  induction h with
  | pure | op => rfl
  | seq _ _ l r => simpa [lower,l] using r

theorem complete (p : Flow S i j A) (s : S i) :
    Runs p s (lower p s).1 (lower p s).2 := by
  induction p with
  | pure => exact .pure _ _
  | op => exact .op _ _
  | seq p q l r => exact .seq (l s) (r _ _)

theorem exactRun (p : Flow S i j A) (s : S i) (t : S j) (a : A) :
    Runs p s t a ↔ lower p s = (t,a) := by
  refine ⟨sound,fun e => ?_⟩
  simpa [e] using complete p s

-- Carry an independent frame through each atom without changing user code.
def frame (F : Type) : {i j : I} → {A : Type} → Flow S i j A → Flow (fun i => S i × F) i j A
  | _,_,_,.pure a => .pure a
  | _,_,_,.op f => .op fun (s,r) => let (t,a) := f s; ((t,r),a)
  | _,_,_,.seq p q => .seq (frame F p) (fun a => frame F (q a))

theorem untouched (p : Flow S i j A) (s : S i) (r : F) :
    lower (frame F p) (s,r) = (( (lower p s).1,r), (lower p s).2) := by
  induction p with
  | pure | op => rfl
  | seq p q l h => simp [frame,lower,l,h]

-- External check of each op is essential even for indexed Flow.
def eraseCell : Flow (fun _ : Unit => Option Nat) () () Unit :=
  .op fun _ => (none,())
#guard (lower eraseCell (some 1)).1 == none

-- 1. Ring with a data-dependent retry. Explicit state vs implicit threading.
open B62.Queue
abbrev Q := List Nat
abbrev Responses := List (Reply Nat)

def direct (s : Q) (x : Nat) : Q × Responses :=
  let (t,r) := tick 2 s (.push x)
  match r with
  | .busy y =>
    let (u,b) := tick 2 t .pop
    let (v,c) := tick 2 u (.push y)
    (v,[b,c])
  | other => (t,[other])

abbrev Local (X A : Type) := Flow (fun _ : Unit => X) () () A
def cmd (c : Op Nat) : Local Q (Reply Nat) := .op fun s => tick 2 s c

def retry (x : Nat) : Local Q Responses :=
  .seq (cmd (.push x)) fun r => match r with
    | .busy y => .seq (cmd .pop) fun b =>
        .seq (cmd (.push y)) fun c => .pure [b,c]
    | other => .pure [other]

theorem retryEq (s : Q) (x : Nat) : lower (retry x) s = direct s x := by
  simp only [retry,cmd,lower,direct]
  cases (tick 2 s (.push x)).2 <;> rfl

-- 2. A token changes hands. Its payload need not change at all.
inductive Owner | user | kernel
structure Token (owner : Owner) where
  serial : Nat

def giveTo (j : Owner) (s : Token i') : Token j × Unit := (⟨s.serial⟩,())
def send : Flow Token .user .kernel Unit := .op (giveTo .kernel)
def back : Flow Token .kernel .user Unit := .op (giveTo .user)
theorem returned (s : Token .user) :
    lower (.seq send fun _ => back) s = (s,()) := rfl

-- 3. Reduced single interrupt protocol. Each context has a different payload.
inductive Mode | ready | masked
def IRQ : Mode → Type
  | .ready => Nat
  | .masked => Nat × Bool

def mask : Flow IRQ .ready .masked Unit :=
  .op fun n => ((n,false),())
def arrival : Flow IRQ .masked .masked Unit :=
  .op fun z => ((z.1,true),())
def restore : Flow IRQ .masked .ready Bool :=
  .op fun z => (if z.2 then z.1+1 else z.1,z.2)
def interrupt : Flow IRQ .ready .ready Bool :=
  .seq mask fun _ => .seq arrival fun _ => restore

theorem irqEq (n : Nat) : lower interrupt n = (n+1,true) := rfl

-- 4. Checked resumption. A stale ticket yields a negative reply.
open Yuta.K11.H.Authority
open Yuta.K11.H.Boundary (Ticket next)
def release (t : Ticket) (s : Cell) : Cell × Bool :=
  match move s t .resume with
  | none => (s,false)
  | some z => (z,true)

def twice (t : Ticket) : Local Cell (Bool × Bool) :=
  .seq (j := ()) (.op (release t)) fun x => .seq (.op (release t)) fun y => .pure (x,y)

theorem replay (t : Ticket) : lower (twice t) ⟨t,.committed⟩ =
    (⟨next t,.owned⟩,(true,false)) := by
  simp [twice,lower,release,move,edge,terminal,next]

-- 5/6. Pure data processing leaves any surrounding context untouched.
def natural (n : Nat) : Nat := Nat.rec 0 (fun _ r => r+1) n
def exchange : List A → List A
  | x::y::zs => y::x::zs
  | xs => xs

theorem natPure (s : S i) (n : Nat) :
    lower (.pure (natural n) : Flow S i i Nat) s = (s,n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun p => (p.1, p.2+1)) ih

theorem listPure (s : S i) (xs : List A) :
    lower (.pure (exchange xs) : Flow S i i (List A)) s = (s,exchange xs) := rfl
#guard exchange [true,false] == [false,true]
end StateReview.Trials

namespace StateReview.Trials
-- Negative controls. No intermediate index can join these operations.
#guard_msgs (drop info) in
#check_failure Flow.seq send (fun _ => send)
#guard_msgs (drop info) in
#check_failure Flow.seq mask (fun _ => mask)
#guard_msgs (drop info) in
#check_failure Flow.seq restore (fun _ => arrival)

-- Endpoints alone cannot determine the number of actions.
def steps {I : Type} {S : I → Type} :
    {i j : I} → {A : Type} → Flow S i j A → S i → Nat
  | _,_,_,.pure _,_ => 0
  | _,_,_,.op _,_ => 1
  | _,_,_,.seq p q,s => steps p s + steps (q (lower p s).2) (lower p s).1

def stay : Flow Token .user .user Unit := .pure ()
def round : Flow Token .user .user Unit := .seq send fun _ => back
theorem endpointLoss (s : Token .user) :
    lower stay s = lower round s ∧ steps stay s ≠ steps round s :=
  ⟨rfl, by change (0 : Nat) ≠ 2; decide⟩

-- A state-index transition cannot constrain an arbitrary operation on its own.
def forge : Flow Token .user .kernel Unit := .op fun t => (⟨t.serial+1⟩,())
example (s : Token .user) : (lower forge s).1.serial ≠ s.serial :=
  Nat.succ_ne_self _

-- Reply order is observable even though inventory is unchanged.
#guard direct [1,2] 3 == ([2,3],[.taken 1,.stored])
#guard (lower (retry 3) [1,2]).2 != [.stored,.taken 1]
end StateReview.Trials
