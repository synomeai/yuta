import research.B57.Cursor
import K11.H.Authority
namespace B57.Provider
open Yuta.K11.H.Authority
open Yuta.K11.H.Boundary (Ticket next)

structure Event where
  ticket : Ticket
  action : Action
  yes : Bool := true -- provider decision; meaningful only on commit
  deriving Repr, DecidableEq

-- A committed cursor is already selected but cannot start another request
-- until resume releases the gate. Replaying resume cannot change the answer.
structure Box where
  gate : Cell
  cursor : Cursor
  cell : Nat
  log : List (Nat × Answer) := []
  deriving Repr, DecidableEq

def initial (t : Ticket) (xs : List Nat) (c : Nat) : Box :=
  ⟨⟨t,.owned⟩,.more xs,c,[]⟩

def effect (e : Event) : Option Answer :=
  match e.action with
  | .commit => some (if e.yes then .grant else .deny)
  | .recover => some .revoked
  | _ => none

def check (s : Box) (e : Event) : Option Cell :=
  if (request s.cursor).isSome || e.action == .resume || e.action == .timeout
  then move s.gate e.ticket e.action else none

def decideStep (s : Box) (a : Answer) : Box :=
  match request s.cursor with
  | none => s
  | some x => {s with cursor := advance s.cursor a,
                       cell := if a = .grant then x else s.cell, log := (x,a)::s.log}

def attempt (s : Box) (e : Event) : Box :=
  match check s e with
  | none => s
  | some u =>
    let z := {s with gate := u}
    match effect e with
    | none => z
    | some a => decideStep z a

def exec (s : Box) (es : List Event) := es.foldl attempt s

theorem pause (s : Box) (a b : List Event) :
    exec (exec s a) b = exec s (a++b) := by simp [exec]

theorem balanced (s : Box) (a : Answer) :
    paid (decideStep s a).log ++ remaining (decideStep s a).cursor =
      paid s.log ++ remaining s.cursor := by
  obtain ⟨g,q,c,h⟩ := s
  cases q with
  | halt => rfl
  | more xs =>
    cases xs with
    | nil => rfl
    | cons => cases a <;> simp [decideStep,request,paid,advance,remaining]

theorem balance (s : Box) (es : List Event) :
    paid (exec s es).log ++ remaining (exec s es).cursor =
      paid s.log ++ remaining s.cursor := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [show exec s (e::es) = exec (attempt s e) es from rfl, ih]
    unfold attempt
    cases check s e with
    | none => rfl
    | some u =>
      cases effect e with
      | none => rfl
      | some a => exact balanced {s with gate := u} a

theorem gateOf (s : Box) (e : Event) :
    (attempt s e).gate = (check s e).getD s.gate := by
  unfold attempt
  cases check s e with
  | none => rfl
  | some u =>
    cases effect e with
    | none => rfl
    | some a => simp [decideStep]; split <;> rfl

theorem allowed (h : check s e = some u) : move s.gate e.ticket e.action = some u := by
  unfold check at h
  split at h <;> simp_all

theorem mono (s : Box) (es : List Event) :
    s.gate.ticket.generation ≤ (exec s es).gate.ticket.generation := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    apply Nat.le_trans _ (ih (attempt s e))
    rw [gateOf]
    cases h : check s e with
    | none => exact Nat.le_refl _
    | some u =>
      have le := monotone s.gate [(e.ticket,e.action)]
      simpa [Yuta.K11.H.Authority.exec,Yuta.K11.H.Authority.attempt,allowed h] using le

theorem once (h : check s e = some u) (exit : terminal e.action = true)
    (es : List Event) (a : Action) (b : Bool) :
    let z := exec (attempt s e) es
    check z ⟨e.ticket,a,b⟩ = none := by
  have m := mono (attempt s e) es
  rw [gateOf,h] at m
  have hu : u.ticket = next e.ticket := by
    have p := allowed h
    unfold move at p
    split at p
    · cases f : edge s.gate.phase e.action <;> simp [f] at p
      subst u; rfl
    · contradiction
  have ne : e.ticket ≠ (exec (attempt s e) es).gate.ticket := by
    intro eq
    change u.ticket.generation ≤ _ at m
    rw [hu,← eq] at m
    exact Nat.not_succ_le_self _ m
  simp [check,move,ne]

theorem timeout (s : Box) (t : Ticket) : attempt s ⟨t,.timeout,true⟩ = s := by
  obtain ⟨⟨u,p⟩,q,c,h⟩ := s
  by_cases eq : t = u <;> simp [attempt,check,move,eq,edge,terminal,effect]

-- Only valid decisions appear in the logical response stream.
def answers : Box → List Event → List Answer
  | _,[] => []
  | s,e::es =>
    let tail := answers (attempt s e) es
    match check s e,effect e with
    | some _,some a => a::tail
    | _,_ => tail

def model (s : Box) (rs : List Answer) :=
  run rs.length ⟨s.cell,rs,s.log⟩ s.cursor
def observe (s : Box) : Snapshot := ⟨⟨s.cell,[],s.log⟩,s.cursor,0⟩

theorem visible (h : check s e = some u) (a : effect e = some r) :
    ∃ x, request s.cursor = some x := by
  unfold check at h
  cases k : request s.cursor with
  | some x => exact ⟨x,rfl⟩
  | none =>
    cases e with
    | mk t act yes => cases act <;> simp [k,effect] at a h

theorem one (s : Box) (r : Answer) (a : request s.cursor = some x) (rs : List Answer) :
    model s (r::rs) = model (decideStep s r) rs := by
  simp [model,run,decideStep,a,update]

theorem refine (s : Box) (es : List Event) :
    model s (answers s es) = observe (exec s es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [show exec s (e::es) = exec (attempt s e) es from rfl,← ih,answers]
    generalize answers (attempt s e) es = rs
    unfold attempt
    cases h : check s e with
    | none => rfl
    | some u =>
      cases f : effect e with
      | none => rfl
      | some r =>
        obtain ⟨x,k⟩ := visible h f
        exact one {s with gate := u} r k rs

theorem toPlan (t : Ticket) (xs : List Nat) (c : Nat) (es : List Event) :
    let s := initial t xs c
    let rs := answers s es
    reflect (observe (exec s es)) = drive handler rs.length ⟨c,rs,[]⟩ (loop xs) := by
  dsimp only
  rw [← refine]
  exact simulation _ _ _

theorem blocked (s : Box) (p : s.gate.phase = .stopping) (t : Ticket) :
    check s ⟨t,.recover,true⟩ = none := by simp [check,move,p,edge]

theorem notRestarted (s : Box) (p : s.gate.phase = .committed) (t : Ticket) :
    check s ⟨t,.submit,true⟩ = none ∧ check s ⟨t,.recover,true⟩ = none := by
  simp [check,move,p,edge]

-- Independent accounting: decisions plus the committed-but-undelivered
-- difference equal ticket advances. Revocation is recorded on recovery.
def pending (p : Phase) : Nat := if p = .committed then 1 else 0
theorem outstanding (s : Box) (e : Event) :
    let z := attempt s e
    z.log.length + s.gate.ticket.generation + pending s.gate.phase =
      s.log.length + z.gate.ticket.generation + pending z.gate.phase := by
  obtain ⟨⟨t,p⟩,q,c,h⟩ := s
  obtain ⟨u,a,b⟩ := e
  by_cases eq : u = t
  · subst u
    cases k : request q <;> cases a <;> cases p <;>
      simp [attempt,check,k,move,edge,effect,decideStep,terminal,pending,next] <;> omega
  · simp [attempt,check,move,eq]

theorem accounting (s : Box) (es : List Event) :
    let z := exec s es
    z.log.length + s.gate.ticket.generation + pending s.gate.phase =
      s.log.length + z.gate.ticket.generation + pending z.gate.phase := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have a := outstanding s e
    have b := ih (attempt s e)
    dsimp only at a b ⊢
    rw [show exec s (e::es) = exec (attempt s e) es from rfl]
    omega
end B57.Provider
