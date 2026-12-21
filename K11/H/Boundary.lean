import K11.H.Dialog

namespace Yuta.K11.H.Boundary
variable {C : Type}

-- A response type is selected by the pending operation.
inductive Task (A : C → Type) (X : Type)
  | done (x : X)
  | ask (c : C) (k : A c → Task A X)

structure Ticket where
  session : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure Message (A : C → Type) where
  ticket : Ticket
  op : C
  answer : Option (A op) -- none is an authenticated terminal failure

-- Only the owner of this slot stores the continuation and the escrow.
structure Pending (A : C → Type) (X L : Type) where
  op : C
  resume : A op → Task A X
  escrow : L

structure State (A : C → Type) (X L : Type) where
  ticket : Ticket
  slot : Option (Pending A X L)

variable {X L : Type} {A : C → Type}

abbrev Payout (X L : Type) := List (Option X × L)
abbrev Change (A : C → Type) (X L : Type) := State A X L × Payout X L

def advance (t : Ticket) (l : L) : Task A X → Change A X L
  | .done x => (⟨t,none⟩,[(some x,l)])
  | .ask c k => (⟨t,some ⟨c,k,l⟩⟩,[])

def settle (t : Ticket) (p : Pending A X L) : Option (A p.op) → Change A X L
  | none => (⟨t,none⟩,[(none,p.escrow)])
  | some a => advance t p.escrow (p.resume a)

def next (t : Ticket) : Ticket := ⟨t.session,t.generation+1⟩

variable [DecidableEq C]

def accept (s : State A X L) (m : Message A) : Option (Change A X L) := do
  let some p := s.slot | none
  if m.ticket ≠ s.ticket then none
  else if e : m.op = p.op then
    some (settle (next s.ticket) p (e ▸ m.answer))
  else none

def step (s : State A X L) (m : Message A) : Change A X L :=
  (accept s m).getD (s,[])

def feed (s : State A X L) : List (Message A) → Change A X L
  | [] => (s,[])
  | m::ms => let (u,out) := step s m; let (v,rest) := feed u ms; (v,out ++ rest)

theorem stale (s : State A X L) (m : Message A) (h : m.ticket ≠ s.ticket) :
    accept s m = none := by
  cases e : s.slot <;> simp [accept,e,h]

theorem wrongOp (t : Ticket) (p : Pending A X L) (m : Message A) (h : m.op ≠ p.op) :
    step ⟨t,some p⟩ m = (⟨t,some p⟩,[]) := by
  simp [step,accept,h]

theorem failed (t : Ticket) (p : Pending A X L) :
    step ⟨t,some p⟩ ⟨t,p.op,none⟩ = (⟨next t,none⟩,[(none,p.escrow)]) := by
  simp [step,accept,settle]

theorem answered (t : Ticket) (p : Pending A X L) (a : A p.op) :
    step ⟨t,some p⟩ ⟨t,p.op,some a⟩ = advance (next t) p.escrow (p.resume a) := by
  simp [step,accept,settle]

def held (s : State A X L) := s.slot.toList.map Pending.escrow

def Conserves (l : L) (t : Ticket) (r : Change A X L) : Prop :=
  r.1.ticket = t ∧ r.2.map Prod.snd ++ held r.1 = [l]

omit [DecidableEq C] in
theorem settled (t : Ticket) (p : Pending A X L) (a : Option (A p.op)) :
    Conserves p.escrow t (settle t p a) := by
  cases a with
  | none => exact ⟨rfl,rfl⟩
  | some x => cases h : p.resume x <;> simp [Conserves,held,settle,h,advance]

theorem accepted {s : State A X L} {m : Message A} {r : Change A X L}
    (ok : accept s m = some r) :
    m.ticket = s.ticket ∧ r.1.ticket = next s.ticket ∧
    r.2.map Prod.snd ++ held r.1 = held s := by
  cases h : s.slot with
  | none => simp [accept,h] at ok
  | some p =>
    by_cases ht : m.ticket = s.ticket
    · by_cases e : m.op = p.op
      · simp [accept,h,ht,e] at ok
        subst r
        exact ⟨ht,(settled _ _ _).1,by rw [show held s = [p.escrow] by simp [held,h]]; exact (settled _ _ _).2⟩
      · simp [accept,h,ht,e] at ok
    · rw [stale s m ht] at ok; contradiction

theorem invariant (s : State A X L) (ms : List (Message A)) :
    s.ticket.generation ≤ (feed s ms).1.ticket.generation ∧
    (feed s ms).2.map Prod.snd ++ held (feed s ms).1 = held s := by
  induction ms generalizing s with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons m ms ih =>
    cases h : accept s m with
    | none => simpa [feed,step,h] using ih s
    | some r =>
      obtain ⟨_,ht,hl⟩ := accepted h
      simp only [feed,step,h,Option.getD_some,List.map_append,List.append_assoc]
      rw [(ih r.1).2,hl]
      exact ⟨Nat.le_trans (by rw [ht]; exact Nat.le_succ _) (ih r.1).1,rfl⟩

-- No response, even a different payload with the same ticket, can be
-- accepted again along a single serial history.
theorem noReplay {s : State A X L} {m : Message A} {r : Change A X L}
    (ok : accept s m = some r) (ms : List (Message A)) (n : Message A)
    (same : n.ticket = m.ticket) : accept (feed r.1 ms).1 n = none := by
  apply stale
  intro eq
  have le := (invariant r.1 ms).1
  rw [(accepted ok).2.1,← eq,same,(accepted ok).1] at le
  exact Nat.not_succ_le_self _ le

theorem closed (t : Ticket) (ms : List (Message A)) :
    feed (X := X) (L := L) ⟨t,none⟩ ms = (⟨t,none⟩,[]) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [feed,step,accept,ih]

theorem failureFinal (t : Ticket) (p : Pending A X L) (ms : List (Message A)) :
    feed ⟨t,some p⟩ (⟨t,p.op,none⟩::ms) = (⟨next t,none⟩,[(none,p.escrow)]) := by
  simp [feed,failed,closed]

theorem returnedOnce (t : Ticket) (p : Pending A X L) (ms : List (Message A))
    (finished : (feed ⟨t,some p⟩ ms).1.slot = none) :
    ∃ x, (feed ⟨t,some p⟩ ms).2 = [(x,p.escrow)] := by
  have h := (invariant ⟨t,some p⟩ ms).2
  simp [held,finished] at h
  exact h

-- Forking the runner state, even with perfect tickets, gives two returns.
theorem rollback (t : Ticket) (p : Pending A X L) :
    let s : State A X L := ⟨t,some p⟩
    let m : Message A := ⟨t,p.op,none⟩
    (step s m).2 ++ (step s m).2 ≠ (feed s [m,m]).2 := by
  simp [failed,failureFinal]

-- Adapt the previous Bool session at its external boundary.
def adapt (decode : (c : C) → A c → Bool) : Dialog.Prog C Bool X → Task A X
  | .ret x => .done x
  | .ask c k => .ask c fun a => adapt decode (k (decode c a))

-- A responsive environment supplies a well-typed answer or a terminal
-- failure on every request. Track its state even on failure.
abbrev WorldD (A : C → Type) (S : Type) := S → (c : C) → Option (A c) × S
variable {S : Type}

def eval (w : WorldD A S) : Task A X → S → Option X × S
  | .done x,s => (some x,s)
  | .ask c k,s =>
    match w s c with
    | (none,u) => (none,u)
    | (some a,u) => eval w (k a) u

def replies (w : WorldD A S) : Task A X → S → Ticket → List (Message A)
  | .done _,_,_ => []
  | .ask c k,s,t =>
    match w s c with
    | (none,_) => [⟨t,c,none⟩]
    | (some a,u) => ⟨t,c,some a⟩ :: replies w (k a) u (next t)

def deliver (r : Change A X L) (ms : List (Message A)) : Change A X L :=
  let (v,out) := feed r.1 ms
  (v,r.2 ++ out)

theorem responsive (w : WorldD A S) (p : Task A X) (s : S) (t : Ticket) (l : L) :
    let r := deliver (advance t l p) (replies w p s t)
    r.1.slot = none ∧ r.2 = [((eval w p s).1,l)] := by
  induction p generalizing s t with
  | done => exact ⟨rfl,rfl⟩
  | ask c k ih =>
    cases e : w s c with
    | mk a u =>
      cases a with
      | none => simp [deliver,advance,eval,replies,e,feed,step,accept,settle]
      | some a =>
        simpa [deliver,advance,eval,replies,e,feed,step,accept,settle] using ih a u (next t)

end Yuta.K11.H.Boundary
