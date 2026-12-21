import K97.Algebra
import K11.H.Boundary

namespace Yuta.K11.H.Authority
open Yuta.K97
open Boundary (Ticket next)

-- One authoritative cell per stable resource. Generations are values,
-- not keys: an old and a new generation cannot form two disjoint owners.
inductive Phase
  | owned | ready | busy | stopping | committed | revoked
  deriving DecidableEq, Repr

inductive Action
  | submit | start | cancel | commit | fence | resume | recover | timeout
  deriving DecidableEq, Repr

structure Cell where
  ticket : Ticket
  phase : Phase
  deriving DecidableEq, Repr

-- fence is the provider's atomic exclusion of every future commit of
-- this generation. A client merely asking for cancellation cannot do it.
def edge : Phase → Action → Option Phase
  | .owned, .submit => some .ready
  | .ready, .start => some .busy
  | .ready, .cancel => some .revoked
  | .busy, .cancel => some .stopping
  | .busy, .commit | .stopping, .commit => some .committed
  | .stopping, .fence => some .revoked
  | .committed, .resume | .revoked, .recover => some .owned
  | p, .timeout => some p
  | _,_ => none

def terminal : Action → Bool
  | .resume | .recover => true
  | _ => false

def move (s : Cell) (t : Ticket) (a : Action) : Option Cell :=
  if t = s.ticket then
    (edge s.phase a).map fun p => ⟨if terminal a then next t else t,p⟩
  else none

-- A right is the domain of a specific transition.
def May (s : Cell) (t : Ticket) (a : Action) := ∃ z, move s t a = some z

theorem enabled (s : Cell) (t : Ticket) (a : Action) :
    May s t a ↔ t = s.ticket ∧ (edge s.phase a).isSome = true := by
  unfold May move
  by_cases e : t = s.ticket <;> cases h : edge s.phase a <;> simp [e]

theorem rights (s : Cell) (t : Ticket) :
    (May s t .submit ↔ t = s.ticket ∧ s.phase = .owned) ∧
    (May s t .start ↔ t = s.ticket ∧ s.phase = .ready) ∧
    (May s t .resume ↔ t = s.ticket ∧ s.phase = .committed) ∧
    (May s t .recover ↔ t = s.ticket ∧ s.phase = .revoked) := by
  simp only [enabled]
  cases s.phase <;> simp [edge]

theorem exclusiveExit (s : Cell) (t u : Ticket) :
    ¬ (May s t .resume ∧ May s u .recover) := by
  rw [(rights s t).2.2.1,(rights s u).2.2.2]
  rintro ⟨⟨_,h⟩,_,k⟩
  simp [h] at k

abbrev Request := Ticket × Action
def attempt (s : Cell) (r : Request) := (move s r.1 r.2).getD s
def exec (s : Cell) (rs : List Request) := rs.foldl attempt s

theorem monotone (s : Cell) (rs : List Request) :
    s.ticket.generation ≤ (exec s rs).ticket.generation := by
  induction rs generalizing s with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    apply Nat.le_trans _ (ih (attempt s r))
    unfold attempt move
    by_cases e : r.1 = s.ticket
    · cases h : edge s.phase r.2 <;> cases k : terminal r.2 <;> simp [e,next]
    · simp [e]

theorem oldTicket {t : Ticket} {z : Cell} (h : z.ticket = next t)
    (rs : List Request) (a : Action) : move (exec z rs) t a = none := by
  have old : t ≠ (exec z rs).ticket := by
    intro e
    have le := monotone z rs
    rw [← e,h] at le
    exact Nat.not_succ_le_self _ le
  simp [move,old]

theorem retired {s z : Cell} {t : Ticket} {a : Action}
    (ok : move s t a = some z) (done : terminal a = true)
    (rs : List Request) (b : Action) : move (exec z rs) t b = none := by
  have eq := ((enabled s t a).mp ⟨z,ok⟩).1
  cases h : edge s.phase a <;> simp [move,← eq,h,done] at ok
  apply oldTicket
  rw [← ok]

-- At a single generation, every accepted non-timeout transition
-- strictly increases rank or advances to another generation.
def rank : Phase → Nat
  | .owned => 0
  | .ready => 1
  | .busy => 2
  | .stopping => 3
  | .committed | .revoked => 4

def progress (s : Cell) := 5*s.ticket.generation + rank s.phase

theorem gain {s z : Cell} {t : Ticket} {a : Action}
    (ok : move s t a = some z) (effect : a ≠ .timeout) :
    progress s < progress z := by
  have he := ((enabled s t a).mp ⟨z,ok⟩).1
  subst t
  cases s with
  | mk t p =>
    cases p <;> cases a <;> simp [move,edge,terminal] at ok effect <;>
      subst z <;> simp [progress,next,rank] <;> omega

theorem grows (s : Cell) (rs : List Request) : progress s ≤ progress (exec s rs) := by
  induction rs generalizing s with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    apply Nat.le_trans _ (ih (attempt s r))
    by_cases h : r.2 = .timeout
    · by_cases e : r.1 = s.ticket <;> simp [attempt,move,e,h,edge,terminal]
    · unfold attempt
      cases e : move s r.1 r.2 with
      | none => exact Nat.le_refl _
      | some z => exact Nat.le_of_lt (gain e h)

theorem singleStart {s z : Cell} {t : Ticket} (ok : move s t .start = some z)
    (rs : List Request) : ¬ May (exec z rs) t .start := by
  rw [(rights _ _).2.1]
  obtain ⟨ht,hp⟩ := (rights s t).2.1.mp ⟨z,ok⟩
  rintro ⟨e,f⟩
  have k := Nat.lt_of_lt_of_le (gain ok (by decide)) (grows z rs)
  simp [progress,← e,← ht,hp,f] at k

-- A failed race loser cannot settle even after arbitrarily many retries.
def locked (p : Phase) (t : Ticket) (s : Cell) : Prop :=
  t.generation < s.ticket.generation ∨ (s.ticket = t ∧ s.phase = p)

theorem persists {p : Phase} (hp : p = .revoked ∨ p = .committed)
    (t : Ticket) (s : Cell) (rs : List Request) (h : locked p t s) :
    locked p t (exec s rs) := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih =>
    apply ih
    rcases h with old | ⟨e,f⟩
    · exact .inl (Nat.lt_of_lt_of_le old (monotone s [r]))
    by_cases er : r.1 = t
    · rcases hp with rfl|rfl <;> cases k : r.2 <;>
        simp [locked,attempt,move,er,e,f,k,terminal,edge,next]
    · simp [locked,attempt,move,er,e,f]

theorem noLateCommit (t : Ticket) (rs : List Request) :
    ¬ May (exec ⟨t,.revoked⟩ rs) t .commit := by
  have h := persists (.inl rfl) t ⟨t,.revoked⟩ rs (.inr ⟨rfl,rfl⟩)
  rw [enabled]
  rintro ⟨e,u⟩
  rcases h with old|⟨_,k⟩
  · exact Nat.lt_irrefl _ (congrArg Ticket.generation e ▸ old : t.generation < t.generation)
  · simp [k,edge] at u

theorem noLateRecovery (t : Ticket) (rs : List Request) :
    ¬ May (exec ⟨t,.committed⟩ rs) t .recover := by
  have h := persists (.inr rfl) t ⟨t,.committed⟩ rs (.inr ⟨rfl,rfl⟩)
  rw [(rights _ _).2.2.2]
  rintro ⟨e,u⟩
  rcases h with old|⟨_,k⟩
  · rw [← e] at old; exact Nat.lt_irrefl _ old
  · simp [k] at u

-- General frame rule for local transformations of an existing authority.
section Local
variable {I S : Type} [DecidableEq I]

def localUpdate (h : Heap I S) (i : I) (f : S → Option S) : Option (Heap I S) := do
  let x ← h i
  let y ← f x
  return writeAt h i y

theorem frame {h g u : Heap I S} {i : I} {f : S → Option S}
    (ok : localUpdate h i f = some u) (sep : Apart h g) :
    localUpdate (union h g) i f = some (union u g) ∧ Apart u g := by
  cases a : h i with
  | none => simp [localUpdate,a] at ok
  | some x =>
    cases b : f x with
    | none => simp [localUpdate,a,b] at ok
    | some y =>
      simp [localUpdate,a,b] at ok
      subst u
      have eq : writeAt (union h g) i y = union (writeAt h i y) g := by
        funext j; by_cases e : j = i <;> simp [writeAt,union,e]
      have r : union h g i = some x := by simp [union,a]
      refine ⟨by simp [localUpdate,r,b,eq],?_⟩
      intro j
      by_cases e : j = i
      · subst j; exact .inr ((sep i).resolve_left (by simp [a]))
      · simpa [writeAt,e] using sep j

-- Changing generation or kind of right cannot make overlapping allocations disjoint.
def Has (h : Heap I Cell) (i : I) (t : Ticket) (a : Action) :=
  ∃ s, h i = some s ∧ May s t a

omit [DecidableEq I] in
theorem conflict {h g : Heap I Cell} {i : I} {t u : Ticket} {a b : Action}
    (l : Has h i t a) (r : Has g i u b) : ¬ Apart h g := by
  obtain ⟨_,x,_⟩ := l
  obtain ⟨_,y,_⟩ := r
  exact exclusive x y

theorem frameTrace {h g : Heap I Cell} {i : I} {s : Cell}
    (atKey : h i = some s) (sep : Apart h g) (rs : List Request) :
    let u := writeAt h i (exec s rs)
    localUpdate (union h g) i (fun x => some (exec x rs)) = some (union u g) ∧ Apart u g :=
  frame (by simp [localUpdate,atKey]) sep

end Local

-- Exactly when can a public view decide a private predicate?
theorem observable {W O : Type} (view : W → O) (safe : W → Prop) :
    (∃ decideOn : O → Prop, ∀ w, decideOn (view w) ↔ safe w) ↔
    ∀ x y, view x = view y → (safe x ↔ safe y) := by
  constructor
  · rintro ⟨d,h⟩ x y e
    rw [← h x,← h y,e]
  · intro h
    refine ⟨fun o => ∃ w, view w = o ∧ safe w, fun w => ⟨?_,fun p => ⟨w,rfl,p⟩⟩⟩
    rintro ⟨x,e,k⟩
    exact (h x w e).mp k

-- With incomplete observations, the largest sound policy requires
-- safety in every compatible concrete state.
def certain {W O : Type} (view : W → O) (safe : W → Prop) (o : O) :=
  ∀ w, view w = o → safe w

theorem maximal {W O : Type} (view : W → O) (safe : W → Prop) (permit : O → Prop) :
    (∀ w, permit (view w) → safe w) ↔ (∀ o, permit o → certain view safe o) := by
  constructor
  · intro h o po w e
    exact h w (e.symm ▸ po)
  · intro h w p
    exact h _ p w rfl

def visible (s : Cell) := (s.ticket,s.phase == .owned)

theorem unknown (t : Ticket) :
    ¬ ∃ d : Ticket × Bool → Prop, ∀ s, d (visible s) ↔ May s t .recover := by
  intro h
  have k := (observable visible (fun s => May s t .recover)).mp h
    ⟨t,.revoked⟩ ⟨t,.committed⟩ rfl
  simp [enabled,edge] at k

-- Connect the authoritative decision to the earlier typed boundary.
-- The key identifying the resource is chosen by the trusted caller.
section Gate
open Boundary
variable {C X L : Type} {A : C → Type} [DecidableEq C]

def exitOf (m : Message A) : Action := if m.answer.isSome then .resume else .recover

def gate (s : Cell) (b : State A X L) (m : Message A) :
    Option (Cell × Change A X L) := do
  let z ← move s m.ticket (exitOf m)
  let r ← accept b m
  return ({z with phase := if r.1.slot.isSome then .ready else .owned},r)

theorem gateOnce {s z : Cell} {b : State A X L} {m : Message A} {r : Change A X L}
    (h : gate s b m = some (z,r)) :
    z.ticket = r.1.ticket ∧ z.phase = (if r.1.slot.isSome then .ready else .owned) ∧
    r.2.map Prod.snd ++ held r.1 = held b ∧
    ∀ rs a, move (exec z rs) m.ticket a = none := by
  cases e : move s m.ticket (exitOf m) with
  | none => simp [gate,e] at h
  | some v =>
    cases k : accept b m with
    | none => simp [gate,e,k] at h
    | some u =>
      simp [gate,e,k] at h
      obtain ⟨rfl,rfl⟩ := h
      have d : terminal (exitOf m) = true := by unfold exitOf; split <;> rfl
      obtain ⟨ht,hr,hc⟩ := accepted k
      have vt : v.ticket = next m.ticket := by
        have he := ((enabled s m.ticket (exitOf m)).mp ⟨v,e⟩).1
        cases f : edge s.phase (exitOf m) <;> simp [move,he,f,d] at e
        subst v
        rw [he]
      refine ⟨?_,rfl,hc,oldTicket vt⟩
      change v.ticket = _
      rw [vt,ht,hr]

theorem recoverOnly (s : Cell) (t : Ticket) (p : Pending A X L) :
    (∃ z, gate s ⟨t,some p⟩ ⟨t,p.op,none⟩ = some z) ↔
      t = s.ticket ∧ s.phase = .revoked := by
  rw [← (rights s t).2.2.2]
  simp [gate,exitOf,accept,May]
  cases move s t .recover <;> simp [settle]
-- The worker records the actual answer at the decision point.
-- Only one winner is installed. Delivery takes no caller-supplied payload.
inductive Decision (A : C → Type)
  | success (c : C) (value : A c)
  | canceled (c : C)

def record (t : Ticket) : Decision A → Cell × Message A
  | .success c v => (⟨t,.committed⟩,⟨t,c,some v⟩)
  | .canceled c => (⟨t,.revoked⟩,⟨t,c,none⟩)

-- A decision must follow a legal provider transition. A delayed
-- cancellation request in busy only sets stopping; it does not decide.
def install (s : Cell) (expected : C) (m : Message A) : Option (Cell × Decision A) := do
  if m.op ≠ expected then none else
  match m.answer with
  | some a =>
    let u ← move s m.ticket .commit
    return (u,.success m.op a)
  | none =>
    let u ← move s m.ticket (if s.phase == .ready then .cancel else .fence)
    return (u,.canceled m.op)

theorem installed {expected : C} {s u : Cell} {m : Message A} {d : Decision A}
    (h : install s expected m = some (u,d)) : record m.ticket d = (u,m) := by
  obtain ⟨t,p⟩ := s
  obtain ⟨v,c,a⟩ := m
  by_cases matchOp : c = expected
  case neg => simp [install,matchOp] at h
  by_cases e : v = t
  · subst v
    cases p <;> cases a <;> simp [install,matchOp,move,edge,terminal] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;> subst expected <;> rfl
  · cases a <;> simp [install,matchOp,move,e] at h

theorem uniqueWinner {expected : C} {s u : Cell} {m : Message A} {d : Decision A}
    (h : install s expected m = some (u,d)) (rs : List Request) (n : Message A)
    (same : n.ticket = m.ticket) : install (exec u rs) expected n = none := by
  by_cases matchOp : n.op = expected
  case neg => simp [install,matchOp]
  have hu := congrArg Prod.fst (installed h)
  have k : u.phase = .revoked ∨ u.phase = .committed := by
    change (record m.ticket d).1 = u at hu
    rw [← hu]; cases d <;> simp [record]
  have t : u.ticket = m.ticket := by
    change (record m.ticket d).1 = u at hu
    rw [← hu]; cases d <;> rfl
  rcases persists k m.ticket u rs (.inr ⟨t,rfl⟩) with old|⟨ht,hp⟩
  · have ne : n.ticket ≠ (exec u rs).ticket := by
      rw [same]
      intro eq
      rw [← eq] at old
      exact Nat.lt_irrefl _ old
    cases e : n.answer <;> simp [install,matchOp,e,move,ne]
  · rcases k with a|a <;> cases e : n.answer <;>
      simp [install,matchOp,e,move,same,ht,hp,a,edge]

def deliverDecision (t : Ticket) (d : Decision A) (b : State A X L) :=
  gate (record t d).1 b (record t d).2

theorem successStored (t : Ticket) (p : Pending A X L) (a : A p.op) :
    let r := advance (next t) p.escrow (p.resume a)
    deliverDecision t (.success p.op a) ⟨t,some p⟩ =
      some (⟨next t,if r.1.slot.isSome then .ready else .owned⟩,r) := by
  simp [deliverDecision,record,gate,exitOf,move,edge,terminal,accept,settle]

theorem canceledStored (t : Ticket) (p : Pending A X L) :
    deliverDecision t (.canceled p.op) ⟨t,some p⟩ =
      some (⟨next t,.owned⟩,⟨next t,none⟩,[(none,p.escrow)]) := by
  simp [deliverDecision,record,gate,exitOf,move,edge,terminal,accept,settle]

theorem duplicateStored (t : Ticket) (d : Decision A) (b : State A X L)
    {z : Cell} {r : Change A X L} (h : deliverDecision t d b = some (z,r)) :
    deliverDecision t d r.1 = none := by
  have ok : gate (record t d).1 b (record t d).2 = some (z,r) := h
  have neq : (record t d).2.ticket ≠ r.1.ticket := by
    intro eq
    have k := (gateOnce ok).2.2.2 [] .timeout
    change move z _ .timeout = none at k
    simp [move,eq,← (gateOnce ok).1,edge] at k
  simp [deliverDecision,gate,stale _ _ neq]

end Gate
end Yuta.K11.H.Authority
