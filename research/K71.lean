import research.K70Borrow
import research.K70Rights

namespace Research.K71
open Yuta.K7 K70.Borrow K70.Rights

-- Full, Left, Right, lend, peek, close, address, owner.
def kinds := Ctx.bind types .ghostReuse (.univ 0)
def guarded (a b : Term n) := Term.pi .many .erased a (wk b)
def response (a : Term n) := Term.sigma .reuse .erased key (wk a)
def loanAPI := Ctx.bind kinds .reuse
  (guarded (.var 2) (arrow key (.sigma .erased .erased (.var 1) (.var 1))))
def peekAPI := Ctx.bind loanAPI .reuse
  (guarded (.var 2) (arrow key (response (.var 2))))
def api (boxed : Bool) := Ctx.bind peekAPI .reuse
  (guarded (.var 3) (guarded (.var 2) (arrow key (if boxed then response (.var 4) else .var 4))))
def ctx (boxed : Bool) := Ctx.bind (.bind (api boxed) .reuse key) .erased (.var 6)
def lend : Term 8 := .app (.app (.var 4) (.var 0)) (.var 1)
def peek : Term 10 := .app (.app (.var 5) (.var 1)) (.var 3)
def closeCall (bad : Bool) : Term 12 :=
  .app (.app (.app (.var 6) (.var 0)) (.var (if bad then 0 else 2))) (.var 5)
def client (boxed : Bool) (bad := false) : Term 8 :=
  .split lend (response (.var 8))
    (.split peek (response (.var 10))
      (if boxed then
        .split (closeCall bad) (response (.var 12))
          (.pack (response (.var 13)) (.var 3) (.var 0))
       else .pack (response (.var 11)) (.var 1) (closeCall bad)))

def generated (b : Bool) := compile 16 (ctx b) (client b false)
def call (f x : Nat) := Code.app (.var f) (.var x)
example : generated true = some
    (.split (call 3 0) (.split (call 2 0) (.split (call 2 1) (.pack (some (.var 1)) none)))) := rfl
example : generated false = some
    (.split (call 3 0) (.split (call 2 0) (.pack (some (.var 0)) none))) := rfl
#guard (check 16 (ctx true) (client true true)).isNone

inductive Op | acquire | lend | peek | close deriving DecidableEq, Repr
inductive Slot | address | op (o : Op) | value | status deriving DecidableEq

-- Restricted strict Program adapter. Each live call must use the input address.
-- A split of two erased fields binds no slots. The final value must come from peek.
def decode : Code → List Slot → Option (List Op)
  | .split (.app (.var i) (.var j)) body, env => do
    let .op op ← env[i]? | none
    guard (env[j]? = some .address)
    let more := match op with
      | .lend => env
      | .peek => .value :: env
      | _ => .status :: env
    return op :: (← decode body more)
  | .pack (some (.var i)) none, env => do
    guard (env[i]? = some .value)
    return []
  | _, _ => none

def route (boxed : Bool) := (generated boxed).bind fun c =>
  decode c [.address,.op .close,.op .peek,.op .lend]

def round : List Op := [.lend,.peek,.close]
theorem routed : route true = some round := rfl
theorem lostClose : route false = some [.lend,.peek] := rfl

inductive Phase | free | owned | loan deriving DecidableEq, Repr
structure World where
  k : Key
  phase : Phase
  v : Nat
  deriving DecidableEq

-- Provider reserve and client holdings are proof data.
abbrev Ledger := List Ticket × List Ticket
def books (w : World) : Ledger :=
  let cell : Cell := ⟨w.k, decide (w.phase = .loan), w.v⟩
  if w.phase = .free then (inventory cell, []) else ([], inventory cell)

theorem total (w : World) :
    let all := (books w).1 ++ (books w).2
    all.Nodup ∧ (all.map weight).sum = 2 ∧ ∀ t ∈ all, t.key = w.k := by
  have h := inventoryExact ⟨w.k,decide (w.phase = .loan),w.v⟩
  unfold books
  split <;> simpa using h

-- A reply is present only on read. The other operations still have a control step.
abbrev Answer := Option Nat
def spec (w : World) (a : Nat) (op : Op) : Option (Answer × World) :=
  if a ≠ w.k.address then none else
  match op, w.phase with
  | .acquire, .free => some (none,{w with phase := .owned})
  | .lend, .owned => some (none,{w with phase := .loan})
  | .peek, .loan => some (some w.v,w)
  | .close, .loan => some (none,⟨next w.k,.owned,w.v⟩)
  | _, _ => none

-- The two executable stores contain neither tickets nor epochs.
structure Store where
  addr : Nat
  p : Phase
  value : Nat
  deriving DecidableEq

def direct (s : Store) (a : Nat) (op : Op) : Option (Answer × Store) :=
  if a ≠ s.addr then none else
  match op, s.p with
  | .acquire, .free => some (none,{s with p := .owned})
  | .lend, .owned => some (none,{s with p := .loan})
  | .peek, .loan => some (some s.value,s)
  | .close, .loan => some (none,{s with p := .owned})
  | _, _ => none

-- None = reserved by provider, some false = owner, some true = loan.
abbrev Compact := Nat × Option Bool × Nat
def flag : Phase → Option Bool
  | .free => none | .owned => some false | .loan => some true

def compact (s : Compact) (a : Nat) (op : Op) : Option (Answer × Compact) := do
  guard (a = s.1)
  let (p,v) := s.2
  match op with
  | .acquire => guard p.isNone; return (none,s.1,some false,v)
  | .lend => guard (p = some false); return (none,s.1,some true,v)
  | .peek => guard (p = some true); return (some v,s)
  | .close => guard (p = some true); return (none,s.1,some false,v)

abbrev Exec (S : Type) := S → Nat → Op → Option (Answer × S)
structure Provider (S : Type) where
  erase : World → S
  run : Exec S
  -- Public evidence semantics: actual outstanding claims and accepted returns.
  claims : World → Ledger
  accepts : World → List Ticket → Prop

def authorized (w : World) (ts : List Ticket) :=
  w.phase = .loan ∧ ts = [⟨w.k,.left⟩,⟨w.k,.right⟩]

def primary : Provider Store :=
  ⟨fun w => ⟨w.k.address,w.phase,w.v⟩,direct,books,authorized⟩
def secondary : Provider Compact :=
  ⟨fun w => (w.k.address,flag w.phase,w.v),compact,books,authorized⟩

variable {S : Type}
structure Laws (p : Provider S) : Prop where
  simulate : ∀ w a op, p.run (p.erase w) a op =
    (spec w a op).map (fun (r,u) => (r,p.erase u))
  balance : ∀ w, p.claims w = books w
  returns : ∀ w ts, p.accepts w ts ↔ authorized w ts

theorem firstOK : Laws primary := by
  refine ⟨?_,fun _ => rfl,fun _ _ => Iff.rfl⟩
  rintro ⟨k,p,v⟩ a op
  by_cases e : a = k.address
  · cases p <;> cases op <;> simp [spec,primary,direct,e,next]
  · simp [spec,primary,direct,e]

theorem secondOK : Laws secondary := by
  refine ⟨?_,fun _ => rfl,fun _ _ => Iff.rfl⟩
  rintro ⟨k,p,v⟩ a op
  by_cases e : a = k.address
  · cases p <;> cases op <;> simp [spec,secondary,compact,e,next,flag,guard]
  · simp [spec,secondary,compact,e,guard]


-- Total trace includes failed operations and the last state. No rollback on error.
structure Trace (S : Type) where
  events : List (Op × Option Answer)
  final : S
  deriving DecidableEq

def trace (f : Exec S) (a : Nat) (s : S) : List Op → Trace S
  | [] => ⟨[],s⟩
  | o :: os =>
    match f s a o with
    | none => ⟨[(o,none)],s⟩
    | some (r,t) =>
      let rest := trace f a t os
      ⟨(o,some r) :: rest.events,rest.final⟩

def project (p : Provider S) (t : Trace World) : Trace S := ⟨t.events,p.erase t.final⟩

theorem simulation {p : Provider S} (ok : Laws p) (w : World) (a : Nat) (os : List Op) :
    trace p.run a (p.erase w) os = project p (trace spec a w os) := by
  induction os generalizing w with
  | nil => rfl
  | cons o os ih =>
    simp only [trace,ok.simulate]
    cases e : spec w a o with
    | none => rfl
    | some z =>
      rcases z with ⟨r,u⟩
      simp [ih,project]

-- The ghost-side contract is checked on every prefix, even after refusal.
theorem prefixBalance {p : Provider S} (ok : Laws p) (w : World) (a : Nat) (os : List Op) :
    let u := (trace spec a w os).final
    let all := (p.claims u).1 ++ (p.claims u).2
    (trace p.run a (p.erase w) os).final = p.erase u ∧
      all.Nodup ∧ (all.map weight).sum = 2 ∧ ∀ t ∈ all, t.key = u.k := by
  simp only [simulation ok,project,ok.balance]
  exact ⟨trivial,total _⟩

-- The host acquires once and invokes the same generated receiver twice.
def program (b : Bool) := (route b).map fun ops => Op.acquire :: (ops ++ ops)
def launch (p : Provider S) (w : World) (b : Bool) :=
  (program b).map (trace p.run w.k.address (p.erase w))

def events (v : Nat) : List (Op × Option Answer) :=
  [(.lend,some none),(.peek,some (some v)),(.close,some none)]

theorem twoLoans {p : Provider S} (ok : Laws p) (k : Key) (v : Nat) :
    launch p ⟨k,.free,v⟩ true =
      some ⟨(.acquire,some none) :: (events v ++ events v),
        p.erase ⟨next (next k),.owned,v⟩⟩ := by
  unfold launch program
  rw [routed]
  simp only [Option.map_some, simulation ok]
  simp [round,trace,spec,next,events,project]

theorem lost {p : Provider S} (ok : Laws p) (k : Key) (v : Nat) :
    launch p ⟨k,.free,v⟩ false =
      some ⟨[(.acquire,some none),(.lend,some none),(.peek,some (some v)),(.lend,none)],
        p.erase ⟨k,.loan,v⟩⟩ := by
  unfold launch program
  rw [lostClose]
  simp only [Option.map_some, simulation ok]
  simp [trace,spec,project]

-- Concrete countermodels. Illegal external tickets do not appear in erased traces.
def doubleIssue : Provider Store := { primary with
  claims := fun w => if w.phase = .owned then ([⟨w.k,.owner⟩],(books w).2) else books w }

def replay : Provider Store := { primary with
  accepts := fun w ts => authorized w ts ∨
    ∃ k, w.phase = .loan ∧ next k = w.k ∧ ts = [⟨k,.left⟩,⟨w.k,.right⟩] }

def mix : Provider Store := { primary with
  accepts := fun w ts => ∃ k, w.phase = .loan ∧ ts = [⟨k,.left⟩,⟨w.k,.right⟩] }

def sample : Key := ⟨0,3,1,0⟩
theorem rejectDouble : ¬ Laws doubleIssue := by
  intro ok
  have e := ok.balance ⟨sample,.owned,42⟩
  simp [doubleIssue,books] at e

theorem rejectReplay : ¬ Laws replay := by
  intro ok
  let w : World := ⟨next sample,.loan,42⟩
  have e := (ok.returns w [⟨sample,.left⟩,⟨w.k,.right⟩]).mp
    (Or.inr ⟨sample,rfl,rfl,rfl⟩)
  have h := congrArg (fun t : List Ticket => (t.head?.map fun x => x.key.epoch)) e.2
  change some 0 = some 1 at h; contradiction

theorem rejectMix : ¬ Laws mix := by
  intro ok
  let w : World := ⟨sample,.loan,42⟩
  let foreignKey := { sample with address := 4 }
  have e := (ok.returns w [⟨foreignKey,.left⟩,⟨sample,.right⟩]).mp ⟨foreignKey,rfl,rfl⟩
  have h := congrArg (fun t : List Ticket => (t.head?.map fun x => x.key.address)) e.2
  change some 4 = some 3 at h; contradiction

theorem invisible (w : World) (b : Bool) :
    launch doubleIssue w b = launch primary w b ∧ launch replay w b = launch primary w b ∧
    launch mix w b = launch primary w b := ⟨rfl,rfl,rfl⟩

-- Execute the source protocol with the K7.0 ticket operations. Refusal has no effect.
def backed (l : Ledger) (w : World) (a : Nat) (op : Op) : Option (Answer × World) := do
  if a ≠ w.k.address then none else
  let c : Cell := ⟨w.k, decide (w.phase = .loan), w.v⟩
  match op,l with
  | .acquire, ([o],[]) =>
    if o = ⟨w.k,.owner⟩ then some (none,{w with phase := .owned}) else none
  | .lend, ([],[o]) => do
    let (d,_,_) ← start c o
    return (none,⟨d.key,.loan,d.value⟩)
  | .peek, ([],[x,_]) => do
    let (v,_) ← read c x
    return (some v,w)
  | .close, ([],[x,y]) => do
    let (d,_) ← finish c x y
    return (none,⟨d.key,.owned,d.value⟩)
  | _,_ => none

theorem ticketStep {p : Provider S} (ok : Laws p) :
    (fun w => backed (p.claims w) w) = spec := by
  funext w a op
  rw [ok.balance]
  rcases w with ⟨k,f,v⟩
  cases f <;> cases op <;> simp [backed,spec,books,inventory,start,K70.Rights.read,K70.Rights.finish]

theorem ticketSimulation {p : Provider S} (ok : Laws p) (w : World) (a : Nat) (os : List Op) :
    trace p.run a (p.erase w) os =
    project p (trace (fun u => backed (p.claims u) u) a w os) := by
  rw [ticketStep ok,simulation ok]

theorem externalClose {p : Provider S} (ok : Laws p) (w : World) (l r : Ticket) :
    p.accepts w [l,r] ↔
    (finish ⟨w.k,decide (w.phase = .loan),w.v⟩ l r).isSome = true := by
  rw [ok.returns]
  simp [authorized,K70.Rights.finish]

-- A runtime defect (independent of ghost declarations): repeat acquisition succeeds.
def repeatAcquire : Provider Store := { primary with
  run := fun s a op => if op = .acquire ∧ s.p = .owned then some (none,s)
                       else direct s a op }
theorem rejectRepeat : ¬ Laws repeatAcquire := by
  intro ok
  have h := ok.simulate ⟨sample,.owned,42⟩ 3 .acquire
  simp [repeatAcquire,primary,spec,sample] at h

-- Independent traversal of the two source clients, before erasure.
-- Only first-order calls on variables are in this experiment.
def headSlot : Term n → Option Nat
  | .var i => some i.val
  | .app f (.var _) => headSlot f
  | _ => none

def requests : Term n → List (Option Op) → Option (List Op)
  | .var _, _ => some []
  | .app f (.var _), env => do
    let some op ← env[← headSlot f]? | none
    return [op]
  | .pack _ x y, env => do return (← requests x env) ++ (← requests y env)
  | .split r _ t, env => do return (← requests r env) ++ (← requests t (none :: none :: env))
  | _, _ => none

def source (b : Bool) := requests (client b false)
  [none,none,some .close,some .peek,some .lend,none,none,none]

theorem before (b : Bool) : source b = some round := by cases b <;> rfl

theorem generatedSimulation {p : Provider S} (ok : Laws p) (w : World) :
    (route true).map (trace p.run w.k.address (p.erase w)) =
    (source true).map (fun ops =>
      project p (trace (fun u => backed (p.claims u) u) w.k.address w ops)) := by
  rw [routed,before]
  exact congrArg some (ticketSimulation ok w w.k.address round)

-- Only admit the receiver whose control trace actually contains the close.
-- Proof arguments vanish. No testing of arbitrary candidate laws at runtime.
def linked (p : Provider S) (_ : Laws p) (b : Bool) (k : Key) (v : Nat) :=
  if route b = source b then launch p ⟨k,.free,v⟩ b else none

theorem preflight {p : Provider S} (ok : Laws p) (k : Key) (v : Nat) :
    linked p ok false k v = none := by
  simp [linked,before,lostClose,round]

theorem exchange (k : Key) (v : Nat) :
    (linked primary firstOK true k v).map Trace.events =
      (linked secondary secondOK true k v).map Trace.events := by
  simp [linked,before,routed,twoLoans firstOK,twoLoans secondOK]

end Research.K71
