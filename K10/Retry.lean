import K10.Parser
import research.K83
import research.K9

namespace Yuta.K10.Retry
open Research K81 K81.Ticket K76 K84
open Std.Internal.Parsec Std.Internal.Parsec.String

-- A small surface fragment. Resolve both exits before consulting the host.
structure Client where
  label : String
  retry : Bool
  deriving DecidableEq, Repr

private def one : Parser String := do
  let [x] ← argsOf name | fail "exactly one linear ticket required"
  return x

private def submit (current : String) : Parser String := do
  kw "submit"
  if (← one) != current then fail "stale or unknown ticket"
  sym "{"
  kw "accepted"; sym "=>"; kw "done"; sym ";"
  kw "refused"
  let x ← one
  if x == current then fail "refusal needs a fresh binding"
  sym "=>"
  return x

private def giveBack (x : String) : Parser Unit := do
  kw "return"
  if (← one) != x then fail "must return the latest ticket"
  sym ";"

def parseClient : Parser Client := do
  ws; kw "Impl"; let label ← name; sym "{"
  kw "fn"; kw "deliver"; let t ← one; sym "{"
  let u ← submit t
  let again := (← peek?) == some 's'
  if again then
    let v ← submit u
    if v == t then fail "ambiguous rebinding"
    giveBack v
    sym "}"
  else giveBack u
  sym "}"; sym "}"; sym "}"; eof
  return ⟨label,again⟩

inductive Receipt : Public → Type where
  | accepted : Receipt .spent
  | returned (n : Nat) : Receipt (.held n)

def stop (n : Nat) : (r : Bool) → Comp high Receipt (exit n r)
  | true => .ret .accepted
  | false => .ret (.returned (n+1))

def body (again : Bool) (ref : Nat := 1) : Comp high Receipt (.held 0) :=
  .ask (.submit 0 0) fun r => match (show Bool from r) with
    | true => .ret .accepted
    | false => if again then .ask (.submit 1 ref) (stop 1) else .ret (.returned 1)

def lowered (c : Client) := lower (translate fresh) (body c.retry)

structure Verified where
  client : Client
  branches : audit (lowered client) = true
  opening : K83.checkAt 1 K83.ok = true

def verify (src : String) : Except String Verified := do
  let c ← parseClient.run src
  if h : audit (lowered c) = true then
    if k : K83.checkAt 1 K83.ok = true then return ⟨c,h,k⟩
    else throw "invalid refusal split"
  else throw "invalid ticket on some path"

-- Run the actual K7 split on the refused payload. Keep the witness erased.
def reopen (l : Ledger) : Option Ledger := do
  let some (.pair (some (.atom a)) none) :=
    (K7.compile 24 K83.input K83.ok).bind (K7.run 12 (K83.env l.key.address))
    | none
  return {l with key := {l.key with address := a}}

theorem reopened (l : Ledger) : reopen l = some l := by
  unfold reopen
  rw [K83.identityRun]
  rfl

def machine (allow : Nat → Bool) :
    Handler low Concrete (Out Private.boundary Receipt) (Option Bool) (Result Receipt × Ledger) where
  step := by
    intro i cmd l
    cases cmd with
    | take m x => exact (K9.vm Receipt allow).step (.take m x) l
    | settle m => exact do
        let z ← (K9.vm Receipt allow).step (.settle m) l
        let next ← if allow m then some z.2.2 else reopen z.2.2
        return ⟨z.1,z.2.1,next⟩
  finish := (K9.vm Receipt allow).finish

theorem sameVM (allow : Nat → Bool) : machine allow = K9.vm Receipt allow := by
  unfold machine
  congr 1
  funext i cmd l
  cases cmd with
  | take => rfl
  | settle m =>
    simp [reopened,K9.vm]

def runClient (v : Verified) (allow : Nat → Bool) (initial : Ledger) :=
  K76.run (machine allow) (lowered v.client) initial

theorem preserved (v : Verified) (allow : Nat → Bool) (l : Ledger)
    {frame : Shares.Part (n+1)} (start : Inv frame (.boundary (.held 0)) l) :
    ∃ tr z final, runClient v allow l = some (tr,z,final) ∧
      K76.run (upper Receipt allow) (body v.client.retry) () = some (observe (tr,z)) ∧
      Inv frame (.boundary z.1) final ∧ final.key.address = l.key.address := by
  unfold runClient
  rw [sameVM]
  exact K9.execute _ allow l start ((Ticket.reflect _).mp v.branches)

-- Observable histories include a refusal only before commit.
def history (again a b : Bool) :=
  if a then [true] else if again then [false,b] else [false]

def summary (z : List Bool × Result Receipt) := (z.1,K82.tag z.2.1)

theorem upperHistory (again : Bool) (allow : Nat → Bool) :
    (K76.run (upper Receipt allow) (body again) ()).map summary =
      some (history again (allow 0) (allow 1), (history again (allow 0) (allow 1)).any id) := by
  have step (m : Nat) : (upper Receipt allow).step (Ask.submit m m) () =
      some ⟨allow m,allow m,()⟩ := by
    change (if m = m then some (⟨allow m,allow m,()⟩ : Σ _ : Bool, Bool × Unit) else none) = _
    rw [ite_eq_left rfl]; rfl
  unfold body
  erw [K76.run,step 0]
  cases h : allow 0
  · cases again
    · rfl
    · change ((K76.run (upper Receipt allow) (.ask (Ask.submit 1 1) (stop 1)) ()).map
        (prepend false)).map summary = _
      erw [K76.run,step 1]
      cases allow 1 <;> rfl
  · rfl

theorem actualHistory (v : Verified) (allow : Nat → Bool) (l : Ledger)
    {frame : Shares.Part (n+1)} (start : Inv frame (.boundary (.held 0)) l)
    (h : runClient v allow l = some (tr,z,final)) :
    tr.filterMap id = history v.client.retry (allow 0) (allow 1) ∧
    K82.tag z.1 = (tr.filterMap id).any id ∧
    Inv frame (.boundary z.1) final ∧ final.key.address = l.key.address := by
  obtain ⟨_,_,_,runEq,hi,inv,addr⟩ := preserved v allow l start
  rw [h] at runEq
  cases runEq
  have obs := upperHistory v.client.retry allow
  rw [hi] at obs
  have e : tr.filterMap id = history v.client.retry (allow 0) (allow 1) :=
    congrArg Prod.fst (Option.some.inj obs)
  refine ⟨e,?_,inv,addr⟩
  rw [e]
  exact congrArg Prod.snd (Option.some.inj obs)

theorem atMostOne (again a b : Bool) :
    ((history again a b).filter id).length ≤ 1 := by
  cases again <;> cases a <;> cases b <;> decide

end Yuta.K10.Retry
