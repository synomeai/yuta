import K10.Retry

namespace Yuta.K10.Retry
open Research K70.Rights K76 K84 K81.Ticket

structure Request where
  id : Nat
  content : Nat
  deriving DecidableEq, Repr

inductive Provider | blue | green deriving DecidableEq, Repr
inductive Reply | accepted | refused | lost deriving DecidableEq, Repr

-- A lost acknowledgement in this host is a commit with an invisible result.
-- Only an explicit rejection can return a new capability.
def Reply.committed (r : Reply) := decide (r ≠ .refused)

structure Checkpoint where
  request : Request
  key : Key
  history : List Bool
  deriving DecidableEq

structure Deployment where
  request : Request
  key : Key
  first : Provider
  second : Provider
  transfer : Option Checkpoint
  keepResponse : Bool := true
  deriving DecidableEq

def expected (d : Deployment) : Checkpoint := ⟨d.request,next d.key,[false]⟩

def Ready (c : Client) (d : Deployment) :=
  d.keepResponse = true ∧
    (c.retry = true → d.first ≠ d.second → d.transfer = some (expected d))

instance (c : Client) (d : Deployment) : Decidable (Ready c d) := by
  unfold Ready; infer_instance

structure Certificate where
  verified : Verified
  target : Deployment
  ready : Ready verified.client target

def certify (src : String) (d : Deployment) : Except String Certificate := do
  let v ← verify src
  unless d.keepResponse do throw "cannot erase a response used for branching"
  if h : Ready v.client d then return ⟨v,d,h⟩
  else throw "missing or mismatched refusal checkpoint"

-- An externally proposed client and operation assignment must match the
-- checked image. Never execute an unchecked replacement after comparison.
def bindImage (cert : Certificate) (client : Client) (d : Deployment) :
    Except String Certificate := do
  if cert.verified.client = client then
    if cert.target = d then .ok cert else .error "deployment changed after verification"
  else .error "evidence belongs to a different client"

theorem bound {cert : Certificate} {client : Client} {d : Deployment}
    (h : bindImage cert client d = .ok out) :
    cert.verified.client = client ∧ cert.target = d ∧ cert = out := by
  by_cases a : cert.verified.client = client <;> by_cases b : cert.target = d <;>
    simp [bindImage,a,b] at h ⊢
  exact h

def start (k : Key) : Ledger := ⟨fun a => {k with address := a},k,1,0,0⟩

theorem initial (k : Key) :
    Inv (Shares.empty : Shares.Part 1) (.boundary (.held 0)) (start k) := by
  refine ⟨rfl,?_⟩
  intro u j
  by_cases h : u = k
  · subst u; simp [start,Shares.add,Shares.full,Shares.empty]
  · simp [start,Shares.add,Shares.full,Shares.empty,h]

-- The exported checkpoint corresponds to the concrete post-refusal key.
theorem handoff (b : Certificate) (retry : b.verified.client.retry = true)
    (switch : b.target.first ≠ b.target.second) :
    b.target.transfer = some ⟨b.target.request,
      (settle (take (start b.target.key)) false).key,[false]⟩ :=
  b.ready.2 retry switch

abbrev Host := Provider → Nat → Request → Reply

def destination (d : Deployment) (i : Nat) := if i = 0 then d.first else d.second

-- The replacement reads the request from the imported refusal record.
-- Unreachable destinations (e.g. a single-attempt client) need no import.
def delivered (d : Deployment) (i : Nat) :=
  if i = 0 ∨ d.first = d.second then d.request
  else (d.transfer.map Checkpoint.request).getD d.request

theorem sameRequest (b : Certificate) (again : b.verified.client.retry = true) :
    delivered b.target 1 = b.target.request := by
  by_cases same : b.target.first = b.target.second
  · simp [delivered,same]
  · simp [delivered,same,b.ready.2 again same,expected]

def answer (d : Deployment) (host : Host) (i : Nat) :=
  host (destination d i) i (delivered d i)

def policy (d : Deployment) (host : Host) (i : Nat) := (answer d host i).committed

def dispatch (b : Certificate) (host : Host) :=
  runClient b.verified (policy b.target host) (start b.target.key)

theorem dispatchSafe (b : Certificate) (host : Host)
    (h : dispatch b host = some (tr,z,l)) :
    tr.filterMap id = history b.verified.client.retry (policy b.target host 0)
      (policy b.target host 1) ∧
    ((tr.filterMap id).filter id).length ≤ 1 ∧
    Inv (Shares.empty : Shares.Part 1) (.boundary z.1) l ∧
    l.key.address = b.target.key.address := by
  obtain ⟨e,_,inv,addr⟩ := actualHistory _ _ _ (initial _) h
  exact ⟨e,by rw [e]; exact atMostOne ..,inv,addr⟩

structure Event where
  provider : Provider
  request : Request
  reply : Reply
  deriving DecidableEq

def events (d : Deployment) (host : Host) (tr : List Bool) : List Event :=
  tr.zipIdx.map fun (_,i) => ⟨destination d i,delivered d i,answer d host i⟩

def writes (req : Request) (tr : List Bool) :=
  (tr.filter id).map fun _ => req

theorem lostStops (b : Certificate) (host : Host)
    (lost : answer b.target host 0 = .lost)
    (h : dispatch b host = some (tr,z,l)) :
    tr.filterMap id = [true] ∧ writes b.target.request (tr.filterMap id) = [b.target.request] := by
  rw [(dispatchSafe b host h).1]
  simp [history,policy,lost,Reply.committed,writes]

structure Report where
  trace : List Event
  journal : List Request
  held : Option Key
  epoch : Nat
  deriving DecidableEq

def report (d : Deployment) (host : Host) (rs : List Bool) (i : Public) (l : Ledger) : Report :=
  let held := match i with
    | .spent => none
    | .held _ => some l.key
  ⟨events d host rs,writes d.request rs,held,l.key.epoch⟩

def execute (b : Certificate) (host : Host) : Except String Report :=
  match dispatch b host with
  | none => .error "execution failed"
  | some (tr,z,l) =>
    let rs := tr.filterMap id
    let r := report b.target host rs z.1 l
    if r.trace.map (·.reply.committed) = rs then .ok r else .error "response mismatch"

theorem completes (b : Certificate) (host : Host) : ∃ r, execute b host = .ok r := by
  obtain ⟨tr,z,l,h,_⟩ := preserved b.verified (policy b.target host) _ (initial b.target.key)
  change dispatch b host = _ at h
  have hist := (dispatchSafe b host h).1
  unfold execute
  rw [h]
  dsimp only
  rw [hist]
  split
  · exact ⟨_,rfl⟩
  · rename_i bad
    exfalso
    apply bad
    cases b.verified.client.retry <;> cases ha : policy b.target host 0 <;>
      cases hb : policy b.target host 1 <;>
      simp [history,report,events,List.zipIdx,policy] at ha hb ⊢ <;> simp [ha,hb]

theorem reportSafe (b : Certificate) (host : Host) (h : execute b host = .ok r) :
    r.journal.length ≤ 1 ∧ (r.held.isSome = true ↔ r.journal = []) ∧
    r.journal = writes b.target.request (r.trace.map (·.reply.committed)) := by
  unfold execute at h
  cases e : dispatch b host with
  | none => rw [e] at h; contradiction
  | some result =>
    obtain ⟨tr,z,l⟩ := result
    rw [e] at h
    dsimp only at h
    split at h
    · rename_i same
      cases h
      have one := (dispatchSafe b host e).2.1
      obtain ⟨hist,tag,_⟩ := actualHistory _ _ _ (initial _) e
      refine ⟨by simpa [report,writes] using one,?_,by rw [same]; rfl⟩
      rw [hist] at tag ⊢
      cases hz : z.1 <;> rw [hz] at tag <;>
        cases hr : b.verified.client.retry <;> cases ha : policy b.target host 0 <;>
        cases hb : policy b.target host 1 <;>
        simp [hr,ha,hb,report,writes,history,K82.tag] at tag ⊢
    · contradiction

-- A separate recovery probe: the append log is independent of the
-- deduplication record. Lost acknowledgement must not enable blind retry.
structure Store where
  journal : List Request
  seen : List Request
  deriving DecidableEq

def appendOnce (s : Store) (r : Request) : Option Store :=
  match s.seen.find? (fun old => old.id == r.id) with
  | some old => if old = r then some s else none
  | none => some ⟨s.journal ++ [r], r :: s.seen⟩

def committed (r : Request) : Store := ⟨[r],[r]⟩

theorem retained (r : Request) : appendOnce (committed r) r = some (committed r) := by
  simp [appendOnce,committed]

theorem duplicateAfterLoss (r : Request) :
    appendOnce {committed r with seen := []} r = some ⟨[r,r],[r]⟩ := by
  simp [appendOnce,committed]

end Yuta.K10.Retry
