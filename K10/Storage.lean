import K10.RetryHost

namespace Yuta.K10.Storage
open Retry Research K76

abbrev Records := List Request

structure Device where
  State : Type
  load : Records → State
  read : State → Records
  step : State → Request → Bool → State

-- A local contract. In particular, no dependence on the retry policy.
structure Contract (d : Device) : Prop where
  initial : ∀ xs, d.read (d.load xs) = xs
  append : ∀ s x, d.read (d.step s x true) = d.read s ++ [x]
  refused : ∀ s x, d.read (d.step s x false) = d.read s

structure Verified where
  device : Device
  law : Contract device

def applyAll (d : Device) (x : Request) (s : d.State) (rs : List Bool) :=
  rs.foldl (fun a r => d.step a x r) s

theorem prefixRead {d : Device} (law : Contract d) (x : Request)
    (s : d.State) (rs : List Bool) :
    d.read (applyAll d x s rs) = d.read s ++ writes x rs := by
  induction rs generalizing s with
  | nil => simp [applyAll,writes]
  | cons a rest ih =>
    change d.read (applyAll d x (d.step s x a) rest) = _
    rw [ih]
    cases a <;> simp [law.refused,law.append,writes]

-- Live handoff has an independent obligation for the existing contents.
structure Transfer (a b : Device) where
  move : a.State → b.State
  preserves : ∀ s, b.read (move s) = a.read s

def copy (a b : Verified) : Transfer a.device b.device :=
  ⟨fun s => b.device.load (a.device.read s),fun _ => b.law.initial _⟩

-- At most one retry: after a refusal the next call uses b.
def switching (a b : Device) (move : a.State → b.State) : Device where
  State := Sum a.State b.State
  load xs := .inl (a.load xs)
  read := Sum.elim a.read b.read
  step
    | .inl s,x,true => .inl (a.step s x true)
    | .inl s,x,false => .inr (move (a.step s x false))
    | .inr s,x,r => .inr (b.step s x r)

def exchange (a b : Verified) (t : Transfer a.device b.device) : Verified where
  device := switching a.device b.device t.move
  law := by
    constructor
    · exact a.law.initial
    · intro s x
      cases s with
      | inl s => exact a.law.append s x
      | inr s => exact b.law.append s x
    · intro s x
      cases s with
      | inl s => exact (t.preserves _).trans (a.law.refused s x)
      | inr s => exact b.law.refused s x

-- Extend the actual VM state. A settle step mutates concrete storage before
-- the continuation runs. Neither the report nor its journal is an input.
variable {I : Type} {J : Interface I} {S V : I → Type} {Z : Type}
abbrev WithStore (d : Device) (S : I → Type) (i : I) := S i × d.State

def attach (d : Device) (x : Request) (h : Handler J S V (Option Bool) Z) :
    Handler J (WithStore d S) V (Option Bool) (Z × d.State) where
  step c s := do
    let ⟨r,e,u⟩ ← h.step c s.1
    let state := match e with | none => s.2 | some b => d.step s.2 x b
    return ⟨r,e,u,state⟩
  finish v s := (h.finish v s.1,s.2)

theorem coupled (d : Device) (x : Request) (h : Handler J S V (Option Bool) Z)
    (p : Comp J V i) (s : S i) (a : d.State) :
    run (attach d x h) p (s,a) =
      (run h p s).map (fun (tr,z) => (tr,z,applyAll d x a (tr.filterMap id))) := by
  induction p generalizing a with
  | ret => rfl
  | ask c k ih =>
    rw [run,run]
    cases step : h.step c s with
    | none => simp [attach,step]
    | some u =>
      obtain ⟨r,e,t⟩ := u
      cases e <;> simp [attach,step] at *
      all_goals
        rw [ih]
        cases run h (k r) t <;> rfl

def storeRun (d : Device) (b : Certificate) (host : Host) (xs : Records) :=
  run (attach d b.target.request (machine (policy b.target host)))
    (lowered b.verified.client) (start b.target.key, d.load xs)

theorem linked (d : Device) (b : Certificate) (host : Host) (xs : Records) :
    storeRun d b host xs = (dispatch b host).map fun (tr,z) =>
      (tr,z,applyAll d b.target.request (d.load xs) (tr.filterMap id)) :=
  coupled ..

structure Observation where
  receipt : Report
  saved : Records
  deriving DecidableEq

def observe (d : Device) (b : Certificate) (host : Host) (xs : Records) :
    Except String Observation :=
  match storeRun d b host xs with
  | none => .error "execution failed"
  | some (tr,(z,l),s) =>
    let rs := tr.filterMap id
    let r := report b.target host rs z.1 l
    if r.trace.map (·.reply.committed) = rs then .ok ⟨r,d.read s⟩
    else .error "response mismatch"

-- Receipts alone cannot distinguish a faulty store from a correct one.
theorem receiptOnly (d : Device) (b : Certificate) (host : Host) (xs : Records) :
    (observe d b host xs).map Observation.receipt = execute b host := by
  unfold observe execute
  rw [linked]
  cases dispatch b host with
  | none => rfl
  | some t =>
    obtain ⟨tr,⟨z,l⟩⟩ := t
    simp only [Option.map_some]
    split <;> rfl

-- The client sees only the public contract. All retry clients, hosts and
-- pre-existing contents use this same proof.
theorem client (v : Verified) (b : Certificate) (host : Host) (xs : Records) :
    observe v.device b host xs =
      (execute b host).map (fun r => Observation.mk r (xs ++ r.journal)) := by
  unfold observe execute
  rw [linked]
  cases dispatch b host with
  | none => rfl
  | some t =>
    obtain ⟨tr,⟨z,l⟩⟩ := t
    simp only [Option.map_some,prefixRead v.law,v.law.initial]
    split <;> rfl

theorem interchangeable (a b : Verified) (c : Certificate) (h : Host) (xs : Records) :
    observe a.device c h xs = observe b.device c h xs := by rw [client,client]

theorem safe (v : Verified) (b : Certificate) (host : Host) (xs : Records) :
    ∃ o, observe v.device b host xs = .ok o ∧
      o.saved = xs ++ o.receipt.journal ∧ o.receipt.journal.length ≤ 1 ∧
      (o.receipt.held.isSome = true ↔ o.saved = xs) := by
  obtain ⟨r,h⟩ := completes b host
  obtain ⟨one,ticket,_⟩ := reportSafe b host h
  rw [client,h]
  exact ⟨⟨r,xs ++ r.journal⟩,rfl,rfl,one,by simp [ticket]⟩

-- The same checked assignment controls both host replies and storage.
def deploy (registry : Provider → Verified) (b : Certificate) : Verified :=
  let a := registry b.target.first
  let z := registry b.target.second
  if b.verified.client.retry && b.target.first != b.target.second then
    exchange a z (copy a z)
  else a

end Yuta.K10.Storage
