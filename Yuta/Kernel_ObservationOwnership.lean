import Yuta.Kernel_ReductionRequest
namespace Yuta.Observation
open Yuta.Term

-- Model an exclusive right to a named resource at one generation.
-- The caller must serialize commits to an authoritative ledger.
structure Grant where
  owner : Nat
  generation : Nat
  ty : Expr
abbrev Ledger := Nat → Option Grant

structure Ticket where
  resource : Nat
  generation : Nat
  deriving BEq

def Holds (l : Ledger) (who : Nat) (t : Ticket) :=
  ∃ g, l t.resource = some g ∧ g.owner = who ∧ g.generation = t.generation

def handoff (l : Ledger) (key receiver : Nat) : Ledger := fun i =>
  if i == key then (l i).map fun g => {g with owner := receiver, generation := g.generation+1}
  else l i

theorem uniqueOwner {l : Ledger} {a b : Nat} {t : Ticket}
    (x : Holds l a t) (y : Holds l b t) : a = b := by
  obtain ⟨g,eq,rfl,_⟩ := x
  obtain ⟨h,eq',rfl,_⟩ := y
  rw [eq] at eq'
  cases eq'
  rfl

theorem moves {l : Ledger} {a : Nat} {t : Ticket} (ok : Holds l a t) (receiver : Nat) :
    Holds (handoff l t.resource receiver) receiver {t with generation := t.generation+1} ∧
    (∀ who, ¬ Holds (handoff l t.resource receiver) who t) := by
  obtain ⟨g,h,_,e⟩ := ok
  constructor
  · exact ⟨{g with owner := receiver,generation := g.generation+1},
      by simp [handoff,h],rfl,by simp [e]⟩
  · rintro who ⟨v,hv,_,bad⟩
    simp [handoff,h] at hv
    subst v
    simp [e] at bad

theorem untouched (l : Ledger) (key receiver other : Nat) (ne : other ≠ key) :
    handoff l key receiver other = l other := by simp [handoff,ne]

theorem inventory (l : Ledger) (key receiver i : Nat) :
    (handoff l key receiver i).map Grant.ty = (l i).map Grant.ty := by
  unfold handoff
  split <;> cases l i <;> rfl

-- The same snapshot can justify two incompatible successors. Uniqueness
-- is local to a history and cannot implement atomic commit by itself.
theorem fork {l : Ledger} {a : Nat} {t : Ticket} (ok : Holds l a t) :
    let next := {t with generation := t.generation+1}
    Holds (handoff l t.resource 1) 1 next ∧ Holds (handoff l t.resource 2) 2 next :=
  ⟨(moves ok 1).1,(moves ok 2).1⟩

-- Validate every supplied slot on the original state before any transfer.
-- Slot names are unique within d. Duplicate physical IDs are also forbidden.
def transferBatch (d : Env) (parts : List Part) (l : Ledger) (sender receiver : Nat)
    (claims : List (String × Ticket)) : E Ledger := do
  discard <| checkBatch d [] parts false
  let inputs := d.globals.filter fun e => !(e.source matches .definition _)
  unless claims.length == inputs.length do throw "input coverage"
  let ids := claims.map (·.2.resource)
  unless ids.eraseDups == ids do throw "aliased resource"
  for e in inputs do
    unless e.binding.mode == lin do throw "expected exclusive input"
    let some t := claims.lookup e.name | throw "missing input"
    let some g := l t.resource | throw "unknown resource"
    unless g.owner == sender && g.generation == t.generation do throw "stale authority"
    unless g.ty == e.binding.ty do throw "resource type"
  return ids.foldl (fun state id => handoff state id receiver) l

theorem batchInventory (l : Ledger) (ids : List Nat) (receiver i : Nat) :
    ((ids.foldl (fun state id => handoff state id receiver) l) i).map Grant.ty =
      (l i).map Grant.ty := by
  induction ids generalizing l with
  | nil => rfl
  | cons key ids ih => exact (ih (handoff l key receiver)).trans (inventory l key receiver i)
end Yuta.Observation
