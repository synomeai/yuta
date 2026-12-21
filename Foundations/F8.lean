import Foundations.F7

namespace Yuta.F8
open Research K70.Rights K76 K84 K10 K10.Retry K10.Storage

-- Open over the service and an initially linear ticket. The ticket itself
-- contains the live address and an erased linear witness of the current name.
namespace Slots
open K7 K83
def draft : F4.Draft base input :=
  ⟨.more (.more .empty (j := 0) (sound rfl)) (j := 0) (sound rfl),
    ok,out 1,sound rfl⟩
example : compile 24 input draft.term = some code := emitted
example : checkAt 1 draft.term = true := accepts
example : checkAt 2 (retry 2 (.var 1) (.var 0)) = false := oldIndex
end Slots

-- Distinguish the abstract endpoint, the physical deployment, and the
-- authoritative state handed to the process at initialization.
structure Binding where
  site : Nat
  device : Device
  law : Contract device

structure Need where
  site : Nat
  key : Key
  initial : Records

structure Instance (n : Need) (b : Binding) where
  matchesSite : b.site = n.site
  state : b.device.State
  matchesData : b.device.read state = n.initial
  ledger : Ledger
  matchesKey : ledger.key = n.key
  valid : Inv (Shares.empty : Shares.Part 1) (.boundary (.held 0)) ledger

abbrev Env (n : Need) := Σ b : Binding, Instance n b

theorem readInitial (e : Env n) : e.1.device.read e.2.state = n.initial :=
  e.2.matchesData

-- A contract cannot determine whether two references denote one cell.
-- In the authoritative table one site has exactly one current record list.
abbrev Table := Nat → Records

def append (t : Table) (site : Nat) (q : Request) : Table :=
  fun i => if i = site then t i ++ [q] else t i

theorem visible (t : Table) (q : Request) (a b : Nat) :
    append t a q b = t b ++ [q] ↔ a = b := by
  unfold append
  by_cases h : b = a
  · simp [h]
  · simp [h,Ne.symm h]

def endpoint (s : Nat) : Binding := ⟨s,Forward.device,Forward.correct⟩
example : (endpoint 1).device = (endpoint 2).device ∧
    append (fun _ => []) (endpoint 1).site ⟨0,1⟩ (endpoint 2).site = [] := ⟨rfl,rfl⟩

-- Logical inhabitation alone cannot imply that a host has issued a token.
def inhabited (n : Need) : Env n :=
  ⟨endpoint n.site, rfl,n.initial,rfl,start n.key,rfl,initial _⟩

def available (supply : Option Key) (k : Key) := supply = some k
theorem noMint (n : Need) : Nonempty (Env n) ∧ ¬available none n.key :=
  ⟨⟨inhabited n⟩,by simp [available]⟩
end Yuta.F8
