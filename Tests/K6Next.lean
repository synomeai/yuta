import research.K6Capability
import research.K6Library
import Tests.K6Handoff

namespace Research.K6.Next
open Linked K5 Ownership Handoff Evidence Branch.Client Yuta.K2 Yuta.K2.Conv.Strategy

def a : Packet 2 :=
  ⟨write K5.initial.heap 5 1,put K5.initial.localRights 5 (some 0),
    Fin.cases ⟨5,0⟩ K5.initial.slots⟩
example : request .direct K5.initial 5 1 = .granted a := rfl
example : Current a ⟨5,0⟩ 1 := by decide
example : ¬ Current a ⟨7,0⟩ 1 := by decide
example : ¬ Current a ⟨5,1⟩ 1 := by decide
example : ¬ Current a ⟨5,0⟩ 2 := by decide
example : openReply .direct a (1,0) #[] = some (.denied,.fault a) := rfl
example : openReply .direct a (0,1) #[23] = some (.denied,.fault a) := rfl
-- A length check alone cannot attest to content.
example : (openReply .direct a (1,0) #[23]).map Prod.fst = some (.byte 23) := rfl
example : (openReply .direct a (1,0) #[99]).map Prod.fst = some (.byte 99) := rfl
def store : Store := fun h => if h = ⟨5,0⟩ then some #[23] else none
example : fetch store a ⟨5,0⟩ = some #[23] := rfl
example : fetch store a ⟨5,1⟩ = none := rfl
example : fetch store a ⟨5,0⟩ ≠ some #[99] := by decide

def client (s : Policy) (t : Term 4) (p : Nat) (bytes : Array UInt8) :=
  (do
    let binding ← link .available .direct .direct .direct
    let c ← prepare s t
    let (obs,.done (tr,_)) ← Evidence.execute binding c K5.initial p bytes | none
    return (obs,tr) : Option (Observation × List Event))

example : client .name direct 5 #[] = some (.skipped,
    [.alloc .direct 5 0 (some ⟨5,0⟩),.free .direct ⟨5,0⟩]) := rfl
example : client .value viaRelay 5 #[23] = some (.byte 23,
    [.alloc .direct 5 1 (some ⟨5,0⟩),.free .direct ⟨5,0⟩]) := rfl
example : client .value direct 7 #[23] = some (.denied,[.alloc .direct 7 1 none]) := rfl

def owned : Buffer.Owned a 5 1 := ⟨#v[23],rfl,rfl,rfl⟩
def parcel : Native.Payload a 5 := .pack 1 owned
example : Native.contents (Native.repack parcel) = #v[23] := rfl
example : Native.check .sealed [.split,.pack] = some .sealed := rfl
example : Native.check .sealed [.split,.split] = none := rfl
example : Native.check .sealed [.pack] = none := rfl
example : some (Native.finish .direct (Native.repack parcel)) =
    openReply .direct a (1,0) #[23] := rfl
-- Existing Church encoding cannot instantiate its answer with its own type.
#guard (Conv.infer 12 (Encoded.hidden .linear) (Encoded.repackAnswer .linear)).isNone
#guard (Conv.verify 12 (Encoded.hidden .linear) (Encoded.relay .linear)
  (wk (Encoded.package .linear))).isSome

open Capability
example : ¬ Implements ⟨1,false⟩ (plain 2) := fun h => by
  have bad : 2 = 1 := h.identity
  contradiction
example : Implements ⟨1,false⟩ (exclusive 1) :=
  ⟨rfl,fun e => by contradiction⟩
example : ¬ CanDouble (ticket 5 0) :=
  ownedLinear owned (out := ticket 5 0) (fun _ => .inl ⟨rfl,rfl⟩)
example : ¬ Ownership.Join (ticket 5 0) (ticket 5 0) r :=
  fun j => noTicket 5 0 ⟨r,j⟩
example : ¬ (∀ h f, Valid h noneHeld f → Valid h (ticket 5 0) f) := noMint 5 0

-- No abstract, unproven copy permission from the representation alone.
#guard !Conv.formed 12 (.bind (.bind .nil .ghostReuse (.univ 0)) .reuse (.var 0))
#guard (Conv.check 12 (Encoded.fields .erased) (Encoded.pack .erased .many)).isNone
#guard (Conv.compile 18 .nil (Library.frame .erased)).isSome
#guard (Conv.compile 18 .nil (Library.frame .linear)).isSome
#guard (Conv.compile 18 .nil (Library.frame .linear)) !=
  (Conv.compile 18 .nil (Library.frame .erased))

end Research.K6.Next
