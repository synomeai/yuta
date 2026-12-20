import research.K6Branch
import Tests.K5

namespace Research.K6.Branch.Tests
open Yuta.K1 Yuta.Mixed Client K5 Handoff Yuta.K2.Conv.Strategy

def one (u : Mode) : Env 1 := fun _ => u
def takeOne : Cost 1 := .use (basis 0)
def unused : Cost 1 := .use (fun _ => 0)
def proofUse : Cost 1 := .use (fun _ => lo .erased)

-- Sum over both branches rejects a valid use. Maximum alone misses a leak.
#guard check (one .linear) (.alt takeOne takeOne)
#guard !check (one .linear) (.seq takeOne takeOne)
#guard boundsAt 0 0 (.alt takeOne unused) == (0,1)
#guard !check (one .linear) (.alt takeOne unused)
#guard !check (one .linear) (.seq takeOne (.alt unused takeOne))
#guard check (one .erased) (.alt proofUse proofUse)
#guard !check (one .erased) (.alt proofUse takeOne)
#guard check (one .reuse) (.alt unused (.seq takeOne takeOne))

-- Exclusivity is lost if independent per-slot maxima are substituted.
def eitherSlot : Cost 2 := .alt (.use (basis 0)) (.use (basis 1))
def merge : Mat D 1 2 := fun _ _ => 1
def reusable : Env 2 := fun _ => .reuse
#guard check reusable eitherSlot
#guard checkBounds reusable (one .reuse) merge
#guard boundsAt 0 0 eitherSlot == (0,1)
#guard boundsAt 1 0 eitherSlot == (0,1)
#guard boundsAt 0 0 (subst merge eitherSlot) == (1,1)
#guard boundsAt 0 0 (subst merge (.use (fun _ => 1))) == (2,2)
-- Specializing this particular expression is safe, but the mapping is
-- invalid for a reusable interface that also permits choosing both inputs.
#guard check (one .linear) (subst merge eitherSlot)
#guard !checkBounds reusable (one .linear) merge
#guard !check (one .linear) (subst merge (.seq (.use (basis 0)) (.use (basis 1))))

-- Two independent checks of the same flag are conservatively independent.
def correlated : Cost 1 :=
  .seq (.alt takeOne unused) (.alt unused takeOne)
#guard !check (one .linear) correlated

def observe (s : Policy) (p : Plan) (addr : Nat) {k} (bytes : Vector UInt8 k) :=
  (do
    let binding ← link .available .direct .direct .direct
    let c ← prepare s (if s matches .name then direct else viaRelay)
    let (obs,.done (tr,out)) ← Client.run binding c p K5.initial addr bytes | none
    return (obs,tr,(out.heap addr).gen) : Option (Observation × List Event × Nat))

def emptyData : Vector UInt8 0 := #v[]
def data : Vector UInt8 3 := #v[19,42,7]
example : observe .name readFirst 5 emptyData =
    some (.skipped,[.alloc .direct 5 0 (some ⟨5,0⟩),.free .direct ⟨5,0⟩],1) := rfl
example : observe .value readFirst 5 data =
    some (.byte 19,[.alloc .direct 5 3 (some ⟨5,0⟩),.free .direct ⟨5,0⟩],1) := rfl
example : observe .name readFirst 7 data =
    some (.denied,[.alloc .direct 7 3 none],0) := rfl

-- Invalid inactive arms must be rejected too.
#guard !ready ⟨.close,.lose⟩
#guard !ready ⟨.twice,.first⟩
example : observe .name ⟨.close,.lose⟩ 5 emptyData = none := rfl
example : observe .value ⟨.twice,.first⟩ 5 data = none := rfl
-- Ownership alone cannot prevent an empty read or require a nonempty read.
#guard check env (cost ⟨.first,.first⟩)
#guard !ready ⟨.first,.first⟩
#guard ready ⟨.close,.close⟩
example : observe .value ⟨.close,.close⟩ 5 data =
    some (.skipped,[.alloc .direct 5 3 (some ⟨5,0⟩),.free .direct ⟨5,0⟩],1) := rfl

end Research.K6.Branch.Tests
