import research.ContractClient

/-! K4.6b. A proof names both operations in a fixed interpretation.
The K4.6a client and its proof are imported unchanged. -/
namespace Yuta.K2.Conv.ContractSwap
open ContractClient

structure Registry (A W Writer Reader : Type) where
  write : Writer → A → W
  read : Reader → W → A

variable {A W I J : Type} {r : Registry A W I J}

structure Evidence (r : Registry A W I J) where
  writer : I
  reader : J
  law : RoundTrip (r.write writer) (r.read reader)

-- A success carries exactly the law required by the selected client.
structure Bound (r : Registry A W I J) (i : I) (j : J) : Type where
  law : RoundTrip (r.write i) (r.read j)

section
variable [DecidableEq I] [DecidableEq J]

def bindEvidence (i : I) (j : J) (e : Evidence r) : Option (Bound r i j) :=
  if h : e.writer = i ∧ e.reader = j then
    some ⟨by rw [← h.1,← h.2]; exact e.law⟩
  else none

theorem matchesExactly (i : I) (j : J) (e : Evidence r) :
    (bindEvidence i j e).isSome = true ↔ e.writer = i ∧ e.reader = j := by
  unfold bindEvidence
  split <;> simp_all

end

variable {i k : I} {j : J}

-- The executable operations are determined by the selected pair, not
-- by any operational data taken from the proof.
def Bound.run (_ : Bound r i j) (w : W) :=
  rewriteResult (r.write i) (r.read j) w

theorem Bound.preserves (b : Bound r i j) (w : W) :
    (b.run w).map (r.read j) = some (r.read j w) :=
  preservesRead _ _ b.law w

-- Any observation that only depends on decoded data survives the swap.
theorem interchangeable (b : Bound r i j) (c : Bound r k j)
    {B : Type} (observe : A → B) (w : W) :
    (b.run w).map (observe ∘ r.read j) = (c.run w).map (observe ∘ r.read j) := by
  rw [← Option.map_map, ← Option.map_map, b.preserves, c.preserves]

-- Recover values written before the change. Both laws must refer to
-- the selected reader, even if the reader was itself upgraded.
theorem upgrade (old : Bound r i j) (next : Bound r k j) (x : A) :
    (next.run (r.write i x)).map (r.read j) = some x := by
  rw [next.preserves, old.law]

-- A replacement reader need agree with the old one only on the
-- old writer's image to recover that writer's data. No global equality.
theorem upgradeReader {l : J} (old : Bound r i j) (next : Bound r k l)
    (compat : ∀ x, r.read l (r.write i x) = r.read j (r.write i x)) (x : A) :
    (next.run (r.write i x)).map (r.read l) = some x := by
  rw [next.preserves, compat, old.law]

theorem upgradeIff {l : J} (old : Bound r i j) (next : Bound r k l) :
    (∀ x, (next.run (r.write i x)).map (r.read l) = some x) ↔
    (∀ x, r.read l (r.write i x) = r.read j (r.write i x)) := by
  constructor
  · intro h x
    rw [old.law]
    exact Option.some.inj ((next.preserves _).symm.trans (h x))
  · exact upgradeReader old next

-- Unrelated registry changes do not force a new provider proof.
-- Supply local evidence explicitly; these functions need no decidable equality.
def Bound.rebase {r' : Registry A W I J} (b : Bound r i j)
    (writeSame : ∀ x, r'.write i x = r.write i x)
    (readSame : ∀ x, r'.read j (r.write i x) = r.read j (r.write i x)) :
    Bound r' i j where
  law x := by rw [writeSame,readSame,b.law]

end Yuta.K2.Conv.ContractSwap
