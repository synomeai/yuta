import research.CSZ.Z2Cases
import research.InductiveCases
import research.CSZ.Z1
namespace Z2.Bridge
open InductiveReview InductiveReview.Cases Tests.Direct

-- E1. Both encodings yield the same addition on represented naturals.
abbrev N := Tree natD NoData
def unpack (t : N) := depth (fold (machine natD (fun _ => False)).build t)
def compactN (t : N) := fold compact.build t

theorem plus (x y : N) : unpack x + unpack y = compactN x + compactN y :=
  by rw [show unpack x = compactN x from sameObservation x,
         show unpack y = compactN y from sameObservation y]

-- E4. Keeping every grade still loses which input reaches which output.
theorem order : ¬ Checks Z1.KeepsOrder (fun p => p.demand) :=
  collision (Z1.plan 0 1) (Z1.plan 1 0) Z1.demandEq Z1.contrast.1 Z1.contrast.2

-- Logical checks can distinguish plans even when their emitted code agrees.
open YutaCore YutaUsage YutaRun
def unused : Plan 1 := .pack .index .index .missing .missing
def proofOnly : Plan 1 := .pack (.pass .erased) .index (.var 0) .missing
theorem erased :
    ¬ Checks (fun p : Plan 1 => Fits (.pass .erased) (p.demand 0)) emit :=
  collision proofOnly unused rfl (by decide) (by decide)

#print axioms plus
#print axioms order
#print axioms erased
end Z2.Bridge
