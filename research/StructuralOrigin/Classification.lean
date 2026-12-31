import Yuta.Kernel.Budget
import research.ResourceOrigin.Six
import research.StructuralOrigin.Rigidity
import research.StructuralOrigin.Balance

namespace Yuta.Structural
open Rigidity Origin YutaUsage

/-- Each request has to come from a position in the source. For a single
slot a map for each projection is enough: the source has at most one
position, so the square forgetting visibility automatically commutes. -/
def Maps (T : Test) (before after : Nat) :=
  Nonempty (Fin after → Fin before) ∧ T.same before after

theorem maps (T : Test) (x y : Nat) :
    Maps T x y ↔ (x = 0 → y = 0) ∧ T.same x y := by
  unfold Maps
  apply and_congr_left'
  constructor
  · rintro ⟨f⟩ rfl
    cases y with
    | zero => rfl
    | succ n => exact Fin.elim0 (f 0)
  · intro h
    cases x with
    | zero => rw [h rfl]; exact ⟨id⟩
    | succ n => exact ⟨fun _ => 0⟩

noncomputable def Meter (T : Test) : Bool := by
  classical
  exact decide (¬ T.same 0 1)

theorem meter (T : Test) : Meter T = true ↔ ¬ T.same 0 1 := by
  classical
  exact decide_eq_true_iff

theorem reduce (T : Test) (x y : Nat) :
    Maps T x y ↔ balance (Meter T) x y := by
  rw [maps,dichotomy T x y,balance,meter]
  grind

structure Interface where
  slot : Option Bool
  observe : Test

def request (s : Interface) (w : Paths) :=
  Maps s.observe s.slot.toList.length w.length ∧
  Maps s.observe (s.slot.toList.count true) (w.count true)

/-- This index-only interface can additionally be tested by asking whether
an instance may be used twice. This question is extra information. -/
def latent (s : Interface) :=
  s.slot = none ∧ Maps s.observe 1 2

noncomputable def decode (s : Interface) : Grant :=
  match s.slot,Meter s.observe with
  | none,true => .index
  | none,false => .copied
  | some false,true => .erased
  | some false,false => .ghostReuse
  | some true,true => .linear
  | some true,false => .reuse

theorem classify (s : Interface) (w : Paths) :
    request s w ↔ Accept (decode s) w := by
  rcases s with ⟨(_|(_|_)),t⟩ <;>
    simp only [request,reduce,decode,Accept] <;> cases Meter t <;>
    simp [Legal,balance,describe,Grant.index,Grant.copied,Grant.linear,Grant.erased,Grant.ghostReuse,Grant.reuse,Grant.live,show (Q.many != 0) = true by decide,show ((1 : Q) != 0) = true by decide]

theorem classifyMark (s : Interface) :
    latent s ↔ decode s = .copied := by
  have h : Maps s.observe 1 2 ↔ Meter s.observe ≠ true := by
    rw [reduce,balance]; simp
  rw [latent,h]
  unfold decode
  rcases s with ⟨(_|(_|_)),t⟩ <;> cases Meter t <;> simp <;> decide

theorem decode_ne (s : Interface) : decode s ≠ .mixed := by
  unfold decode
  rcases s.slot with _|(_|_) <;> cases Meter s.observe <;> decide

def encode (m : Grant) : Interface :=
  ⟨(describe m).supply, if m.marked || m.logical == .many then blind else discrete⟩

theorem decodeEncode (m : Grant) (h : m ≠ .mixed) : decode (encode m) = m := by
  have d := (meter discrete).mpr (by intro h; cases h)
  have b : Meter blind = false := Bool.eq_false_iff.mpr (fun h => (meter _).mp h trivial)
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | simp [encode,decode,describe,Grant.index,Grant.copied,Grant.linear,
      Grant.erased,Grant.ghostReuse,Grant.reuse,Grant.live,d,b] <;> rfl

/-- A single shared meter expresses exactly the grants other than mixed. -/
theorem decode_range (m : Grant) : (∃ s, decode s = m) ↔ m ≠ .mixed :=
  ⟨by rintro ⟨s,rfl⟩; exact decode_ne s, fun h => ⟨encode m,decodeEncode m h⟩⟩

theorem pathClasses (s t : Interface) :
    (∀ w, request s w ↔ request t w) ↔ policy (decode s) = policy (decode t) := by
  simp only [classify,path]
  generalize policy (decode s) = p
  generalize policy (decode t) = q
  constructor
  · intro h
    have a := h []
    have b := h [true]
    have c := h [false]
    rcases p with _|(_|_)|(_|_) <;> rcases q with _|(_|_)|(_|_) <;>
      first | rfl | simp [allows] at a b c
  · rintro rfl; simp

/-- With one shared meter the mixed contract is unreachable, so the
ordinary path test already observes both counts. -/
theorem request_iff (s : Interface) (w : Paths) :
    request s w ↔ Fits (decode s) (measure w) := by
  simp only [classify,path,fitsPaths,permission,decode_ne, false_implies,and_true]

theorem unique (s t : Interface) :
    ((∀ w, request s w ↔ request t w) ∧ (latent s ↔ latent t)) ↔ decode s = decode t := by
  simp only [request_iff,countOnly,classifyMark]
  exact Reference.weight_mark.symm

/-- Monitoring the two views differently admits contracts unavailable
under a single test. One hidden and one visible use are interchangeable
when only the total is metered. -/
def splitView (l r : Test) (w : Paths) :=
  Maps l 1 w.length ∧ Maps r 1 (w.count true)

theorem asymmetric :
    ¬ ∃ m, ∀ w, splitView discrete blind w ↔ Accept m w := by
  rintro ⟨m,h⟩
  have a := h [false]
  have b := h [true]
  have c := h []
  simp only [path] at a b c
  generalize policy m = p at a b c
  rcases p with _|(_|_)|(_|_) <;> simp [splitView,maps,discrete,blind,allows] at a b c

theorem weight_range (w : D) (mark : Bool) :
    (∃ m : Grant, m.weight = w ∧ (m == .copied) = mark) ↔
      (mark = true → w = 0) := by
  have marked (m : Grant) : (m == .copied) = m.marked :=
    Bool.eq_iff_iff.mpr (beq_iff_eq.trans m.marked_iff.symm)
  simpa only [marked] using Reference.represented w mark

/-- Counting only runtime transfers exactly gives the missing contract. -/
theorem mixed_view (w : Paths) :
    splitView blind discrete w ↔ (measure w).get 1 = 1 := by
  rw [← live_iff]
  simp [oneLive,splitView,maps,blind,discrete,eq_comm]

end Yuta.Structural
