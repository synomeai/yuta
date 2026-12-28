import research.ResourcesSubstitutionRigidity
import research.ResourcesSubstitutionBalance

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

noncomputable def decode (s : Interface) : Mode :=
  match s.slot,Meter s.observe with
  | none,true => .index
  | none,false => .copied
  | some false,true => .pass .erased
  | some false,false => .pass .ghostReuse
  | some true,true => .pass .linear
  | some true,false => .pass .reuse

theorem classify (s : Interface) (w : Paths) :
    request s w ↔ Accept (decode s) w := by
  rcases s with ⟨(_|(_|_)),t⟩ <;>
    simp only [request,reduce,decode,Accept] <;> cases Meter t <;>
    simp [describe,Legal,balance]

theorem classifyMark (s : Interface) :
    latent s ↔ decode s = .copied := by
  have h : Maps s.observe 1 2 ↔ Meter s.observe ≠ true := by
    rw [reduce,balance]; simp
  rw [latent,h]
  unfold decode
  cases s.slot <;> cases Meter s.observe <;> simp
  all_goals rename_i b; cases b <;> simp

def encode : Mode → Interface
  | .index => ⟨none,discrete⟩
  | .copied => ⟨none,blind⟩
  | .pass .erased => ⟨some false,discrete⟩
  | .pass .linear => ⟨some true,discrete⟩
  | .pass .ghostReuse => ⟨some false,blind⟩
  | .pass .reuse => ⟨some true,blind⟩

theorem decodeEncode (m : Mode) : decode (encode m) = m := by
  have d := (meter discrete).mpr (by intro h; cases h)
  have b : Meter blind = false := Bool.eq_false_iff.mpr (fun h => (meter _).mp h trivial)
  cases m with
  | index | copied => simp [encode,decode,d,b]
  | pass p => cases p <;> simp [encode,decode,d,b]

theorem unique (s t : Interface) :
    ((∀ w, request s w ↔ request t w) ∧ (latent s ↔ latent t)) ↔ decode s = decode t := by
  simp only [classify,classifyMark]
  generalize decode s = m
  generalize decode t = n
  constructor
  · rintro ⟨h,k⟩
    have a := h []
    have b := h [true]
    have c := h [false]
    rcases m with _|_|(_|_|_|_) <;> rcases n with _|_|(_|_|_|_) <;>
      first | rfl | simp [path,policy,allows] at a b c k
  · rintro rfl; exact ⟨fun _ => Iff.rfl,Iff.rfl⟩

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
  rcases m with _|_|(_|_|_|_) <;>
    simp [splitView,maps,discrete,blind,path,policy,allows] at a b c


theorem pathClasses (s t : Interface) :
    (∀ w, request s w ↔ request t w) ↔ policy (decode s) = policy (decode t) := by
  simp only [classify,path]
  generalize decode s = m
  generalize decode t = n
  constructor
  · intro h
    have a := h []
    have b := h [true]
    have c := h [false]
    rcases m with _|_|(_|_|_|_) <;> rcases n with _|_|(_|_|_|_) <;>
      first | rfl | simp [policy,allows] at a b c
  · intro h; rw [h]; exact fun _ => Iff.rfl

end Yuta.Structural
