import Yuta.Kernel_GeneratedBoundary_Ports
import Tests.CoGeneration_Examples

namespace GeneratedBoundary.Demo
open CoGeneration CoGeneration.Simultaneous CoGeneration.Simultaneous.Examples

def size (d : vectors.Env) : Nat := d.1.2
def only (j : Nat) : Mask := fun i => i = j

theorem byNumber : Supports vectors size (only 1) := by
  intro d e h
  exact Value.num.inj (Option.some.inj (h 1 rfl))

theorem byVector : Supports vectors size (only 0) := by
  intro d e h
  have eq := (Option.some.inj (h 0 rfl))
  change pack (.vec (size d)) d.2 = pack (.vec (size e)) e.2 at eq
  exact Code.vec.inj ((tagged _ _).symm.trans ((congrArg tag eq).trans (tagged _ _)))

private def small := env 0 (Vector.replicate 0 false)
private def large := env 1 (Vector.replicate 1 true)

theorem noLeast :
    ¬ ∃ A, Supports vectors size A ∧ ∀ B, Supports vectors size B → ∀ i, A i → B i := by
  rintro ⟨A,ok,sub⟩
  have bad : (0 : Nat) = 1 := ok small large (fun i h =>
    (Nat.zero_ne_one ((sub _ byVector i h).symm.trans (sub _ byNumber i h))).elim)
  contradiction

theorem numberCut : Cut (ofTm generated) (only 1) := by
  apply admissible
  refine ⟨⟨trivial,?_⟩,?_⟩
  · intro _ i h
    contradiction
  · intro h
    contradiction

theorem precise (i : Nat) : boundary generated i ↔ i = 1 := by
  constructor
  · intro h
    apply h (only 1)
    refine ⟨numberCut,fun d e same => ?_⟩
    have eq := byNumber d e same
    let out := fun n => (pack (.vec n) (Vector.replicate n true),Wiring.load (demand n))
    exact congrArg out eq
  · rintro rfl A ⟨c,s⟩
    apply Classical.byContradiction; intro missing
    have h : ¬ A 0 := by
      intro a
      have bad := c.2 a small.1 large.1 (by
        rintro (_|i) hit
        · exact (missing hit).elim
        · rfl)
      change Code.vec 0 = Code.vec 1 at bad
      contradiction
    have eq := s small large (by
      rintro (_|(_|i)) hit
      · contradiction
      · contradiction
      · rfl)
    have bad := congrArg (fun p : Value × Stock => tag p.1) eq
    change Code.vec 0 = Code.vec 1 at bad
    contradiction

/-- The computed hull retains xs and n. The exact budget boundary drops xs. -/
theorem strict :
    footprint (ofTm generated) program 0 ∧ footprint (ofTm generated) program 1 ∧
    ¬ boundary generated 0 := ⟨rfl,rfl,fun h => Nat.zero_ne_one ((precise 0).mp h)⟩

theorem activePorts (i : Nat) : ports generated i ↔ i = 0 ∨ i = 1 := by
  constructor
  · rintro ⟨d,h⟩
    change 0 < Wiring.load (demand (size d)) i at h
    by_cases a : i = 0
    · exact .inl a
    by_cases b : i = 1
    · exact .inr b
    simp [Wiring.counts,demand,List.count_replicate,Ne.symm a,Ne.symm b] at h
  · rintro (rfl|rfl)
    · exact ⟨small,by decide +kernel⟩
    · exact ⟨large,by decide +kernel⟩

theorem interface {A B : Mask} (c : Cut (ofTm generated) A) :
    Enough vectors program A B ↔ A 1 ∧ B 0 ∧ B 1 := by
  rw [GeneratedBoundary.split generated c]
  simp only [precise,activePorts]
  exact ⟨fun h => ⟨h.1 1 rfl,h.2 0 (.inl rfl),h.2 1 (.inr rfl)⟩,
    fun h => ⟨by rintro _ rfl; exact h.1,by rintro _ (rfl|rfl); exact h.2.1; exact h.2.2⟩⟩

def costOnly : Tm numbers (.seq (.request 3 .top) (.lit 0)) (N _)
    (fun _ => (0 : Nat)) (fun d => List.replicate d.2 3) := by
  simpa only [zero,List.nil_append,List.append_nil] using
    Tm.spend (.ask 3 variableN) (.lit variableN.ctx 0)

/-- Every value is zero, yet the budget boundary is nonempty. -/
theorem hiddenCost :
    Supports numbers (fun d => (result costOnly d).1) (fun _ => False) ∧
    boundary costOnly 0 := by
  refine ⟨fun _ _ _ => rfl,fun A ok => ?_⟩
  apply Classical.byContradiction; intro h
  have eq := ok.2 ⟨(),(0 : Nat)⟩ ⟨(),(1 : Nat)⟩ (by
    rintro (_|i) hit
    · contradiction
    · rfl)
  have bad := congrArg (fun p : Value × Stock => p.2 3) eq
  change (0 : Nat) = 1 at bad
  contradiction
/-- A strict let in the index reads a variable and then discards it.
The semantic type is constant, so the dependency is removable. -/
def discardN := Tm.bind variableN (Tm.lit (Con.snoc variableN.typeOf) 0)
def unused := Layout.snoc (ofTm variableN) (Ty.vec discardN)

theorem removable : Cut unused (only 0) ∧ ¬ Structural unused (only 0) := by
  constructor
  · exact ⟨⟨trivial,fun _ _ _ _ => rfl⟩,fun _ _ _ _ => rfl⟩
  · intro h
    have bad : 1 = (0 : Nat) := h.2 rfl 0 rfl
    contradiction
def fixed : Link nil numbers (fun d => ⟨d,(0 : Nat)⟩) (zero _) :=
  .push (.lit .empty 0) (.stop (.snoc (.num .empty)))

theorem shrinks : ports costOnly 3 ∧ ¬ ports (fixed.subst costOnly) 3 := by
  constructor
  · exact ⟨⟨(),(1 : Nat)⟩,by decide +kernel⟩
  · rintro ⟨d,h⟩
    exact Nat.lt_irrefl 0 h

#guard (List.range 4).filter (close (ofTm generated) (reads program)) == [0,1]
#guard (List.range 4).filter (reads program) == [0]
end GeneratedBoundary.Demo
