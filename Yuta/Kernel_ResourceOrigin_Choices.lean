import Yuta.Kernel_ResourceOrigin_Six

namespace Yuta.Origin
open Shape YutaUsage

/-- Pure live substitutions. Both structural permissions are independent. -/
def allowed (drop copy : Bool) (n : Nat) :=
  (n = 0 → drop = true) ∧ (1 < n → copy = true)

theorem closed (d c : Bool) :
    allowed d c 1 ∧ ∀ n m, allowed d c n → allowed d c m → allowed d c (n*m) := by
  refine ⟨by simp [allowed],?_⟩
  rintro n m ⟨a,b⟩ ⟨e,f⟩
  constructor
  · intro h
    exact (Nat.mul_eq_zero.mp h).elim a e
  · intro h
    by_cases p : 1 < n
    · exact b p
    · by_cases q : 1 < m
      · exact f q
      · have low := Nat.mul_le_mul (Nat.le_of_not_gt p) (Nat.le_of_not_gt q)
        omega

theorem independent (d c : Bool) :
    (allowed d c 0 ↔ d = true) ∧ (allowed d c 2 ↔ c = true) ∧
    (∀ n, allowed false false n ↔ n = 1) := by
  simp [allowed]; omega

/-- No yuta port implements either of the two omitted policies on live paths. -/
theorem omitted (d c : Bool) (ne : d ≠ c) :
    ¬ ∃ p, ∀ n, allows p (List.replicate n true) ↔ allowed d c n := by
  rintro ⟨p,h⟩
  have a := (h 0).trans (independent d c).1
  have b := (h 1).mpr (closed d c).1
  have f := (h 2).trans (independent d c).2.1
  cases d <;> cases c <;> rcases p with _|(_|_)|(_|_) <;> simp_all [allows]

/-- Algebraic order: adding more paths can only increase a bill. -/
def Below (s t : Shape) := ∃ x, add s x = t

theorem Below.refl (s : Shape) : Below s s := ⟨empty,by
  unfold add; rw [show rep empty = [] from rfl,List.append_nil,onto]⟩

private theorem antisymm {x y} (p : Below x y) (q : Below y x) : x = y := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,h⟩ := q
  cases x <;> cases a <;> cases b <;> first | rfl | cases h

/-- The coefficient on an edge is forced if it must itself be permitted
and cover all permitted uses. This premise is stronger than substitution. -/
theorem maximum (p : Port) (s : Shape) :
    (permits p s ∧ ∀ t, permits p t → Below t s) ↔ s = ceiling p := by
  have hi : permits p (ceiling p) := by
    rcases p with _|(_|_)|(_|_) <;> decide
  have up (t) (h : permits p t) : Below t (ceiling p) := by
    rcases p with _|(_|_)|(_|_) <;> cases t <;> simp [permits,allows,rep] at h <;>
      first | exact Below.refl _ | exact ⟨ceiling _,rfl⟩ | exact ⟨hiddenMany,rfl⟩ | exact ⟨other,rfl⟩
  exact ⟨fun h => antisymm (up _ h.1) (h.2 _ hi),by rintro rfl; exact ⟨hi,up⟩⟩

theorem repeatFromTests (b : Grant) :
    canRepeat b ↔ permits (policy b) empty ∧ ∃ s, permits (policy b) s ∧ s ≠ empty := by
  constructor
  · rintro ⟨r,h⟩
    rw [h]
    cases r <;> exact ⟨by simp [permits,allows,rep],hidden,by simp [permits,allows,rep]⟩
  · rintro ⟨a,t,h,n⟩
    unfold canRepeat
    cases e : policy b with
    | absent => rw [e] at h; cases t <;> simp_all [permits,allows,rep]
    | exact v => rw [e] at a; cases v <;> cases a
    | free v => exact ⟨v,rfl⟩

/-- A copy mark is independent of every path permission. -/
theorem mark :
    (∀ w, allows (policy .index) w ↔ allows (policy .copied) w) ∧
    Yuta.Admission.marks [⟨.index,.univ 0⟩] 0 ≠ Yuta.Admission.marks [⟨.copied,.univ 0⟩] 0 :=
  ⟨fun _ => Iff.rfl,by decide⟩

theorem noCollapse :
    shape [false] ≠ shape [true] ∧ shape [] ≠ shape [false] ∧
    shape [true,false] = shape [true,true] ∧
    oneLive [true,false] ∧ ¬ oneLive [true,true] := by
  simp [shape,oneLive]

open Yuta.Metatheory in
/-- A substitution coefficient obtained without reading Grant.weight. -/
theorem cut (x y : Paths) (b : Grant) :
    forget (b.weight * measure x + measure y) =
      shape (plug (rep (ceiling (policy b))) x ++ y) := by
  rw [merge,scale,(coeff b).1,projects,projects,append,subst,onto]

/-- Looking only at the projected path contract cannot choose between
one surviving path with hidden uses and multiple surviving paths. -/
theorem nonUnique :
    mixed ≠ top ∧ forget mixed = forget top ∧
    (∀ p, permits p (forget mixed) ↔ permits p (forget top)) ∧
    (∀ s, permits (.free true) s → Below s (forget mixed)) := by
  refine ⟨?_,rfl,fun _ => Iff.rfl,((maximum (.free true) _).mpr rfl).2⟩
  exact fun h => absurd (congrArg (fun d : D => d.get 1) h) (by decide)

end Yuta.Origin
