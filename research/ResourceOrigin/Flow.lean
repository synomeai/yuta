/-! Conservation on natural counts before clipping. A flow borrows its
input up front and returns its output on completion. The untouched
remainder passes through. This is a summary, not an event counter. -/
namespace Yuta.ResourceBalance

structure Flow where
  need : Nat
  give : Nat
  deriving DecidableEq

def Flow.rel (u : Flow) (x y : Nat) := u.need ≤ x ∧ x + u.give = y + u.need
def Flow.seq (u v : Flow) : Flow :=
  ⟨u.need + (v.need - u.give), v.give + (u.give - v.need)⟩

theorem Flow.compose (u v : Flow) (x z : Nat) :
    (u.seq v).rel x z ↔ ∃ y, u.rel x y ∧ v.rel y z := by
  simp only [seq,rel]
  constructor
  · intro h; exact ⟨x + u.give - u.need,by omega⟩
  · rintro ⟨y,h⟩; omega

theorem Flow.faithful (u v : Flow) (h : ∀ x y, u.rel x y ↔ v.rel x y) : u = v := by
  have a := (h u.need u.give).mp (by unfold rel; omega)
  have b := (h v.need v.give).mpr (by unfold rel; omega)
  cases u; cases v; simp only [rel] at a b; congr <;> omega

theorem Flow.assoc (u v w : Flow) : (u.seq v).seq w = u.seq (v.seq w) := by
  apply Flow.faithful; intro x z
  simp only [Flow.compose]
  constructor
  · rintro ⟨b,⟨a,i,j⟩,k⟩; exact ⟨a,i,b,j,k⟩
  · rintro ⟨a,i,b,j,k⟩; exact ⟨b,⟨a,i,j⟩,k⟩

theorem Flow.repeatable (u : Flow) : u.seq u = u ↔ u.need = u.give := by
  cases u; simp only [seq,Flow.mk.injEq]; omega

namespace Flow
def parallel (u v : Flow) : Flow := ⟨u.need + v.need, u.give + v.give⟩
def empty : Flow := ⟨0,0⟩

theorem parallel_comm (u v : Flow) : parallel u v = parallel v u := by
  simp [parallel,Nat.add_comm]
theorem parallel_assoc (u v w : Flow) :
    parallel (parallel u v) w = parallel u (parallel v w) := by
  simp [parallel,Nat.add_assoc]

/-- A parallel payment is precisely a split into two independent payments. -/
theorem split (u v : Flow) (x y : Nat) :
    (parallel u v).rel x y ↔ ∃ a b c d, x = a+b ∧ y = c+d ∧ u.rel a c ∧ v.rel b d := by
  simp only [parallel,rel]
  constructor
  · intro h
    exact ⟨u.need,x-u.need,u.give,y-u.give,by omega⟩
  · rintro ⟨a,b,c,d,h⟩; omega

/-- The balance equation is equivalent to passing an untouched frame through. -/
theorem frame (u : Flow) (s t : Nat) :
    u.rel s t ↔ ∃ f, s = u.need + f ∧ t = u.give + f := by
  unfold rel
  constructor
  · intro h; exact ⟨s-u.need,by omega⟩
  · rintro ⟨f,h⟩; omega

theorem feasible (u : Flow) (s : Nat) : (∃ t, u.rel s t) ↔ u.need ≤ s :=
  ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨s + u.give - u.need,h,by omega⟩⟩

def iter (u : Flow) : Nat → Flow
  | 0 => empty
  | n+1 => u.seq (u.iter n)

theorem iter_cost (u : Flow) (n : Nat) :
    u.iter (n+1) = ⟨u.need + n * (u.need-u.give),u.give + n * (u.give-u.need)⟩ := by
  induction n with
  | zero => simp [iter,empty,seq]
  | succ n ih =>
    rw [iter,ih]
    simp only [seq,Nat.succ_mul,mk.injEq]
    by_cases h : u.need ≤ u.give
    · rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]; omega
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le h),Nat.mul_zero]; omega

theorem unlimited (u : Flow) (x : Nat) :
    (∀ n, (u.iter (n+1)).need ≤ x) ↔ u.need ≤ x ∧ u.need ≤ u.give := by
  simp only [iter_cost]
  constructor
  · intro h
    refine ⟨by simpa using h 0,?_⟩
    apply Classical.byContradiction; intro loss
    have := Nat.mul_le_mul_left (x+1) (show 1 ≤ u.need - u.give by omega)
    have bound := h (x+1)
    omega
  · rintro ⟨ok,h⟩ n
    simpa [Nat.sub_eq_zero_of_le h] using ok

end Flow
end Yuta.ResourceBalance
