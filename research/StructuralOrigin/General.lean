import research.StructuralOrigin.Rigidity

/-- Once zero and two uses together permit every arity, the two
implications below characterize exactly the unrestricted and linear cases. -/
theorem Yuta.Arity.criterion_of_unrestricted {A : Nat → Prop} (one : A 1)
    (free : A 0 → A 2 → ∀ n, A n) :
    ((∀ n, A n) ∨ (∀ n, A n ↔ n = 1)) ↔
      ((A 0 → A 2) ∧ (∀ m, 1 < m → A m → A 0)) := by
  constructor
  · rintro (a|a)
    · exact ⟨fun _ => a _,fun _ _ _ => a _⟩
    · simp only [a]; constructor <;> intros <;> omega
  · rintro ⟨d,k⟩
    by_cases z : A 0
    · exact .inl (free z (d z))
    right
    intro n
    refine ⟨fun e => ?_,by rintro rfl; exact one⟩
    have le := Nat.le_of_not_lt fun l => z (k n l e)
    cases n with
    | zero => exact (z e).elim
    | succ n => omega

namespace Yuta.Rigidity

structure Forward where
  R : Nat → Nat → Prop
  eqv : Equivalence R
  step : ∀ {x y}, R x y → R (x+1) (y+1)

namespace Forward
variable (F : Forward)

theorem shift {a b} (h : F.R a b) (k : Nat) : F.R (a+k) (b+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact F.step ih

theorem scale {a b} (h : F.R a b) (k : Nat) : F.R (a*k) (b*k) := by
  induction k with
  | zero => exact F.eqv.refl _
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    apply F.eqv.trans (F.shift ih a)
    rw [Nat.add_comm _ a,Nat.add_comm _ b]
    exact F.shift h _

private theorem first (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : ∃ k, k < n ∧ P k
    · obtain ⟨k,l,p⟩ := z
      exact ih k l p
    · exact ⟨n,h,fun k p => Nat.le_of_not_lt fun l => z ⟨k,l,p⟩⟩

/-- At every base, all forward returns are exactly the multiples of
one period. Period zero means there is no nontrivial return. -/
theorem period (a : Nat) : ∃ p : Nat, ∀ k, F.R a (a+k) ↔ p ∣ k := by
  classical
  by_cases h : ∃ k, 0 < k ∧ F.R a (a+k)
  · obtain ⟨k,h⟩ := h
    obtain ⟨p,⟨pos,hp⟩,small⟩ := first (fun i => 0 < i ∧ F.R a (a+i)) k h
    have again (i) : F.R (a+i) (a+(i+p)) := by
      rw [show a+(i+p) = a+p+i by omega]
      exact F.shift hp i
    refine ⟨p,fun i => ⟨?_,?_⟩⟩
    · induction i using Nat.strongRecOn with
      | ind i ih =>
        intro e
        by_cases z : i = 0
        · rw [z]; exact Nat.dvd_zero _
        have le := small i ⟨by omega,e⟩
        have b := again (i-p)
        rw [Nat.sub_add_cancel le] at b
        have recDvd := ih (i-p) (by omega) (F.eqv.trans e (F.eqv.symm b))
        simpa only [Nat.sub_add_cancel le] using Nat.dvd_add recDvd (Nat.dvd_refl p)
    · rintro ⟨n,rfl⟩
      induction n with
      | zero => exact F.eqv.refl _
      | succ n ih =>
        rw [Nat.mul_succ]
        exact F.eqv.trans ih (again _)
  · refine ⟨0,fun k => ?_⟩
    rw [Nat.zero_dvd]
    exact ⟨fun e => Classical.byContradiction fun ne => h ⟨k,by omega,e⟩,by rintro rfl; exact F.eqv.refl _⟩

theorem free (h : F.R 1 0) (n) : F.R 1 n := by
  induction n with
  | zero => exact h
  | succ n ih => exact F.eqv.trans (F.eqv.symm (F.step h)) (F.step ih)

theorem trichotomy :
    (∀ n, F.R 1 n) ∨ (∀ n, F.R 1 n ↔ n = 1) ∨
      (∃ p : Nat, 0 < p ∧ ¬ F.R 1 0 ∧ ∀ k, F.R 1 (1+k) ↔ p ∣ k) := by
  by_cases h : F.R 1 0
  · exact .inl (F.free h)
  obtain ⟨p,e⟩ := F.period 1
  cases p with
  | zero =>
    right; left
    intro n
    cases n with
    | zero => simp [h]
    | succ k => rw [Nat.add_comm k 1,e,Nat.zero_dvd]; omega
  | succ p => exact .inr (.inr ⟨_,Nat.succ_pos _,h,e⟩)

theorem criterion :
    ((∀ n, F.R 1 n) ∨ (∀ n, F.R 1 n ↔ n = 1)) ↔
      (∀ n, 1 < n → F.R 1 n → F.R 1 0) :=
  (Yuta.Arity.criterion_of_unrestricted (A := F.R 1) (F.eqv.refl _) (fun h _ => F.free h)).trans
    (and_iff_right fun h => F.free h 2)

def capped : Forward where
  R x y := min x 2 = min y 2
  eqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  step := by intros; omega

theorem strict :
    (∀ n, capped.R 1 n ↔ n = 1) ∧ capped.R 2 3 ∧ ¬ capped.R (2-1) (3-1) := by
  simp [capped]; omega

/-- Every positive period really occurs, even with scaling. -/
def cycle (p : Nat) : Forward where
  R x y := (x = 0 ↔ y = 0) ∧ (x-1)%p = (y-1)%p
  eqv := ⟨fun _ => ⟨Iff.rfl,rfl⟩,fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h g => ⟨h.1.trans g.1,h.2.trans g.2⟩⟩
  step := by
    rintro x y ⟨h,e⟩
    constructor
    · simp
    cases x <;> cases y <;> simp_all
    rename_i x y
    rw [Nat.add_mod x,Nat.add_mod y,e]

theorem realize (p k : Nat) :
    ¬ (cycle p).R 1 0 ∧ ((cycle p).R 1 (1+k) ↔ p ∣ k) := by
  simp [cycle,Nat.add_comm 1 k]
  exact ⟨fun e => Nat.dvd_of_mod_eq_zero e.symm,fun e => (Nat.mod_eq_zero_of_dvd e).symm⟩

end Forward
end Yuta.Rigidity
