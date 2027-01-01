import Yuta.Kernel_StructuralOrigin_Rigidity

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

namespace Forward
variable (F : Forward)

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
    have repeatAt (i n : Nat) : F.R (a+i) (a+i+p*n) := by
      induction n with
      | zero => exact F.eqv.refl _
      | succ n ih =>
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact F.eqv.trans ih (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using F.shift hp (i+p*n))
    refine ⟨p,fun i => ⟨fun e => ?_,?_⟩⟩
    · apply Nat.dvd_iff_mod_eq_zero.mpr
      have b := repeatAt (i%p) (i/p)
      rw [Nat.add_assoc,Nat.mod_add_div] at b
      exact Nat.eq_zero_of_not_pos fun l =>
        (Nat.not_le_of_lt (Nat.mod_lt i pos)) (small _ ⟨l,F.common e b⟩)
    · rintro ⟨n,rfl⟩
      exact repeatAt 0 n
  · refine ⟨0,fun k => ?_⟩
    rw [Nat.zero_dvd]
    exact ⟨fun e => Classical.byContradiction fun ne => h ⟨k,by omega,e⟩,by rintro rfl; exact F.eqv.refl _⟩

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

theorem strict :
    let capped : Forward := {
      R := fun x y => min x 2 = min y 2
      empty := rfl
      common := fun h k => h.trans k.symm
      step := by intros; omega }
    (∀ n, capped.R 1 n ↔ n = 1) ∧ capped.R 2 3 ∧ ¬ capped.R (2-1) (3-1) := by
  intro capped; simp [capped]; omega

/-- Every positive period really occurs, even with scaling. -/
def cycle (p : Nat) : Forward where
  R x y := (x = 0 ↔ y = 0) ∧ (x-1)%p = (y-1)%p
  empty := ⟨Iff.rfl,rfl⟩
  common h g := ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩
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
