import Yuta.Kernel.Parameters.Idle

/-! The tree pass itself returns the unused budget. One step pays for
one expression or list constructor, including its index arithmetic.
Count entries to the shared pass, not the operations inside the table. -/
namespace Param.IdleTest
open UK2

structure Count where
  answer : Bool
  steps : Nat
  tables : Nat

def counted (b n : Nat) (t : Expr) : Count :=
  match tree 0 n b t with
  | .done r v => ⟨v,b-r,0⟩
  | .exhausted => ⟨Shared.value (sharedScan n 0 n t),b,1⟩

theorem counted_eq (b n t) : (counted b n t).answer = run b n t := by
  unfold counted run
  cases tree 0 n b t <;> rfl

theorem counted_fast (n t) : (counted budget n t).answer = idleFast n t :=
  counted_eq ..

theorem counted_le (b n t) : (counted b n t).steps ≤ min (size t) b := by
  have h := tree_ok 0 n b t
  unfold counted
  cases e : tree 0 n b t <;> rw [e] at h <;> simp only [Valid] at h <;> simp <;> omega

theorem small (b n t) (h : size t ≤ b) :
    (counted b n t).tables = 0 ∧ (counted b n t).steps ≤ size t := by
  refine ⟨?_,Nat.le_trans (counted_le ..) (Nat.min_le_left ..)⟩
  have v := tree_ok 0 n b t
  unfold counted
  cases e : tree 0 n b t with
  | done => rfl
  | exhausted => rw [e] at v; exact False.elim (Nat.not_lt_of_ge h v)

theorem tables_le (b n t) : (counted b n t).tables ≤ 1 := by
  unfold counted
  cases tree 0 n b t <;> simp

theorem restart (b n t) (h : (counted b n t).tables ≠ 0) :
    b < size t ∧ (counted b n t).steps = b ∧ run b n t = Shared.value (sharedScan n 0 n t) := by
  have v := tree_ok 0 n b t
  unfold counted at *
  unfold run
  cases e : tree 0 n b t with
  | done => simp [e] at h
  | exhausted => rw [e] at v; exact ⟨v,rfl,rfl⟩

end Param.IdleTest
