import Yuta.Kernel_ObservationFamily
import Yuta.Kernel_CompositionOrigin_Context

/-! Clients receive opaque decrement closures with hidden aliases.
A call sequence can use each returned closure any number of times. -/
namespace CompositionOrigin.Capture
open OpenCore
variable {I : Type} {p q : I → Nat} {h k : H}

def fuel (h : H) (a : Nat) := (h a).getD 0
def tick (h : H) (a : Nat) := put h a (some (fuel h a - 1))

def run (p : I → Nat) : List I → H → Prop
  | [], _ => True
  | i :: is, h => ∃ v j, Call (worker .spend (p i)) .unit h v j ∧ run p is j

theorem cons (i : I) (is : List I) :
    run p (i :: is) h ↔ 0 < fuel h (p i) ∧ run p is (tick h (p i)) := by
  constructor
  · rintro ⟨v,j,e,g⟩
    obtain ⟨n,z,d,b⟩ := enabled e
    cases b
    obtain ⟨_,rfl⟩ := unique (step d .spend) e
    simp [fuel,tick,d,g]
  · rintro ⟨l,g⟩
    cases d : h (p i) with
    | none => simp [fuel,d] at l
    | some n =>
      cases n with
      | zero => simp [fuel,d] at l
      | succ m => exact ⟨_,_,step d .spend,by simpa [tick,fuel,d] using g⟩

theorem dec (a b : Nat) :
    fuel (tick h a) b = if b = a then fuel h b - 1 else fuel h b := by
  by_cases e : b = a <;> simp [tick,put,fuel,e]

/-- Distinguish aliases by exhausting just one handle. -/
theorem probe (i j : I) (n : Nat) :
    run p (List.replicate n i ++ [j]) h ↔
    n ≤ fuel h (p i) ∧ (if p j = p i then n else 0) < fuel h (p j) := by
  induction n generalizing h with
  | zero => simp only [List.replicate_zero,List.nil_append,cons,run.eq_1]; simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,cons,ih,dec,dec]
    split <;> split <;> omega

theorem capTest (i : I) (n : Nat) :
    run p (List.replicate n i) h ↔ n ≤ fuel h (p i) := by
  induction n generalizing h with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,cons,ih,dec,ite_eq_left rfl]
    omega

/-- Zero balances no longer expose aliasing. -/
def Shares (p : I → Nat) (h : H) (i j : I) :=
  0 < fuel h (p i) ∧ p i = p j

structure Profile (p : I → Nat) (h : H) (q : I → Nat) (k : H) : Prop where
  amount : ∀ i, fuel h (p i) = fuel k (q i)
  shared : ∀ i j, Shares p h i j ↔ Shares q k i j

theorem after (d : Profile p h q k) (i : I) :
    Profile p (tick h (p i)) q (tick k (q i)) := by
  have a (j) : fuel (tick h (p i)) (p j) = fuel (tick k (q i)) (q j) := by
    rw [dec,dec]
    have s := d.shared j i
    unfold Shares at s
    rw [d.amount j] at s ⊢
    split <;> split <;> grind
  refine ⟨a,?_⟩
  intro j l
  unfold Shares
  rw [a]
  have b := d.shared j l
  unfold Shares at b
  rw [d.amount j] at b
  rw [dec]
  split <;> grind

theorem identify {N : I → Nat} (hp : ∀ i, fuel h (p i) ≤ N i) (hq : ∀ i, fuel k (q i) ≤ N i)
    (counts : ∀ i n, n ≤ N i → (run p (List.replicate n i) h ↔ run q (List.replicate n i) k))
    (pairs : ∀ i j n, n ≤ N i →
      (run p (List.replicate n i ++ [j]) h ↔ run q (List.replicate n i ++ [j]) k)) :
    Profile p h q k := by
  have a (i) : fuel h (p i) = fuel k (q i) := by
    have d := counts i
    simp only [capTest] at d
    have := d (fuel h (p i)) (hp i)
    have := d (fuel k (q i)) (hq i)
    omega
  refine ⟨a,?_⟩
  intro i j
  have d := pairs i j _ (hp i)
  rw [probe,probe,a i,a j] at d
  unfold Shares
  have g := a j
  have l := a i
  by_cases u : p j = p i <;> by_cases v : q j = q i <;> simp [u,v] at d <;> grind

theorem bounded {N : Nat} (hp : ∀ i, fuel h (p i) ≤ N) (hq : ∀ i, fuel k (q i) ≤ N)
    (e : ∀ xs : List I, xs.length ≤ N+1 → (run p xs h ↔ run q xs k)) : Profile p h q k := by
  apply identify (N := fun _ => N) hp hq
  · intro i n l; apply e; simp; omega
  · intro i j n l; apply e; simp [l]

theorem exactProfile :
    (∀ xs, run p xs h ↔ run q xs k) ↔ Profile p h q k := by
  constructor
  · intro e
    exact identify (N := fun i => max (fuel h (p i)) (fuel k (q i)))
      (fun _ => Nat.le_max_left ..) (fun _ => Nat.le_max_right ..)
      (fun _ _ _ => e _) (fun _ _ _ _ => e _)
  · intro d xs
    induction xs generalizing h k with
    | nil => simp [run]
    | cons i xs ih => rw [cons,cons,d.amount i,ih (after d i)]

/-- The same criterion is exactly contextual equivalence for primitive
calls and one terminal success test, with failure made absorbing. -/
abbrev Config (I : Type) := Option ((I → Nat) × H)

def advance (i : I) : Config I → Config I
  | none => none
  | some (p,h) => if fuel h (p i) > 0 then some (p,tick h (p i)) else none

def clients (I : Type) : Language Unit (fun _ => Config I) where
  Op _ _ := I
  act i s := advance i s
  Test _ := Unit
  read _ s := s.isSome = true

def path : List I → (clients I).Path () ()
  | [] => .done
  | i :: is => .cons i (path is)

theorem failed {i j} (r : (clients I).Path i j) :
    (clients I).run r none = none := by
  induction r with
  | done => rfl
  | cons _ _ ih => exact ih

theorem simulate (xs : List I) :
    ((clients I).run (path xs) (some (p,h))).isSome = true ↔ run p xs h := by
  induction xs generalizing h with
  | nil => exact iff_of_true rfl trivial
  | cons i xs ih =>
    rw [cons]
    change ((clients I).run (path xs) (advance i (some (p,h)))).isSome = true ↔ _
    simp only [advance]
    split
    · rename_i a; rw [ih,and_iff_right a]
    · rename_i a; simp [failed,a]

theorem asList {i j} (r : (clients I).Path i j) :
    ∃ xs : List I, ∀ s, (clients I).run r s = (clients I).run (path xs) s := by
  induction r with
  | done => exact ⟨[],fun _ => rfl⟩
  | cons o _ ih =>
    obtain ⟨xs,g⟩ := ih
    exact ⟨o :: xs,fun s => g (advance o s)⟩

theorem contextual :
    (clients I).Same (i := ()) (some (p,h)) (some (q,k)) ↔ Profile p h q k := by
  rw [Language.same_iff,← exactProfile]
  constructor
  · intro e xs
    rw [← simulate,← simulate]
    exact e (path xs) ()
  · intro e j r t
    obtain ⟨xs,g⟩ := asList r
    rw [g,g]
    exact (simulate xs).trans ((e xs).trans (simulate xs).symm)

theorem plenty (xs : List I) (l : ∀ i, xs.length ≤ fuel h (p i)) : run p xs h := by
  induction xs generalizing h with
  | nil => trivial
  | cons i xs ih =>
    simp only [List.length_cons] at l
    rw [cons]
    refine ⟨by have := l i; omega,ih ?_⟩
    intro j
    rw [dec]
    have := l j
    split <;> omega

/-- For N positive, two handles already require a probe of length N+1. -/
theorem sharp (N : Nat) (pos : 0 < N) :
    (∀ xs : List Bool, xs.length ≤ N →
      (run (fun _ => 0) xs (stock N) ↔ run Bool.toNat xs (stock N))) ∧
    ¬ Profile (fun _ => 0) (stock N) Bool.toNat (stock N) := by
  refine ⟨fun xs l => iff_of_true (plenty _ fun _ => l) (plenty _ fun _ => l),?_⟩
  intro d
  have e := (d.shared false true).mp ⟨pos,rfl⟩
  exact (by decide : Bool.toNat false ≠ Bool.toNat true) e.2
end CompositionOrigin.Capture
