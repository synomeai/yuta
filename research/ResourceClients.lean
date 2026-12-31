import research.Information

/-! Rights as sets of admissible clients, without a predefined grade type.
A resource is a remaining natural stock. A client uses one hole, and
can add a fixed demand or repeat the entire computation any number
of times (including zero). Only success is observed. -/
namespace Yuta.ResourceClients
open Information

inductive Client where
  | hole
  | add (extra : Nat) (body : Client)
  | repeat (copies : Nat) (body : Client)

def run (n : Nat) : Client → Nat
  | .hole => n
  | .add a c => a + run n c
  | .repeat a c => a * run n c

def plug (c : Client) : Client → Client
  | .hole => c
  | .add a d => .add a (plug c d)
  | .repeat a d => .repeat a (plug c d)

theorem subst (n : Nat) (c d : Client) :
    run n (plug c d) = run (run n c) d := by
  induction d <;> simp_all [run,plug]

/-- Supply and demand are opposite sides of one success relation. -/
def rights (stock : Nat) (c : Client) := run 1 c ≤ stock

theorem supplyOrder (s t : Nat) :
    (∀ c, rights s c → rights t c) ↔ s ≤ t := by
  constructor
  · intro h
    simpa [rights,run] using h (.repeat s .hole) (by simp [rights,run])
  · exact fun h _ a => Nat.le_trans a h

/-- The observer chooses a stock from the advertised set. -/
def view (stocks : Nat → Prop) (n : Nat) (k : Nat) (c : Client) :=
  stocks k ∧ run n c ≤ k

theorem contextual {S : Nat → Prop} {m n : Nat} (e : view S m = view S n)
    (c : Client) : view S (run m c) = view S (run n c) := by
  funext k d
  simpa only [view,subst] using congrFun (congrFun e k) (plug c d)

theorem binary {S : Nat → Prop} {m n x y : Nat}
    (e : view S m = view S n) (f : view S x = view S y) :
    view S (m + x) = view S (n + y) ∧ view S (m * x) = view S (n * y) := by
  constructor
  · rw [Nat.add_comm m x, show view S (x+m) = view S (x+n) from contextual e (.add x .hole),
        Nat.add_comm x n]
    exact contextual f (.add n .hole)
  · rw [Nat.mul_comm m x, show view S (x*m) = view S (x*n) from contextual e (.repeat x .hole),
        Nat.mul_comm x n]
    exact contextual f (.repeat n .hole)

/-- A client either erases the hole entirely or cannot decrease its demand. -/
theorem dichotomy (c : Client) :
    (∀ m n, run m c = run n c) ∨ (∀ n, n ≤ run n c) := by
  induction c with
  | hole => exact .inr fun n => Nat.le_refl n
  | add a c ih =>
    rcases ih with h|h
    · exact .inl fun m n => congrArg (a + ·) (h m n)
    · right; intro n; rw [run]; have := h n; omega
  | «repeat» a c ih =>
    cases a with
    | zero => left; simp [run]
    | succ a =>
      rcases ih with h|h
      · exact .inl fun m n => congrArg ((a+1) * ·) (h m n)
      · exact .inr fun n => Nat.le_trans (h n) (Nat.le_mul_of_pos_left _ (Nat.succ_pos a))

/-- Additive clients alone witness every observable distinction. -/
theorem classify (S : Nat → Prop) (m n : Nat) :
    view S m = view S n ↔ m = n ∨ ∀ k, S k → k < m ∧ k < n := by
  constructor
  · intro e
    by_cases eq : m = n
    · exact .inl eq
    right
    intro k a
    have test (x : Nat) : (x+m ≤ k ↔ x+n ≤ k) := by
      simpa [view,a,run] using Eq.to_iff (congrFun (congrFun e k) (.add x .hole))
    have := test (k-m)
    have := test (k-n)
    omega
  · rintro (rfl|h)
    · rfl
    funext k c
    apply propext
    unfold view
    apply and_congr_right
    intro a
    rcases dichotomy c with p|p
    · rw [p m n]
    · have := h k a
      have := p m
      have := p n
      omega

/-- At a greatest observable budget K, 0 through K and one overflow
case suffice. This encoding has a representative for every code. -/
def cap (K n : Nat) : Fin (K+2) := ⟨min n (K+1),by omega⟩

theorem exactCap {S : Nat → Prop} {K : Nat} (top : S K) (bound : ∀ k, S k → k ≤ K)
    (m n : Nat) : view S m = view S n ↔ cap K m = cap K n := by
  rw [classify,Fin.ext_iff]
  simp only [cap]
  constructor
  · rintro (rfl|h)
    · rfl
    · have := h K top; omega
  · intro e
    by_cases h : m = n
    · exact .inl h
    right; intro k a; have := bound k a; omega

theorem minimalCap {S : Nat → Prop} {K : Nat} (top : S K) (bound : ∀ k, S k → k ≤ K)
    {B : Type} (code : Nat → B) :
    Keeps code (view S) ↔ Keeps code (cap K) := by
  unfold Keeps
  simp only [exactCap top bound]

theorem distinctCodes {S : Nat → Prop} {K : Nat} (top : S K) (bound : ∀ k, S k → k ≤ K)
    {B : Type} (code : Nat → B) (h : Keeps code (view S))
    (a b : Fin (K+2)) (e : code a.val = code b.val) : a = b := by
  have p := (minimalCap top bound code).mp h _ _ e
  rw [Fin.ext_iff] at p ⊢
  simp only [cap] at p
  omega

/-- A finite message alphabet imposes a uniform upper bound on every
recoverable natural number. -/
private theorem uniformBound {b : Nat} (f : Fin b → Nat) : ∃ k, ∀ i, f i ≤ k := by
  induction b with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨k,h⟩ := ih (fun i => f i.succ)
    refine ⟨max k (f 0),?_⟩
    intro i
    induction i using Fin.cases with
    | zero => omega
    | succ i => exact Nat.le_trans (h i) (Nat.le_max_left ..)

theorem finiteIff (S : Nat → Prop) :
    (∃ b, ∃ code : Nat → Fin b, Keeps code (view S)) ↔
      ∃ K, ∀ k, S k → k ≤ K := by
  constructor
  · rintro ⟨b,code,h⟩
    classical
    let rep (i : Fin b) := if e : ∃ n, code n = i then e.choose else 0
    obtain ⟨K,g⟩ := uniformBound rep
    refine ⟨K,fun k a => ?_⟩
    have e : code (rep (code k)) = code k := by
      unfold rep
      rw [dite_eq_left (show ∃ n, code n = code k from ⟨k,rfl⟩)]
      exact (show ∃ n, code n = code k from ⟨k,rfl⟩).choose_spec
    rcases (classify S _ _).mp (h _ _ e) with p|p
    · exact p ▸ g (code k)
    · exact False.elim ((Nat.lt_irrefl k) (p k a).2)
  · rintro ⟨K,h⟩
    refine ⟨K+2,cap K,fun m n e => (classify S m n).mpr ?_⟩
    rw [Fin.ext_iff] at e
    simp only [cap] at e
    by_cases a : m = n
    · exact .inl a
    right; intro k p; have := h k p; omega

theorem unbounded :
    ¬ ∃ b, ∃ code : Nat → Fin b, Keeps code (view (fun _ => True)) := by
  rw [finiteIff]
  rintro ⟨k,h⟩
  exact Nat.not_succ_le_self k (h (k+1) trivial)

/-- A naked success bit is insufficient. At stock one, zero and one
both fit until another demand is added. -/
theorem directGap :
    (run 0 .hole ≤ 1 ↔ run 1 .hole ≤ 1) ∧
    run 0 (.add 1 .hole) ≤ 1 ∧ ¬ run 1 (.add 1 .hole) ≤ 1 := by decide


/-- With unconstrained clients the supply itself has no finite exact
encoding, even though one fixed budget permits a finite demand code. -/
theorem infiniteSupply : ¬ ∃ b, ∃ code : Nat → Fin b, Keeps code rights := by
  rintro ⟨b,code,h⟩
  apply unbounded
  refine ⟨b,code,fun x y e => ?_⟩
  have r := h x y e
  have xy := (supplyOrder x y).mp (by rw [r]; exact fun _ p => p)
  have yx := (supplyOrder y x).mp (by rw [r]; exact fun _ p => p)
  rw [Nat.le_antisymm xy yx]

/-- Seven demand classes can arise just from budget five. The number
alone says nothing about the meaning of seven binder annotations. -/
theorem seven (m n : Nat) :
    view (· = 5) m = view (· = 5) n ↔ cap 5 m = cap 5 n :=
  exactCap (S := fun k => k = 5) (K := 5) rfl (by intro k e; change k = 5 at e; omega) m n

theorem extraBudget :
    view (· = 5) 6 = view (· = 5) 7 ∧ view (· = 6) 6 ≠ view (· = 6) 7 := by
  refine ⟨(seven ..).mpr rfl,fun e => ?_⟩
  have a := (classify _ _ _).mp e
  rcases a with p|p
  · contradiction
  · exact Nat.lt_irrefl 6 (p 6 rfl).1

end Yuta.ResourceClients
