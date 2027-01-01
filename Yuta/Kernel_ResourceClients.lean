import Yuta.Kernel_Information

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

/-- The two complementary demands distinguish every pair except joint overflow. -/
theorem addCases {k m n : Nat} (test : ∀ x, x + m ≤ k ↔ x + n ≤ k) :
    m = n ∨ k < m ∧ k < n := by
  have := test (k-m)
  have := test (k-n)
  omega

/-- Additive clients alone witness every observable distinction. -/
theorem classify (S : Nat → Prop) (m n : Nat) :
    view S m = view S n ↔ m = n ∨ ∀ k, S k → k < m ∧ k < n := by
  constructor
  · intro e
    by_cases eq : m = n
    · exact .inl eq
    right
    intro k a
    apply Or.resolve_left (addCases ?_) eq
    intro x
    simpa [view,a,run] using Eq.to_iff (congrFun (congrFun e k) (.add x .hole))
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

/-- Any upper bound suffices to encode all observations. A greatest
observable budget is needed only to recover the code. -/
theorem capKeeps {S : Nat → Prop} {K : Nat} (bound : ∀ k, S k → k ≤ K) :
    Keeps (cap K) (view S) := by
  intro m n e
  rw [classify]
  by_cases h : m = n
  · exact .inl h
  rw [Fin.ext_iff] at e
  simp only [cap] at e
  right; intro k a; have := bound k a; omega

theorem exactCap {S : Nat → Prop} {K : Nat} (top : S K) (bound : ∀ k, S k → k ≤ K)
    (m n : Nat) : view S m = view S n ↔ cap K m = cap K n := by
  refine ⟨fun e => ?_,capKeeps bound m n⟩
  rcases (classify ..).mp e with rfl|h
  · rfl
  rw [Fin.ext_iff]
  simp only [cap]
  have := h K top; omega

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

theorem finiteIff (S : Nat → Prop) :
    (∃ b, ∃ code : Nat → Fin b, Keeps code (view S)) ↔
      ∃ K, ∀ k, S k → k ≤ K := by
  constructor
  · rintro ⟨b,code,h⟩
    classical
    -- The observer recovers each advertised stock from its message.
    let stock (k : Nat) := if S k then k else 0
    have keeps : Keeps code stock := by
      intro m n e
      rcases (classify ..).mp (h _ _ e) with rfl|p
      · rfl
      have a : ¬ S m := fun t => Nat.lt_irrefl _ (p m t).1
      have d : ¬ S n := fun t => Nat.lt_irrefl _ (p n t).2
      simp [stock,a,d]
    obtain ⟨read,ok⟩ := (total_iff code stock).mpr keeps
    refine ⟨(0 :: List.ofFn read).max (by simp),fun k a => ?_⟩
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨code k,by simpa [stock,a] using ok k⟩)
  · rintro ⟨K,h⟩
    exact ⟨K+2,cap K,capKeeps h⟩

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

/-- Budget five alone gives seven demand classes. Raising it separates
the old overflow class. -/
theorem extraBudget :
    view (· = 5) 6 = view (· = 5) 7 ∧ view (· = 6) 6 ≠ view (· = 6) 7 := by
  refine ⟨capKeeps (K := 5) (fun _ h => Nat.le_of_eq h) _ _ rfl,fun e => ?_⟩
  have a := (classify _ _ _).mp e
  rcases a with p|p
  · contradiction
  · exact Nat.lt_irrefl 6 (p 6 rfl).1

end Yuta.ResourceClients
