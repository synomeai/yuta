import YutaCore.Bounds
import research.UK2.Hypothesis

namespace UK25
open YutaCore YutaUsage
variable {n m k : Nat} {g : Ctx n} {h : Ctx m} {j : Ctx k}

-- Substitution before reduction. The equality is about the entire plan,
-- not just the variables still visible after normalization.
theorem typedFlow {t a : Term n} {p : Plan n} {s : Sub n m} {r : Plan.Images n m}
    (ok : Accepted g t a p) (w : Admissible g h s r p) :
    Accepted h (sub s t) (sub s a) (p.replace r) ∧
    ∀ c : Fin 2, (fun i => ((p.replace r).demand i).get c) =
      act (fun i v => ((r v).demand i).get c) (fun v => (p.demand v).get c) := by
  refine ⟨ok.substitute w,fun c => ?_⟩
  rw [Plan.replaceDemand]
  exact channel (Plan.columns r) p.demand c

-- Reduction can save work. A lower bound is independently necessary:
-- spending zero would satisfy any upper bound, including a linear one.
structure Flow (g : Ctx n) (h : Ctx m) (M : Mat D m n)
    (u : Demand n) (v : Demand m) : Prop where
  safe : Safe g h M
  lower : Below (Mode.low ∘ modes h) v
  upper : Below v (act M u)

variable {u : Demand n} {v : Demand m} {w : Demand k} {M : Mat D m n} {N : Mat D k m}
theorem Flow.budget (f : Flow g h M u v) (b : Budget g u) : Budget h v := by
  intro i c
  exact ⟨f.lower i c, Nat.le_trans (f.upper i c) ((f.safe _ b) i c).2⟩

theorem Flow.comp (f : Flow g h M u v) (p : Flow h j N v w) :
    Flow g j (mul N M) u w := by
  refine ⟨f.safe.comp p.safe,p.lower,?_⟩
  rw [← compose]
  exact p.upper.trans (monotone N f.upper)

theorem Flow.silent (f : Flow g h M u v) (i : Fin m)
    (s : (act M u i).get 1 = 0) : (v i).get 1 = 0 := by
  have a := f.upper i 1
  rw [s] at a
  generalize (v i).get 1 = q at *
  cases q <;> first | rfl | exact False.elim ((by decide : ¬ _) a)

theorem Flow.capture (f : Flow g h M u v) (cap : CanCapture g u) : CanCapture h v := by
  have p := capture_preserved (endpoints.mp f.safe).2 cap
  intro i
  rcases p i with a | a
  · exact Or.inl a
  · right
    have b := f.upper i 0
    rw [a] at b
    generalize (v i).get 0 = q at *
    cases q <;> first | rfl | exact False.elim ((by decide : ¬ _) b)

theorem lowerNecessary : Below (fun _ : Fin 1 => 0) (fun _ => 1) ∧
    ¬ Fits (.pass .linear) 0 := by
  exact ⟨fun _ _ => Nat.zero_le _,by decide⟩

-- Control-flow choice is distinct from simultaneous consumption.
theorem exclusive (x y : D) (ok : Fits (.pass .linear) (x+y)) :
    (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
  have one : ∀ a b : Q, rank (a+b) = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by intro a b; cases a <;> cases b <;> decide
  have either (c : Fin 2) := one (x.get c) (y.get c)
    (Nat.le_antisymm (ok c).2 (ok c).1)
  have a := x.ordered 0 1 (by decide)
  have b := y.ordered 0 1 (by decide)
  rcases either 0 with ⟨x0,y0⟩|⟨x0,y0⟩ <;> rcases either 1 with ⟨x1,y1⟩|⟨x1,y1⟩
  · left
    constructor <;> apply Grade.ext <;> intro i <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    exact x0
    exact x1
    exact y0
    exact y1
  · rw [y0,y1] at b; contradiction
  · rw [x0,x1] at a; contradiction
  · right
    constructor <;> apply Grade.ext <;> intro i <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    exact x0
    exact x1
    exact y0
    exact y1
end UK25
