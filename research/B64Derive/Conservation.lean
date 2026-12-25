import research.B64Derive.Projection

namespace B64Derive
open YutaCore YutaUsage YutaRun YutaRun.Meaning

def plusAt (ρ : Weights) (i x : Nat) : Weights := fun j => ρ j + point i j * x

theorem shifted (ρ : Weights) (i x : Nat) :
    push 0 (plusAt ρ i x) = plusAt (push 0 ρ) (i+1) x := by
  funext j; cases j <;> simp [push,plusAt,point]

theorem charge (ρ : Weights) (i x : Nat) (c : Code) :
    cost (plusAt ρ i x) c = cost ρ c + hits c i * x := by
  unfold hits
  induction c generalizing ρ i with
  | absent => simp [cost]
  | slot => rfl
  | lam _ _ ih => rw [cost,cost,cost,shifted,pointSucc,ih]
  | app _ _ l r | pair _ _ l r =>
    simp only [cost,l,r,Nat.add_mul]; omega
  | split _ _ l r =>
    simp only [cost,l,shifted,pointSucc,r,Nat.add_mul]; omega

theorem pushCost (ρ : Weights) (x : Nat) (c : Code) :
    cost (push x ρ) c = cost (push 0 ρ) c + hits c 0 * x := by
  have h : push x ρ = plusAt (push 0 ρ) 0 x := by
    funext j; cases j <;> simp [plusAt,point,push]
  rw [h,charge]

theorem splitCost (ρ : Weights) (x y : Nat) (c : Code)
    (a : hits c 0 = 1) (b : hits c 1 = 1) :
    cost (push y (push x ρ)) c = cost (push 0 (push 0 ρ)) c + x + y := by
  have h : push 0 (push x ρ) = plusAt (push 0 (push 0 ρ)) 1 x := by
    rw [← shifted]; congr 1
    funext j; cases j <;> simp [plusAt,point,push]
  rw [pushCost,h,charge,a,b,Nat.one_mul,Nat.one_mul]

-- A resource measure on atoms may select any identity. A closure owns
-- only the captured resources its body uses, not the full backing frame.
abbrev Measure := Origin → UInt8 → Nat
inductive Own (μ : Measure) : Value → Nat → Prop where
  | atom : Own μ (.atom o x) (μ o x)
  | absent : Own μ .absent 0
  | pair : Own μ a x → Own μ b y → Own μ (.pair a b) (x+y)
  | closure (ρ : Weights) (ok : Balanced (.lam on c))
      (env : ∀ i, Own μ (read g i) (ρ i)) :
      Own μ (.closure on c g) (cost (push 0 ρ) c)

def Frame (μ : Measure) (g : List Value) (ρ : Weights) :=
  ∀ i, Own μ (read g i) (ρ i)

variable {μ : Measure} {g : List Value} {c : Code} {v : Value} {ρ : Weights}

theorem Frame.extend {x : Value} {a : Nat} (e : Frame μ g ρ) (o : Own μ x a) :
    Frame μ (x::g) (push a ρ) := by
  intro i
  cases i with
  | zero => exact o
  | succ i => exact e i

theorem execute (r : Runs g c v) (ok : Balanced c) (env : Frame μ g ρ) :
    Own μ v (cost ρ c) := by
  induction r generalizing ρ with
  | absent => exact .absent
  | lam => exact .closure ρ ok env
  | @slot g i x h _ =>
    have o := env i
    rw [show read g i = x by simp [YutaRun.Meaning.read,h]] at o
    exact o
  | pair _ _ l r => exact .pair (l ok.1 env) (r ok.2 env)
  | @split _ _ _ _ _ _ _ _ left body =>
    obtain ⟨ba,bb,h0,h1⟩ := ok
    have h := left ba env
    generalize e : cost ρ _ = w at h
    cases h with
    | @pair _ x _ y a b =>
      have z := body bb ((env.extend a).extend b)
      rw [splitCost _ _ _ _ h0 h1] at z
      rw [cost,e,Nat.add_comm (x+y)]
      rw [Nat.add_assoc] at z
      exact z
  | @app g f b code cap arg x y _ _ liveEq _ fn value body =>
    obtain ⟨bf,bx⟩ := ok
    have h := fn bf env
    have u := value bx env
    generalize e : cost ρ f = w at h
    cases h with
    | closure σ safe captured =>
      have z := body safe.1 (Frame.extend captured u)
      rw [pushCost] at z
      rw [cost,e]
      cases b with
      | true => rw [safe.2 rfl,Nat.one_mul] at z; exact z
      | false =>
        cases x <;> try contradiction
        have zero : cost ρ arg = 0 := by
          generalize eq : cost ρ arg = k at u
          cases u; rfl
        rw [zero,Nat.mul_zero] at z
        rw [zero]; exact z

theorem Own.unique {a b : Nat} (x : Own μ v a) (y : Own μ v b) : a = b := by
  induction x generalizing b with
  | absent | atom => cases y; rfl
  | pair _ _ l r =>
    cases y with
    | pair m n => rw [l m,r n]
  | closure σ _ _ ih =>
    cases y with
    | closure τ _ env => rw [show σ = τ from funext (fun i => ih i (env i))]

def total (ρ : Weights) : Nat → Nat
  | 0 => 0
  | n+1 => total ρ n + ρ n

def prefixW (ρ : Weights) (n : Nat) : Weights := fun i => if i < n then ρ i else 0

theorem zeroCost (c : Code) : cost (fun _ => 0) c = 0 := by
  have z : push 0 (fun _ => 0) = fun _ => 0 := by funext i; cases i <;> rfl
  induction c <;> simp_all [cost]

theorem costPrefix (c : Code) (ρ : Weights) (n : Nat)
    (h : ∀ i, i < n → ρ i ≠ 0 → hits c i = 1) :
    cost (prefixW ρ n) c = total ρ n := by
  induction n with
  | zero => rw [show prefixW ρ 0 = fun _ => 0 by funext i; simp [prefixW]]; exact zeroCost c
  | succ n ih =>
    have e : prefixW ρ (n+1) = plusAt (prefixW ρ n) n (ρ n) := by
      funext i
      by_cases hn : n = i
      · subst i; simp [prefixW,plusAt,point]
      · simp [prefixW,plusAt,point,hn,show i < n+1 ↔ i < n by omega]
    rw [e,charge,total,ih (fun i hi => h i (by omega))]
    by_cases hn : ρ n = 0
    · simp [hn]
    · rw [h n (by omega) hn,Nat.one_mul]

variable {n fuel : Nat} {Γ : Ctx n} {t A : Term n} {p : Plan n}

-- Resource weights may be positive only in linear slots. Context matching
-- is an input condition, independent of which program is being checked.
def Admitted (Γ : Ctx n) (μ : Measure) (g : List Value) (ρ : Weights) :=
  Frame μ g ρ ∧ g.length = n ∧
    ∀ i : Fin n, ρ i.val ≠ 0 → modes Γ i = .pass .linear

theorem conserved (accepted : Accepted Γ t A p)
    (em : emit p = some c) (pl : Plain p)
    (env : Admitted Γ μ g ρ) (run : Runs g c v) :
    Own μ v (total ρ n) := by
  have eq : prefixW ρ n = ρ := by
    funext i
    unfold prefixW
    split
    · rfl
    · have hi : g.length ≤ i := by rw [env.2.1]; omega
      have h := env.1 i
      rw [show read g i = .absent by simp [YutaRun.Meaning.read,List.getElem?_eq_none hi]] at h
      exact Own.unique .absent h
  have onceEach (i : Nat) (lt : i < n) (pos : ρ i ≠ 0) : hits c i = 1 := by
    let j : Fin n := ⟨i,lt⟩
    have b := accepted.budget j
    rw [env.2.2 j pos] at b
    exact once em pl j b
  have costEq := costPrefix c ρ n onceEach
  rw [eq] at costEq
  rw [← costEq]
  exact execute run (balanced accepted.usage em pl) env.1

end B64Derive
