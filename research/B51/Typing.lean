import research.B51.Check

/- The logical fragment. The interface assumes keys are from one fixed table.
   Grade validation and code generation are separate obligations. -/
namespace B51.Logic
abbrev G (n : Nat) := Fin n → Term n
def push (g : G n) (A : Term n) : G (n+1) := Fin.cases (wk A) (wk ∘ g)
def motiveTy (k : Key) (i : Nat) : Term n := .pi .many .index (.ref k) (.univ i)

inductive Has : {n : Nat} → G n → Term n → Term n → Prop where
  | var (i) : Has g (.var i) (g i)
  | univ : Has g (.univ i) (.univ (i+1))
  | pi : Has g A (.univ i) → Has (push g A) B (.univ j) →
      Has g (.pi c b A B) (.univ (max i j))
  | sigma : Has g A (.univ i) → Has (push g A) B (.univ j) →
      Has g (.sigma a b A B) (.univ (max i j))
  | lam : Has g A (.univ i) → Has (push g A) t B → Has g (.lam c b A t) (.pi c b A B)
  | app : Has g f (.pi c b A B) → Has g x A → Has g (.app f x) (inst B x)
  | pack : Has g (.sigma a b A B) (.univ i) → Has g x A → Has g y (inst B x) →
      Has g (.pack (.sigma a b A B) x y) (.sigma a b A B)
  | split : Has g x (.sigma a b A B) → Has (push g (.sigma a b A B)) M (.univ i) →
      Has (push (push g A) B) t (expose (.sigma a b A B) M) → Has g (.split x M t) (inst M x)
  | ref : Has g (.ref k) (.univ 0)
  | base : Has g (.base k) (.ref k)
  | node : k.shape ≠ .unit → (k.shape = .unary → x = .base k) →
      (k.shape ≠ .binary → r = .base k) →
      Has g x (.ref (if k.shape == .unary then k else natK)) →
      Has g l (.ref k) → Has g r (.ref k) → Has g (.node k x l r) (.ref k)
  | elim : k.shape ≠ .unit → Has g M (motiveTy k i) → Has g z (.app M (.base k)) →
      Has g s (methodTy k M) → Has g t (.ref k) → Has g (.elim k M z s t) (.app M t)
  | conv : Has g t A → Join A B → Has g t B

variable {n m : Nat} {g : G n} {h : G m} {t A : Term n}

theorem subMethod (σ : Sub n m) (k : Key) (M : Term n) :
    sub σ (methodTy k M) = methodTy k (sub σ M) := by
  cases k with | mk _ sh => cases sh <;> simp [methodTy,sub,sub_wk] <;> repeat first | constructor | rfl

theorem renMethod (ρ : Ren n m) (k : Key) (M : Term n) :
    ren ρ (methodTy k M) = methodTy k (ren ρ M) := by
  simp only [← sub_var_ren,subMethod]

def Weak (g : G n) (h : G m) (ρ : Ren n m) := ∀ i, h (ρ i) = ren ρ (g i)
theorem Weak.upOne {ρ : Ren n m} (p : Weak g h ρ) (B : Term n) :
    Weak (push g B) (push h (ren ρ B)) (up ρ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact (ren_wk ρ B).symm
  | succ i => exact (congrArg wk (p i)).trans (ren_wk ρ _).symm

theorem Has.rename (a : Has g t A) {ρ : Ren n m} (w : Weak g h ρ) :
    Has h (ren ρ t) (ren ρ A) := by
  induction a generalizing m with
  | var i => rw [← w i]; exact .var _
  | univ => exact .univ
  | ref => exact .ref
  | base => exact .base
  | pi _ _ x y => exact .pi (x w) (y (w.upOne _))
  | sigma _ _ x y => exact .sigma (x w) (y (w.upOne _))
  | lam _ _ x y => exact .lam (x w) (y (w.upOne _))
  | app _ _ x y => rw [ren_inst]; exact .app (x w) (y w)
  | pack _ _ _ i x y => exact .pack (i w) (x w) (by simpa only [ren_inst] using y w)
  | split _ _ _ x y z =>
    rw [ren_inst]
    exact .split (x w) (y (w.upOne _)) (by simpa only [ren_expose,ren] using z ((w.upOne _).upOne _))
  | node e a b _ _ _ x l r =>
    exact .node e (fun p => congrArg (ren ρ) (a p))
      (fun p => congrArg (ren ρ) (b p)) (x w) (l w) (r w)
  | elim e _ _ _ _ M z s x =>
    exact .elim e (M w) (z w) (by rw [← renMethod]; exact s w) (x w)
  | conv _ eq x =>
    exact .conv (x w) (by simpa only [sub_var_ren] using eq.substitute (Term.var ∘ ρ))

def Maps (g : G n) (h : G m) (σ : Sub n m) := ∀ i, Has h (σ i) (sub σ (g i))
theorem Maps.upOne {σ : Sub n m} (p : Maps g h σ) (B : Term n) :
    Maps (push g B) (push h (sub σ B)) (under σ) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Has _ (.var 0) (sub (under σ) (wk B))
    rw [sub_wk]; exact .var _
  | succ i =>
    change Has _ (wk (σ i)) (sub (under σ) (wk (g i)))
    rw [sub_wk]; exact (p i).rename (ρ := Fin.succ) (fun _ => rfl)

theorem Has.substitute (a : Has g t A) {σ : Sub n m} (w : Maps g h σ) :
    Has h (sub σ t) (sub σ A) := by
  induction a generalizing m with
  | var i => exact w i
  | univ => exact .univ
  | ref => exact .ref
  | base => exact .base
  | pi _ _ x y => exact .pi (x w) (y (w.upOne _))
  | sigma _ _ x y => exact .sigma (x w) (y (w.upOne _))
  | lam _ _ x y => exact .lam (x w) (y (w.upOne _))
  | app _ _ x y => rw [sub_inst]; exact .app (x w) (y w)
  | pack _ _ _ i x y => exact .pack (i w) (x w) (by simpa only [sub_inst] using y w)
  | split _ _ _ x y z =>
    rw [sub_inst]
    exact .split (x w) (y (w.upOne _)) (by simpa only [sub_expose,sub] using z ((w.upOne _).upOne _))
  | node e a b _ _ _ x l r =>
    exact .node e (fun p => congrArg (sub σ) (a p))
      (fun p => congrArg (sub σ) (b p)) (x w) (l w) (r w)
  | elim e _ _ _ _ M z s x =>
    exact .elim e (M w) (z w) (by rw [← subMethod]; exact s w) (x w)
  | conv _ eq x => exact .conv (x w) (eq.substitute _)
end B51.Logic

namespace B51.Logic
variable {n : Nat} {g : G n} {M z s a l r : Term n} {k : Key} {i : Nat}

theorem plugWk (x y : Term n) : sub (single x) (wk y) = y := inst_wk y x

@[local simp] theorem u00 (x : Term n) : (single x) 0 = x := rfl
@[local simp] theorem u10 (x : Term n) : (under (single x)) 0 = (.var 0) := rfl
@[local simp] theorem u11 (x : Term n) : (under (single x)) 1 = (wk x) := rfl
@[local simp] theorem u20 (x : Term n) : (under (under (single x))) 0 = (.var 0) := rfl
@[local simp] theorem u21 (x : Term n) : (under (under (single x))) 1 = (.var 1) := rfl
@[local simp] theorem u22 (x : Term n) : (under (under (single x))) 2 = (wk (wk x)) := rfl
@[local simp] theorem u30 (x : Term n) : (under (under (under (single x)))) 0 = (.var 0) := rfl
@[local simp] theorem u31 (x : Term n) : (under (under (under (single x)))) 1 = (.var 1) := rfl
@[local simp] theorem u32 (x : Term n) : (under (under (under (single x)))) 2 = (.var 2) := rfl
@[local simp] theorem u33 (x : Term n) : (under (under (under (single x)))) 3 = (wk (wk (wk x))) := rfl
@[local simp] theorem u40 (x : Term n) : (under (under (under (under (single x))))) 0 = (.var 0) := rfl
@[local simp] theorem u41 (x : Term n) : (under (under (under (under (single x))))) 1 = (.var 1) := rfl
@[local simp] theorem u42 (x : Term n) : (under (under (under (under (single x))))) 2 = (.var 2) := rfl
@[local simp] theorem u43 (x : Term n) : (under (under (under (under (single x))))) 3 = (.var 3) := rfl
@[local simp] theorem u44 (x : Term n) : (under (under (under (under (single x))))) 4 = (wk (wk (wk (wk x)))) := rfl

-- A one-step iota contractum has the original dependent type, including
-- a neutral motive. No closedness or normal form premise.
theorem iota (e : k.shape ≠ .unit) (p : k.shape = .unary → a = .base k)
    (q : k.shape ≠ .binary → r = .base k)
    (m : Has g M (motiveTy k i)) (b : Has g z (.app M (.base k)))
    (f : Has g s (methodTy k M))
    (x : Has g a (.ref (if k.shape == .unary then k else natK)))
    (y : Has g l (.ref k)) (w : Has g r (.ref k)) :
    Has g (step k M z s a l r) (.app M (.node k a l r)) := by
  have left := Has.elim e m b f y
  have right := Has.elim e m b f w
  cases k with
  | mk slot sh =>
    cases sh with
    | unit => exact absurd rfl e
    | unary =>
      rw [p rfl,q (by intro h; cases h)]
      have h := Has.app f y
      simp [inst,sub,sub_wk,plugWk] at h
      have j := Has.app h left
      simp [inst,sub,plugWk] at j
      exact j
    | chain =>
      rw [q (by intro h; cases h)]
      have h := Has.app (Has.app f x) y
      simp [inst,sub,sub_wk,plugWk] at h
      have j := Has.app h left
      simp [inst,sub,plugWk] at j
      exact j
    | binary =>
      have h := Has.app (Has.app (Has.app f x) y) w
      simp [inst,sub,sub_wk,plugWk] at h
      have j := Has.app h left
      simp [inst,sub,sub_wk,plugWk] at j
      have t := Has.app j right
      simp [inst,sub,plugWk] at t
      exact t
end B51.Logic
