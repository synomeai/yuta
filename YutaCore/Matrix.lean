import YutaCore.UsageLaws

/-! Rows name target slots, columns name source slots. Matrix operations
adapted from the grade experiments, with A1.3 budgets on actual contexts. -/
namespace YutaCore
variable {n : Nat}

section Matrix
variable {R : Type} [Rig R] {p m k : Nat}
open Rig

abbrev Vec (R : Type) (n : Nat) := Fin n → R
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R

def total : {n : Nat} → Vec R n → R
  | 0,_ => 0
  | _+1,f => f 0 + total (fun i => f i.succ)

theorem totalZero (n : Nat) : total (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,za]; exact ih

theorem totalPlus (f g : Vec R n) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => exact (za 0).symm
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ) (fun i => g i.succ),aa,aa,← aa (g 0),ac (g 0),aa]

theorem factor (a : R) (f : Vec R n) :
    total (fun i => a * f i) = a * total f := by
  induction n with
  | zero => exact (show a * 0 = 0 by rw [mc,zm]).symm
  | succ n ih =>
    simp only [total,dist]
    rw [ih (fun i => f i.succ)]

theorem swapSum (f : Mat R m n) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero => exact (totalZero n).symm
  | succ m ih =>
    simp only [total]
    rw [ih (fun i => f i.succ)]
    exact (totalPlus (f 0) (fun j => total (fun i => f i.succ j))).symm

def act (M : Mat R m n) (v : Vec R n) : Vec R m :=
  fun i => total fun j => M i j * v j
def mul (M : Mat R p m) (N : Mat R m n) : Mat R p n :=
  fun i j => act M (fun k => N k j) i
def basis (j : Fin n) : Vec R n := fun i => if i = j then 1 else 0
def eye : Mat R n n := fun i j => basis j i

theorem act_add (M : Mat R m n) (v w : Vec R n) :
    act M (fun j => v j + w j) = fun i => act M v i + act M w i := by
  funext i
  simp only [act,dist]
  exact totalPlus _ _

theorem act_scale (M : Mat R m n) (q : R) (v : Vec R n) :
    act M (fun i => q * v i) = fun i => q * act M v i := by
  funext i
  unfold act
  rw [← factor]
  exact congrArg total (funext fun j => by rw [← ma,mc (M i j),ma])

theorem select (v : Vec R n) (j : Fin n) :
    total (fun i => basis j i * v i) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [total,basis,Fin.succ_ne_zero,ite_false,ite_true,om,zm,totalZero]
      rw [ac,za]
    | succ j =>
      simp only [total,basis,Ne.symm (Fin.succ_ne_zero j),Fin.succ_inj,ite_false,zm,za]
      exact ih (fun i => v i.succ) j

theorem act_basis (M : Mat R m n) (j : Fin n) :
    act M (basis j) = fun i => M i j := by
  funext i
  exact (congrArg total (funext fun k => mc (M i k) (basis j k))).trans (select (M i) j)

theorem identity (v : Vec R n) : act eye v = v := by
  funext i
  unfold act eye basis
  simp only [eq_comm (a := i)]
  exact select v i

theorem compose (M : Mat R p m) (N : Mat R m n) (v : Vec R n) :
    act M (act N v) = act (mul M N) v := by
  funext i
  unfold mul act
  simp only [← factor,← ma]
  rw [swapSum (fun k j => M i k * N k j * v j)]
  apply congrArg total
  funext j
  rw [mc _ (v j),← factor]
  exact congrArg total (funext fun k => mc _ _)

theorem assoc (L : Mat R k p) (M : Mat R p m) (N : Mat R m n) :
    mul (mul L M) N = mul L (mul M N) := by
  funext i j
  exact congrFun (compose L M (fun t => N t j)).symm i

end Matrix

variable {k m : Nat}

theorem total_get (f : Vec (Grade k) n) (c : Fin k) :
    (total f).get c = total (fun i => (f i).get c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    exact congrArg (fun x => (f 0).get c + x) (ih (fun i => f i.succ))

theorem channel (M : Mat (Grade k) m n) (v : Vec (Grade k) n) (c : Fin k) :
    (fun i => (act M v i).get c) = act (fun i j => (M i j).get c) (fun j => (v j).get c) :=
  funext fun i => total_get (fun j => M i j * v j) c

variable {p : Nat} {g : Ctx n} {h : Ctx m} {d : Ctx p} {M : Mat D m n}

def Below (v w : Demand n) := ∀ i c, rank ((v i).get c) ≤ rank ((w i).get c)

theorem Below.trans {u v w : Demand n} (a : Below u v) (b : Below v w) :
    Below u w := fun i c => Nat.le_trans (a i c) (b i c)

theorem sumMono (u v : Vec Q n) (h : ∀ i, rank (u i) ≤ rank (v i)) :
    rank (total u) ≤ rank (total v) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total]
    exact addMono _ _ _ _ (h 0) (ih _ _ (fun i => h i.succ))

theorem monotone (M : Mat D m n) {u v : Demand n} (h : Below u v) :
    Below (act M u) (act M v) := by
  intro i c
  unfold act
  rw [total_get,total_get]
  apply sumMono
  intro j
  exact mulMono ((M i j).get c) _ ((u j).get c) _ (Nat.le_refl _) (h j c)

def lift (M : Mat D m n) : Mat D (m+1) (n+1) :=
  Fin.cases (basis 0) (fun i => Fin.cases 0 (M i))

def Upper (g : Ctx n) (h : Ctx m) (M : Mat D m n) :=
  Below (act M (Mode.weight ∘ modes g)) (Mode.weight ∘ modes h)

def Safe (g : Ctx n) (h : Ctx m) (M : Mat D m n) :=
  ∀ v, Budget g v → Budget h (act M v)

theorem bounds (b : Mode) (i : Fin 2) : rank (b.low.get i) ≤ rank (b.weight.get i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> cases b with
  | index => decide
  | pass x => cases x <;> decide

theorem endpoints : Safe g h M ↔
    Below (Mode.low ∘ modes h) (act M (Mode.low ∘ modes g)) ∧ Upper g h M := by
  constructor
  · intro s
    exact ⟨fun i c => (s _ (fun _ j => ⟨Nat.le_refl _,bounds _ j⟩) i c).1,
           fun i c => (s _ (fun _ j => ⟨bounds _ j,Nat.le_refl _⟩) i c).2⟩
  · rintro ⟨l,u⟩ v ok i c
    exact ⟨(l.trans (monotone M (fun j k => (ok j k).1))) i c,
      ((monotone M (fun j k => (ok j k).2)).trans u) i c⟩

theorem Safe.comp {N : Mat D p m} (s : Safe g h M) (t : Safe h d N) :
    Safe g d (mul N M) := by
  intro v ok
  rw [← compose]
  exact t _ (s _ ok)

theorem headAct (v : Demand (n+1)) : act (lift M) v 0 = v 0 := select v 0

theorem tailAct (v : Demand (n+1)) (i : Fin m) :
    act (lift M) v i.succ = act M (fun j => v j.succ) i := by
  change total (fun j => Fin.cases (0 : D) (M i) j * v j) = _
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ,Rig.zm,Rig.za]
  rfl

theorem Upper.up (u : Upper g h M) (k : Mode) (a : Term n) (b : Term m) :
    Upper (.bind g k a) (.bind h k b) (lift M) := by
  intro i c
  cases i using Fin.cases with
  | zero => rw [headAct]; exact Nat.le_refl _
  | succ i => rw [tailAct]; exact u i c

def CanCapture (g : Ctx n) (d : Demand n) :=
  ∀ i, (modes g i).weight.get 0 = .many ∨ (d i).get 0 = 0

private theorem scalar (x y : Q) :
    (y = .many ∨ x = 0) ↔ rank (Q.many*x) ≤ rank y := by
  cases x <;> cases y <;> decide

theorem capture_iff {v : Demand n} : CanCapture g v ↔
    Below (fun i => Mode.weight (.pass .ghostReuse) * v i) (Mode.weight ∘ modes g) := by
  constructor
  · intro h i c
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact (scalar _ _).mp (h i)
    · exact Nat.zero_le _
  · exact fun h i => (scalar _ _).mpr (h i 0)

theorem capture_preserved {d : Demand n}
    (upper : Below (act M (Mode.weight ∘ modes g)) (Mode.weight ∘ modes h)) (cap : CanCapture g d) :
    CanCapture h (act M d) := by
  have h := (monotone M (capture_iff.mp cap)).trans upper
  rw [act_scale] at h
  exact capture_iff.mpr h

end YutaCore
