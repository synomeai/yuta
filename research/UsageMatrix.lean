import Yuta.Kernel.Linear

/-! Rows name target slots, columns name source slots. Matrix operations
adapted from the grade experiments. -/
namespace YutaUsage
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

def act {ι : Type} (M : ι → Vec R n) (v : Vec R n) : ι → R :=
  fun i => total fun j => M i j * v j
def mul (M : Mat R p m) (N : Mat R m n) : Mat R p n :=
  fun i j => act M (fun k => N k j) i
def basis (j : Fin n) : Vec R n := fun i => if i = j then 1 else 0
def eye : Mat R n n := fun i j => basis j i

theorem act_add {ι : Type} (M : ι → Vec R n) (v w : Vec R n) :
    act M (fun j => v j + w j) = fun i => act M v i + act M w i := by
  funext i
  simp only [act,dist]
  exact totalPlus _ _

theorem act_scale {ι : Type} (M : ι → Vec R n) (q : R) (v : Vec R n) :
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

theorem act_basis {ι : Type} (M : ι → Vec R n) (j : Fin n) :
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

theorem headAct (v : Demand (n+1)) : act (lift M) v 0 = v 0 := select v 0

theorem tailAct (v : Demand (n+1)) (i : Fin m) :
    act (lift M) v i.succ = act M (fun j => v j.succ) i := by
  change total (fun j => Fin.cases (0 : D) (M i) j * v j) = _
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ,Rig.zm,Rig.za]
  rfl

end YutaUsage

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D)

-- Finite matrices include a column for every global as well as each local.
def matrix {n : Nat} (M : Nat → Fin n → D) (u : Uses) : Uses :=
  YutaUsage.act M (fun j => u j.val)

theorem matrixLinear {n : Nat} (M : Nat → Fin n → D) : Linear (matrix M) where
  add u v := YutaUsage.act_add M (fun j => u j.val) (fun j => v j.val)
  scale a u := YutaUsage.act_scale M a (fun j => u j.val)
  arms := by
    intro J ms b k h i c
    suffices ∀ (l : Nat) (j : Fin l → Nat) (w : Fin l → D),
        Fair (fun a => descentCost (ms a) c)
          (fun a => (YutaUsage.total fun x => w x * b a (j x)).get c)
          ((YutaUsage.total fun x => w x * k (j x)).get c) from this n Fin.val (M i)
    intro l
    induction l with
    | zero => intros; exact .zero
    | succ l ih =>
      intro j w
      exact ((h (j 0) c).scale ((w 0).get c)).add (ih (j ∘ Fin.succ) (w ∘ Fin.succ))
#print axioms matrixLinear
/-- A map discarding every demand is a matrix with no source columns.
This says nothing about the lower bounds of a particular context. -/
theorem zeroLinear : Linear (fun _ => zero) :=
  matrixLinear (n := 0) (fun _ => Fin.elim0)

end Yuta.Metatheory
