import research.UK3.Signature
import research.UK3.Resources
import YutaUsage.Matrix

namespace UK3
open UK2
open YutaUsage (Mode Q D rank Fits)

def zero : Uses := fun _ => 0
def plus (u v : Uses) : Uses := fun i => u i + v i
def times (a : D) (u : Uses) : Uses := fun i => a * u i
def delta (i : Nat) : Uses := fun j => if i == j then 1 else 0
def tail (u : Uses) : Uses := fun i => u (i+1)
def push (x : D) (u : Uses) : Uses := fun i => Nat.casesOn i x u

-- Exact grades must agree on every branch. many allows any saturated count.
def FitsArm (r : Nat) (b k : Q) :=
  rank k ≤ 1 → rank b + r * rank k = rank k
def Pays (ms : List Mode) (b k : Uses) :=
  ∀ i c, FitsArm (descentCost ms c) ((b i).get c) ((k i).get c)

theorem FitsArm.add {r} {b k b' k' : Q} (h : FitsArm r b k) (j : FitsArm r b' k') :
    FitsArm r (b+b') (k+k') := by
  unfold FitsArm at *
  have eq : ∀ x y : Q, rank (x+y) = min 2 (rank x + rank y) := by
    intro x y; cases x <;> cases y <;> decide
  rw [eq,eq]
  cases k <;> cases k' <;> simp [rank] at * <;> omega

theorem FitsArm.scale {r} {b k : Q} (h : FitsArm r b k) (a : Q) :
    FitsArm r (a*b) (a*k) := by
  unfold FitsArm at *
  have eq : ∀ x y : Q, rank (x*y) = min 2 (rank x * rank y) := by
    intro x y; cases x <;> cases y <;> decide
  rw [eq,eq]
  cases a <;> cases k <;> simp [rank] at * <;> omega

structure Linear (F : Uses → Uses) : Prop where
  empty : F zero = zero
  add : ∀ u v, F (plus u v) = plus (F u) (F v)
  scale : ∀ a u, F (times a u) = times a (F u)
  arms : ∀ {ms b k}, Pays ms b k → Pays ms (F b) (F k)

def extend (F : Uses → Uses) (u : Uses) := push (u 0) (F (tail u))
def insert (u : Uses) := push 0 u

variable {F : Uses → Uses}
theorem Linear.extendUp (l : Linear F) : Linear (extend F) where
  empty := by unfold extend; rw [show tail zero = zero from rfl,l.empty]; funext i; cases i <;> rfl
  add := by
    intro u v
    unfold extend
    rw [show tail (plus u v) = plus (tail u) (tail v) from rfl,l.add]
    funext i; cases i <;> rfl
  scale := by
    intro a u
    unfold extend
    rw [show tail (times a u) = times a (tail u) from rfl,l.scale]
    funext i; cases i <;> rfl
  arms := by
    intro ms b k h i c
    cases i with
    | zero => exact h 0 c
    | succ i => exact l.arms (b := tail b) (k := tail k) (fun j => h (j+1)) i c

theorem insertLinear : Linear insert where
  empty := by funext i; cases i <;> rfl
  add := by intro u v; funext i; cases i <;> rfl
  scale := by
    intro a u; funext i
    cases i with
    | zero => exact (show a * 0 = 0 by rw [YutaUsage.Rig.mc,YutaUsage.Rig.zm]).symm
    | succ => rfl
  arms := by
    intro ms b k h i c
    cases i with
    | zero => change FitsArm _ 0 0; simp [FitsArm,show rank 0 = 0 by rfl]
    | succ i => exact h i c

-- Finite matrices include a column for every global as well as each local.
def matrix {n : Nat} (M : Nat → Fin n → D) (u : Uses) : Uses :=
  fun i => YutaUsage.total fun j => M i j * u j.val

theorem matrixLinear {n : Nat} (M : Nat → Fin n → D) : Linear (matrix M) where
  empty := by
    funext i
    simp only [matrix,zero,show ∀ a : D, a * 0 = 0 from fun a => by rw [YutaUsage.Rig.mc,YutaUsage.Rig.zm]]
    exact YutaUsage.totalZero _
  add := by
    intro u v; funext i
    simp only [matrix,plus,YutaUsage.Rig.dist]
    exact YutaUsage.totalPlus _ _
  scale := by
    intro a u; funext i
    unfold times matrix
    rw [← YutaUsage.factor]
    exact congrArg YutaUsage.total (funext fun j => by rw [← YutaUsage.Rig.ma,YutaUsage.Rig.mc (M i j),YutaUsage.Rig.ma])
  arms := by
    intro ms b k h i c
    suffices ∀ (l : Nat) (j : Fin l → Nat) (w : Fin l → D),
        FitsArm (descentCost ms c)
          ((YutaUsage.total fun x => w x * b (j x)).get c)
          ((YutaUsage.total fun x => w x * k (j x)).get c) from this n Fin.val (M i)
    intro l
    induction l with
    | zero => intros; change FitsArm _ 0 0; simp [FitsArm,show rank 0 = 0 by rfl]
    | succ l ih =>
      intro j w
      exact ((h (j 0) c).scale ((w 0).get c)).add (ih (j ∘ Fin.succ) (w ∘ Fin.succ))
#print axioms matrixLinear
end UK3
