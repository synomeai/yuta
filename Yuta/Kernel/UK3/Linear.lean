import Yuta.Kernel.UK3.Signature
import Yuta.Kernel.UK3.Resources
import Yuta.Kernel.Usage.Matrix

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

/-- One slot of an elimination: every arm agrees with the total `k`, and a total
of exactly one is really used by some arm. Without the second half an
elimination whose every arm recurses could be charged once for nothing. -/
def Fair {J : Type} (r : J → Nat) (b : J → Q) (k : Q) :=
  (∀ j, FitsArm (r j) (b j) k) ∧ (k = 1 → ∃ j, b j = 1)

namespace Fair
variable {J : Type} {r : J → Nat} {b b' : J → Q} {k k' : Q}
theorem zero : Fair r (fun _ => 0) 0 :=
  ⟨fun _ => by simp [FitsArm,show rank 0 = 0 by rfl],fun h => by cases h⟩
theorem add (h : Fair r b k) (l : Fair r b' k') : Fair r (fun j => b j + b' j) (k+k') := by
  refine ⟨fun j => (h.1 j).add (l.1 j),fun e => ?_⟩
  have split : ∀ x y : Q, x + y = 1 → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
    intro x y; cases x <;> cases y <;> decide
  have none : ∀ {r b}, FitsArm r b 0 → b = 0 := by
    intro r b h
    have z := h (by decide)
    simp only [show rank (0 : Q) = 0 from rfl,Nat.mul_zero,Nat.add_zero] at z
    revert z; cases b <;> decide
  rcases split _ _ e with ⟨x,rfl⟩ | ⟨rfl,y⟩
  · obtain ⟨j,z⟩ := h.2 x
    exact ⟨j,by change b j + b' j = 1; rw [z,none (l.1 j)]; rfl⟩
  · obtain ⟨j,z⟩ := l.2 y
    exact ⟨j,by change b j + b' j = 1; rw [z,none (h.1 j)]; rfl⟩
theorem scale (h : Fair r b k) (a : Q) : Fair r (fun j => a * b j) (a*k) := by
  refine ⟨fun j => (h.1 j).scale a,fun e => ?_⟩
  have both : ∀ x y : Q, x * y = 1 → x = 1 ∧ y = 1 := by
    intro x y; cases x <;> cases y <;> decide
  obtain ⟨rfl,y⟩ := both _ _ e
  obtain ⟨j,z⟩ := h.2 y
  exact ⟨j,by change 1 * b j = 1; rw [z]; rfl⟩
end Fair

def Settles {J : Type} (ms : J → List Mode) (b : J → Uses) (k : Uses) :=
  ∀ i c, Fair (fun j => descentCost (ms j) c) (fun j => (b j i).get c) ((k i).get c)

structure Linear (F : Uses → Uses) : Prop where
  empty : F zero = zero
  add : ∀ u v, F (plus u v) = plus (F u) (F v)
  scale : ∀ a u, F (times a u) = times a (F u)
  arms : ∀ {J : Type} {ms : J → List Mode} {b k}, Settles ms b k → Settles ms (fun j => F (b j)) (F k)

/-- The arms of one elimination with what each uses. -/
abbrev Bills := List (List Mode × Uses)
def through (F : Uses → Uses) (ps : Bills) : Bills := ps.map fun p => (p.1,F p.2)

/-- `k` is a total for the arms: `Pays` for each, and no charge without a use. -/
def Bill (ps : Bills) (k : Uses) :=
  Settles (fun p : {p // p ∈ ps} => p.val.1) (fun p => p.val.2) k

theorem Bill.pays {ps k} (b : Bill ps k) {p} (mem : p ∈ ps) : Pays p.1 p.2 k :=
  fun i c => (b i c).1 ⟨p,mem⟩

theorem Linear.bill {F ps k} (l : Linear F) (b : Bill ps k) : Bill (through F ps) (F k) := by
  intro i c
  obtain ⟨x,y⟩ := l.arms b i c
  refine ⟨?_,fun e => ?_⟩
  · rintro ⟨p,mem⟩
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
    exact x ⟨q,m⟩
  · obtain ⟨⟨q,mem⟩,z⟩ := y e
    exact ⟨⟨_,List.mem_map.mpr ⟨q,mem,rfl⟩⟩,z⟩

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
    intro J ms b k h i c
    cases i with
    | zero => exact h 0 c
    | succ i => exact l.arms (b := fun j => tail (b j)) (k := tail k) (fun j => h (j+1)) i c

theorem insertLinear : Linear insert where
  empty := by funext i; cases i <;> rfl
  add := by intro u v; funext i; cases i <;> rfl
  scale := by
    intro a u; funext i
    cases i with
    | zero => exact (show a * 0 = 0 by rw [YutaUsage.Rig.mc,YutaUsage.Rig.zm]).symm
    | succ => rfl
  arms := by
    intro J ms b k h i c
    cases i with
    | zero => exact .zero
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
end UK3
